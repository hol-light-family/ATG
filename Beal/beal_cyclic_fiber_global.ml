(* ========================================================================= *)
(* Beal's conjecture, the bridge: the global inequality for a fibre cover.   *)
(* A Galois-stable family of ratios X_i / Y_i whose local input gains are    *)
(* known at every prime has a bounded sum of gains                           *)
(* (BEAL_CYCLIC_FIBER_BOUND).                                                *)
(*                                                                           *)
(* The constants (representation: Beal/beal_cyclic_jets.ml, the index sets   *)
(* as in Beal/beal_cyclic_global.ml).                                        *)
(* - beal_cyclic_fiber_total_loss ff, beal_cyclic_fiber_expense ff count     *)
(*   (count a natural number).                                               *)
(* - beal_cyclic_fiber_family ff k xx yy for a set k of indices and          *)
(*   xx, yy : num->complex; it includes that xx i, yy i are algebraic for i  *)
(*   in k. Its last condition quantifies over the ring homomorphisms of the  *)
(*   algebraic numbers into themselves.                                      *)
(* - beal_cyclic_fiber_arch ff x y, for complex x, y.                        *)
(*                                                                           *)
(* Notes on the statements.                                                  *)
(* - BEAL_CYCLIC_FIBER_BOUND: the index set is a finite nonempty set k of    *)
(*   natural numbers; in the proof the global inequality is applied to the   *)
(*   index set of pairs (i, a boolean), which is coded in the natural        *)
(*   numbers: (i,T) is 2 i and (i,F) is 2 i + 1, the index set is            *)
(*   {n | n DIV 2 IN k} (BEAL_CYCLIC_FIBER_GLOBAL_PAIRS: its cardinality and *)
(*   the sums over it; _CODE: the arithmetic).                               *)
(* - BEAL_CYCLIC_FIBER_ENVELOPE: r is a finite set of algebraic numbers. The *)
(*   exponent beal_cyclic_fiber_k ff is 1 or 2 and the roots are written out *)
(*   (the ratio itself, or its two square roots:                             *)
(*   BEAL_CYCLIC_FIBER_GLOBAL_ROOTS, with                                    *)
(*   BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2 of Beal/beal_cyclic_shape.ml),   *)
(*   and they are algebraic                                                  *)
(*   (BEAL_CYCLIC_FIBER_GLOBAL_ROOT_ALG). The roots of the bound are chosen  *)
(*   in the complex numbers (csqrt) and are algebraic for the same reason.   *)
(* - Further steps of the two proofs: BEAL_CYCLIC_FIBER_GLOBAL_AVOIDS,       *)
(*   _ARCH_POW, _EXISTS_ROOT, _MATE_DIV.                                     *)
(*                                                                           *)
(* Inputs: the global inequality, as the theorem BEAL_CYCLIC_BRIDGE          *)
(* (Beal/beal_cyclic_bridge.ml), which BEAL_CYCLIC_FIBER_BOUND cites (it is  *)
(* no hypothesis), BEAL_CYCLIC_FIBER_INPUT_GAIN and _INPUT_PAD_MIN, the      *)
(* prime sums, BEAL_CYCLIC_SHAPE_EXISTS_ROOT; the roots of an algebraic      *)
(* number are algebraic and there are at most k of them for the exponent k.  *)
(* Used in Beal/beal_cyclic_rational.ml (index set of one element) and       *)
(* Beal/beal_cyclic_twocubes_height.ml (two elements).                       *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_prime_sum.ml";;
needs "Beal/beal_cyclic_fiber_local.ml";;
needs "Beal/beal_cyclic_bridge.ml";;

prioritize_real();;
prioritize_num();;

let beal_cyclic_fiber_total_loss = define
 `beal_cyclic_fiber_total_loss beal_cyclic_fiber_three = log(&3) / &2 /\
  beal_cyclic_fiber_total_loss beal_cyclic_fiber_four = log(&2) /\
  beal_cyclic_fiber_total_loss beal_cyclic_fiber_six =
        log(&3) / &2 + log(&2)`;;

let beal_cyclic_fiber_expense = new_definition
 `beal_cyclic_fiber_expense (ff:beal_cyclic_fiber) (cnt:num) =
        beal_cyclic_shape_delta (beal_cyclic_fiber_s ff) +
        max (&0) (log(beal_cyclic_fiber_d ff * &cnt) +
                  beal_cyclic_budget (beal_cyclic_fiber_q ff)) +
        beal_cyclic_fiber_total_loss ff`;;

let BEAL_CYCLIC_FIBER_SUM_LOSS = prove
 (`!ff. beal_cyclic_has_prime_sum (\p. beal_cyclic_fiber_loss ff p)
                                  (beal_cyclic_fiber_total_loss ff)`,
  MATCH_MP_TAC beal_cyclic_fiber_INDUCT THEN
  ASM_SIMP_TAC[beal_cyclic_fiber_loss; beal_cyclic_fiber_total_loss;
    beal_cyclic_fiber_s; BEAL_CYCLIC_FIBER_DISTINCT; beal_cyclic_shape_vd;
    beal_cyclic_shape_wild; beal_cyclic_shape_n; REAL_ADD_RID;
    BEAL_CYCLIC_HAS_PRIME_SUM_DIV_CONST; BEAL_CYCLIC_HAS_PRIME_SUM_THREE;
    BEAL_CYCLIC_HAS_PRIME_SUM_TWO; BEAL_CYCLIC_HAS_PRIME_SUM_ADD]);;

(* The family of ratios avoids degeneracies and is Galois-stable. *)

let beal_cyclic_fiber_family = new_definition
 `beal_cyclic_fiber_family (ff:beal_cyclic_fiber) (k:num->bool)
                           (xx:num->complex) (yy:num->complex) <=>
        (!i. i IN k
             ==> xx i IN ring_carrier algebraic_numbers /\
                 yy i IN ring_carrier algebraic_numbers) /\
        (!i. i IN k ==> ~(xx i = Cx(&0))) /\
        (!i. i IN k ==> ~(yy i = Cx(&0))) /\
        (!i. i IN k ==> ~(xx i = yy i)) /\
        (ff = beal_cyclic_fiber_three
         ==> !i. i IN k ==> ~(xx i = --(yy i))) /\
        (!g i. ring_homomorphism(algebraic_numbers,algebraic_numbers) g /\
               i IN k
               ==> ?j. j IN k /\ g(xx i / yy i) = xx j / yy j)`;;

(* ------------------------------------------------------------------------- *)
(* The roots of a ratio of the family. The exponent k is 1 or 2, so the      *)
(* roots are written out: c itself, or the two square roots of c.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_FIBER_GLOBAL_ROOTS = prove
 (`!ff (c:complex).
        FINITE {t | t pow (beal_cyclic_fiber_k ff) = c} /\
        CARD {t | t pow (beal_cyclic_fiber_k ff) = c}
        <= beal_cyclic_fiber_k ff`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_fiber_k] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_POW_1; BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2;
    SING_GSPEC; FINITE_SING; CARD_SING; LE_REFL]);;

let BEAL_CYCLIC_FIBER_GLOBAL_ROOT_ALG = prove
 (`!ff (t:complex) x.
        x IN ring_carrier algebraic_numbers /\
        t pow (beal_cyclic_fiber_k ff) = x
        ==> t IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[PBEAL_M3_ALG_OF_POW; BEAL_CYCLIC_FIBER_K_POS]);;

let BEAL_CYCLIC_FIBER_GLOBAL_AVOIDS = prove
 (`!ff (k:num->bool) xx yy i t.
        beal_cyclic_fiber_family ff k xx yy /\ i IN k /\
        t pow (beal_cyclic_fiber_k ff) = xx i / yy i
        ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\ ~(t = --Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cyclic_fiber_family] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(xx (i:num) = Cx(&0)) /\ ~(yy i = Cx(&0)) /\ ~(xx i = yy i) /\
    (ff = beal_cyclic_fiber_three ==> ~(xx i = --(yy i)))`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(t:complex) pow beal_cyclic_fiber_k ff = xx (i:num) / yy i` THEN
  REWRITE_TAC[beal_cyclic_fiber_k] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_POW_1] THEN
  CONV_TAC COMPLEX_FIELD);;

let BEAL_CYCLIC_FIBER_ENVELOPE = prove
 (`!ff (k:num->bool) xx yy w.
        FINITE k /\ beal_cyclic_fiber_family ff k xx yy
        ==> ?r. FINITE r /\ r SUBSET ring_carrier algebraic_numbers /\
                (!i t. i IN k /\
                       t pow (beal_cyclic_fiber_k ff) = xx i / yy i
                       ==> t IN r) /\
                CARD r <= 2 * (CARD k * beal_cyclic_fiber_k ff) /\
                (!t. t IN r
                     ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\
                         ~(t = --Cx(&1))) /\
                beal_cyclic_inverse_stable w r`,
  REPEAT STRIP_TAC THEN
  (* The set s of all roots of the ratios; the envelope is s and its         *)
  (* inverses.                                                               *)
  ABBREV_TAC
   `s = UNIONS {{t:complex | t pow (beal_cyclic_fiber_k ff) = xx i / yy i} |
                (i:num) IN k}` THEN
  SUBGOAL_THEN
   `(!(i:num) (t:complex).
        i IN k /\ t pow (beal_cyclic_fiber_k ff) = xx i / yy i ==> t IN s) /\
    (!t:complex.
        t IN s
        ==> ?i:num. i IN k /\ t pow (beal_cyclic_fiber_k ff) = xx i / yy i)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S")) THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (s:complex->bool) /\
    CARD s <= CARD (k:num->bool) * beal_cyclic_fiber_k ff`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_GSPEC;
      BEAL_CYCLIC_FIBER_GLOBAL_ROOTS; SIMPLE_IMAGE; FINITE_IMAGE;
      CARD_UNIONS_LE; HAS_SIZE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `!t:complex. t IN s ==> t IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_FIBER_GLOBAL_ROOT_ALG; beal_cyclic_fiber_family;
      ALGEBRAIC_NUMBERS_CLOSED];
    ALL_TAC] THEN
  (* Endomorphisms map s into itself. *)
  SUBGOAL_THEN
   `!g (z:complex).
        ring_homomorphism(algebraic_numbers,algebraic_numbers) g /\ z IN s
        ==> g z IN s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cyclic_fiber_family; BEAL_QBAR_HOM_CLAUSES;
     BEAL_QBAR_ENDO_HOM];
    ALL_TAC] THEN
  EXISTS_TAC `s UNION IMAGE inv (s:complex->bool)` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; ALGEBRAIC_NUMBERS_CLOSED];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[CARD_UNION_LE; FINITE_IMAGE; CARD_IMAGE_LE];
    X_GEN_TAC `t:complex` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    STRIP_TAC THENL
     [ASM_SMT_TAC[BEAL_CYCLIC_FIBER_GLOBAL_AVOIDS];
      REMOVE_THEN "S" (MP_TAC o SPEC `x:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL
       [`ff:beal_cyclic_fiber`; `k:num->bool`; `xx:num->complex`;
        `yy:num->complex`; `i:num`; `x:complex`]
       BEAL_CYCLIC_FIBER_GLOBAL_AVOIDS) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD];
    ASM_SMT_TAC[beal_cyclic_inverse_stable; IN_IMAGE;
      BEAL_QBAR_HOM_CLAUSES; BEAL_QBAR_ENDO_HOM; COMPLEX_INV_INV]]);;

let beal_cyclic_fiber_arch = new_definition
 `beal_cyclic_fiber_arch (ff:beal_cyclic_fiber) (x:complex) (y:complex) =
        log(norm x rpow (&2 / beal_cyclic_fiber_d ff) +
            norm y rpow (&2 / beal_cyclic_fiber_d ff))`;;

(* ------------------------------------------------------------------------- *)
(* Tools for the bound: the archimedean term of a root, the existence of     *)
(* roots and the mate of a quotient, and the index set of the pairs          *)
(* (i, boolean) coded in the natural numbers: the pair (i,T) is 2 i and the  *)
(* pair (i,F) is 2 i + 1, so the set of the codes is {n | n DIV 2 IN k}.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CYCLIC_FIBER_GLOBAL_ARCH_POW = prove
 (`!ff z. norm z rpow
            (&2 / &(beal_cyclic_shape_n (beal_cyclic_fiber_s ff))) =
          norm(z pow (beal_cyclic_fiber_k ff)) rpow
            (&2 / beal_cyclic_fiber_d ff)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[COMPLEX_NORM_POW; GSYM RPOW_POW; RPOW_RPOW; NORM_POS_LE] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[beal_cyclic_fiber_d] THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_K_POS) THEN
  MP_TAC(SPEC `beal_cyclic_fiber_s ff` BEAL_CYCLIC_SHAPE_N_POS) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN CONV_TAC REAL_FIELD);;

let BEAL_CYCLIC_FIBER_GLOBAL_EXISTS_ROOT = prove
 (`!ff (x:complex). ?a. a pow (beal_cyclic_fiber_k ff) = x`,
  ASM_SMT_TAC[beal_cyclic_fiber_k; COMPLEX_POW_1; CSQRT]);;

let BEAL_CYCLIC_FIBER_GLOBAL_MATE_DIV = prove
 (`!ff a b. beal_cyclic_fiber_mate ff a / b =
            beal_cyclic_fiber_mate ff (a / b)`,
  ASM_SMT_TAC[beal_cyclic_fiber_mate; complex_div; COMPLEX_MUL_LNEG]);;

let BEAL_CYCLIC_FIBER_GLOBAL_CODE = prove
 (`!i. (2 * i) DIV 2 = i /\ (2 * i + 1) DIV 2 = i /\
       EVEN(2 * i) /\ ~EVEN(2 * i + 1)`,
  ASM_SMT_TAC[]);;

let BEAL_CYCLIC_FIBER_GLOBAL_PAIRS = prove
 (`!k:num->bool.
        FINITE k
        ==> FINITE {n | n DIV 2 IN k} /\
            CARD {n | n DIV 2 IN k} = 2 * CARD k /\
            (!h:num->real.
                sum {n | n DIV 2 IN k} h =
                sum k (\i. h(2 * i) + h(2 * i + 1)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{n | n DIV 2 IN k} =
    IMAGE (\i. 2 * i) k UNION IMAGE (\i. 2 * i + 1) k`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `DISJOINT (IMAGE (\i. 2 * i) (k:num->bool)) (IMAGE (\i. 2 * i + 1) k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    X_GEN_TAC `n:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:num` (ASSUME_TAC o CONJUNCT1))
     (X_CHOOSE_THEN `j:num` (MP_TAC o CONJUNCT1))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_UNION; FINITE_IMAGE; DISJOINT; CARD_IMAGE_INJ];
    ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE; SUM_IMAGE; EQ_MULT_LCANCEL;
      EQ_ADD_RCANCEL; ARITH_EQ; SUM_ADD; o_DEF]]);;

(* Bound a sum of input gains across all primes. *)

let BEAL_CYCLIC_FIBER_BOUND = prove
 (`!ff m j (k:num->bool) xx yy h gg (g:num->real).
          beal_cyclic_fiber_valid ff m j /\
          FINITE k /\ ~(k = {}) /\
          beal_cyclic_fiber_family ff k xx yy /\
          beal_cyclic_has_prime_sum g gg /\
          &9 <= h /\
          (!em i. ring_homomorphism(algebraic_numbers,complex_ring) em /\
                  i IN k
                  ==> beal_cyclic_fiber_arch ff (em(xx i)) (em(yy i)) <= h) /\
          (!p f. beal_pabs p f
                 ==> ?u:num->real.
                        (!i. i IN k
                             ==> beal_cyclic_fiber_input ff p f m j
                                   (xx i) (yy i) (u i)) /\
                        &(CARD k) * g p <= sum k u)
          ==> gg <= h + beal_cyclic_fiber_expense ff (CARD k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* Roots a0 i, b0 i of X i, Y i (BEAL_CYCLIC_FIBER_GLOBAL_EXISTS_ROOT), a  *)
  (* root w of the shape and the envelope.                                   *)
  MAP_EVERY (fun (v,x) -> X_CHOOSE_TAC v (REWRITE_RULE[SKOLEM_THM]
     (GEN `i:num` (SPECL [`ff:beal_cyclic_fiber`; x]
        BEAL_CYCLIC_FIBER_GLOBAL_EXISTS_ROOT))))
   [`a0:num->complex`,`(xx:num->complex) i`;
    `b0:num->complex`,`(yy:num->complex) i`] THEN
  X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC
   (SPEC `beal_cyclic_fiber_s ff` BEAL_CYCLIC_SHAPE_EXISTS_ROOT) THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_ENVELOPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:complex->bool` STRIP_ASSUME_TAC) THEN
  (* The index set k2 of the pairs (i, boolean): 2 i and 2 i + 1; the points *)
  (* a n, b n.                                                               *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_FIBER_GLOBAL_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k2 = {n | n DIV 2 IN (k:num->bool)}` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n IN k2 <=> n DIV 2 IN (k:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "k2" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `k2:num->bool`)) THEN
  ABBREV_TAC
   `a = \n. if EVEN n then (a0:num->complex) (n DIV 2)
            else beal_cyclic_fiber_mate ff (a0 (n DIV 2))` THEN
  ABBREV_TAC `b = \n. (b0:num->complex) (n DIV 2)` THEN
  SUBGOAL_THEN
   `(!n. (a:num->complex) n pow (beal_cyclic_fiber_k ff) = xx (n DIV 2)) /\
    (!n. (b:num->complex) n pow (beal_cyclic_fiber_k ff) = yy (n DIV 2)) /\
    (!n. EVEN n
         ==> (a:num->complex) n / b n = a0 (n DIV 2) / b0 (n DIV 2)) /\
    (!n. ~EVEN n
         ==> (a:num->complex) n / b n =
             beal_cyclic_fiber_mate ff (a0 (n DIV 2) / b0 (n DIV 2)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_FIBER_MATE_POW; BEAL_CYCLIC_FIBER_GLOBAL_MATE_DIV];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
   (fun th -> is_eq(concl th) && is_abs(lhand(concl th))))) THEN
  SUBGOAL_THEN
   `!n. n DIV 2 IN (k:num->bool)
        ==> (a:num->complex) n IN ring_carrier algebraic_numbers /\
            (b:num->complex) n IN ring_carrier algebraic_numbers /\
            a n / b n IN r`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n DIV 2` o CONJUNCT1 o
      GEN_REWRITE_RULE I [beal_cyclic_fiber_family]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_FIBER_GLOBAL_ROOT_ALG] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `n DIV 2` o check
     (fun th -> free_in `r:complex->bool` (concl th) &&
                free_in `xx:num->complex` (concl th))) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_DIV];
    ALL_TAC] THEN
  (* The net prime sum and the zero cap. *)
  SUBGOAL_THEN
   `beal_cyclic_has_prime_sum (\p. g p - beal_cyclic_fiber_loss ff p)
                              (gg - beal_cyclic_fiber_total_loss ff)`
  (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cyclic_has_prime_sum]) THENL
   [ASM_SIMP_TAC[BEAL_CYCLIC_HAS_PRIME_SUM_SUB; BEAL_CYCLIC_FIBER_SUM_LOSS];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[beal_cyclic_has_prime_sum]
    BEAL_CYCLIC_HAS_PRIME_SUM_ZERO) THEN
  SUBGOAL_THEN `?n0. n0 DIV 2 IN (k:num->bool)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(k:num->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `2 * i` THEN
    ASM_REWRITE_TAC[BEAL_CYCLIC_FIBER_GLOBAL_CODE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k2:num->bool = {}) /\ &0 < &(CARD(r:complex->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  (* The global inequality for the points a n / b n, n in k2. *)
  MP_TAC BEAL_CYCLIC_BRIDGE THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_cyclic_fiber_s ff`; `w:complex`; `r:complex->bool`; `k2:num->bool`;
    `a:num->complex`; `b:num->complex`; `beal_cyclic_fiber_q ff`; `h:real`;
    `\p. g p - beal_cyclic_fiber_loss ff p`; `\p:num. &0`]) THEN
  ASM_REWRITE_TAC[BEAL_CYCLIC_FIBER_ONE_LT_Q; REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [(* At infinity (BEAL_CYCLIC_FIBER_GLOBAL_ARCH_POW). *)
      ASM_SMT_TAC[BEAL_CYCLIC_FIBER_GLOBAL_ARCH_POW; BEAL_QBAR_HOM_CLAUSES;
        beal_cyclic_fiber_arch];
      (* At the finite places. *)
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `f:complex->real`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `!i. i IN k
            ==> ?x y. beal_cyclic_shape_local (beal_cyclic_fiber_s ff) p f
                        (beal_cyclic_fiber_q ff)
                        ((a0:num->complex) i / b0 i) x /\
                      beal_cyclic_shape_local (beal_cyclic_fiber_s ff) p f
                        (beal_cyclic_fiber_q ff)
                        (beal_cyclic_fiber_mate ff (a0 i / b0 i)) y /\
                      &2 * (u i - beal_cyclic_fiber_loss ff p) <= x + y`
      MP_TAC THENL
       [ASM_SMT_TAC[BEAL_CYCLIC_FIBER_INPUT_GAIN; COMPLEX_POW_DIV];
        ALL_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
       [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `da:num->real`
       (X_CHOOSE_THEN `db:num->real` ASSUME_TAC)) THEN
      EXISTS_TAC
       `\n. if EVEN n then (da:num->real) (n DIV 2) else db (n DIV 2)` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BEAL_CYCLIC_FIBER_INPUT_PAD_MIN];
        TRANS_TAC REAL_LE_TRANS
         `sum k (\i. &2 * ((u:num->real) i -
                           beal_cyclic_fiber_loss ff p))` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[SUM_LMUL; SUM_SUB; SUM_CONST] THEN
          ASM_SMT_TAC[];
          MATCH_MP_TAC SUM_LE THEN
          ASM_SMT_TAC[BEAL_CYCLIC_FIBER_GLOBAL_CODE;
            BEAL_CYCLIC_FIBER_INPUT_PAD_MIN]]]];
    ALL_TAC] THEN
  (* The frame size: n CARD r / 2 <= d CARD k. *)
  REWRITE_TAC[beal_cyclic_fiber_expense] THEN
  SUBGOAL_THEN
   `log(&(beal_cyclic_shape_n (beal_cyclic_fiber_s ff)) *
        &(CARD(r:complex->bool)) / &2) <=
    log(beal_cyclic_fiber_d ff * &(CARD(k:num->bool)))`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; BEAL_CYCLIC_SHAPE_N_POS];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_fiber_d] THEN
  MP_TAC(SPECL
   [`&(beal_cyclic_shape_n (beal_cyclic_fiber_s ff))`;
    `&(CARD(r:complex->bool))`;
    `&2 * &(CARD(k:num->bool)) * &(beal_cyclic_fiber_k ff)`]
   REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_OF_NUM_MUL]);;
