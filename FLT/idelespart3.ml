(* ========================================================================= *)
(* Integrals against the S-part measure of products of functions of the      *)
(* valuations at finitely many primes: translation by uniformizer ideles.    *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/floor.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "Library/pocklington.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Multivariate/measure.ml";;
needs "ANT/places.ml";;
needs "Library/sl2z.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haaropensub.ml";;
needs "FLT/idelemaxcompact.ml";;
needs "FLT/idelespart.ml";;
needs "FLT/idelespart2.ml";;
type_invention_error := true;;

let idelespart3_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: a function on the integers invariant under n -> n + 1 is         *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INT_SHIFT_INVARIANT = prove
 (`!g:int->B. (!n. g(n + &1) = g n) ==> !n. g n = g(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. (g:int->B)(&j) = g(&0) /\ g(--(&j)) = g(&0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[INT_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: for g invariant under the uniformizer ideles of a finite set t    *)
(* of nonzero primes outside b and finitely supported phv P (P in t), the    *)
(* integral over the units outside b UNION t of g x times the product over   *)
(* t of phv P (v_P(x)) is the integral of g over the units outside b         *)
(* times the product over t of the sums of phv P (translation by the         *)
(* uniformizers and left invariance of the Haar measure).                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* General: for a left invariant measure and an element u whose              *)
(* translation keeps the set U and the function h and raises the integer     *)
(* valued v by 1, the integral over U of c(v x) * h x for finitely           *)
(* supported c is the sum of c times the integral of h over the level      *)
(* v = 0 of U (all levels of v have the same integral).                      *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_REAL_INTEGRAL_MUL_LEVELS = prove
 (`!(G:X group) (m:X measure_space) u (v:X->int) (h:X->real) U U0
    (c:int->real).
        left_invariant_measure G m /\ u IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> (group_mul G u x IN U <=> x IN U) /\
                 v(group_mul G u x) = v x + &1 /\
                 h(group_mul G u x) = h x /\
                 (x IN U /\ v x = &0 <=> x IN U0)) /\
        FINITE {n | ~(c n = &0)} /\
        measure_real_integrable m (\x. if x IN U0 then h x else &0)
        ==> measure_real_integrable m
              (\x. if x IN U then c(v x) * h x else &0) /\
            measure_real_integral m
              (\x. if x IN U then c(v x) * h x else &0) =
            sum {n | ~(c n = &0)} c *
            measure_real_integral m (\x. if x IN U0 then h x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:X measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (measure_real_integrable m
          (\x:X. if x IN U /\ (v:X->int) x = n then (h:X->real) x else &0) <=>
         measure_real_integrable m (\x. if x IN U0 then h x else &0)) /\
        measure_real_integral m
          (\x:X. if x IN U /\ (v:X->int) x = n then (h:X->real) x else &0) =
        measure_real_integral m (\x. if x IN U0 then h x else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `\n. measure_real_integrable m
           (\x:X. if x IN U /\ (v:X->int) x = n then (h:X->real) x else &0),
          measure_real_integral m
           (\x:X. if x IN U /\ (v:X->int) x = n then (h:X->real) x else &0)`
     INT_SHIFT_INVARIANT) THEN
    REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL
     [X_GEN_TAC `n:int` THEN
      MP_TAC(ISPECL
       [`G:X group`; `m:X measure_space`; `u:X`;
        `\x:X. if x IN U /\ (v:X->int) x = n + &1 then (h:X->real) x
               else &0`]
        LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[]
       `(a <=> a') /\ (i:real) = i'
        ==> (a <=> b) /\ i = j ==> (b <=> a') /\ j = i'`) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_EQ_ON THEN
      ASM_SIMP_TAC[INT_EQ_ADD_RCANCEL];
      ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:X. if x IN U then (c:int->real)((v:X->int) x) * (h:X->real) x
           else &0) =
    (\x. sum {n | ~(c n = &0)}
             (\n. c n * (if x IN U /\ v x = n then h x else &0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    ASM_CASES_TAC `(x:X) IN U` THEN
    ASM_REWRITE_TAC[COND_RAND; REAL_MUL_RZERO; SUM_0] THEN
    SUBGOAL_THEN
     `!n. (if (v:X->int) x = n then (c:int->real) n * (h:X->real) x
           else &0) =
          (if n = v x then c(v x) * h x else &0)`
     (fun th -> REWRITE_TAC[th]) THENL [MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUM_DELTA; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(c:int->real)((v:X->int) x) = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUM; MEASURE_REAL_INTEGRAL_LMUL;
    SUM_RMUL]);;

let UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION = prove
 (`!(k:A ring) (m:adele measure_space) (g:adele->real)
    (phv:(A->bool)->int->real) (b:(A->bool)->bool).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        measure_real_integrable m (\x. if x IN unit_ideles_outside k b then g
            x else &0)
        ==> !t. FINITE t /\
                (!P. P IN t
                     ==> prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\ ~(P IN b) /\
                         FINITE {n | ~(phv P n = &0)} /\
                         !x. ring_unit (adele_ring k) x
                             ==> g(ring_mul (adele_ring k)
                                    (uniformizer_idele k P) x) = g x)
                ==> measure_real_integrable m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) /\
                    measure_real_integral m
                      (\x. if x IN unit_ideles_outside k (b UNION t)
                           then g x * product t (\P. phv P
                    (finite_adele_valuation
                (ring_of_integers k) P (SND x))) else &0) =
                    measure_real_integral m (\x. if x IN unit_ideles_outside
                    k b then g x else &0) *
                    product t (\P. sum {n | ~(phv P n = &0)} (phv P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `left_invariant_measure (unit_group(adele_ring (k:A ring))) m`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[UNION_EMPTY; PRODUCT_CLAUSES; REAL_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    ASSUME_TAC) THEN MP_TAC ih) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[SET_RULE
   `(b:(A->bool)->bool) UNION (Q INSERT t) = Q INSERT (b UNION t)`] THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = b * a * c`] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`uniformizer_idele (k:A ring) Q`;
    `\x:adele. finite_adele_valuation (ring_of_integers (k:A ring)) Q (SND x)`;
    `\x:adele.
        g x * product t (\P. phv P (finite_adele_valuation
                                    (ring_of_integers (k:A ring)) P (SND x)))`;
    `unit_ideles_outside (k:A ring) (Q INSERT (b UNION t))`;
    `unit_ideles_outside (k:A ring) (b UNION t)`;
    `(phv:(A->bool)->int->real) Q`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
     LEFT_INVARIANT_MEASURE_REAL_INTEGRAL_MUL_LEVELS)) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (k:A ring))
        (ring_mul (adele_ring k) (uniformizer_idele k Q) x) /\
      !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P
                (SND(ring_mul (adele_ring k) (uniformizer_idele k Q) x)) =
              (if P = Q then &1 else &0) +
              finite_adele_valuation (ring_of_integers k) P (SND x)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_MUL; IDELE_FINITE_VALUATION_MUL_INV];
      ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[UNIT_IDELES_OUTSIDE];
        INT_ARITH_TAC;
        AP_TERM_TAC THEN ASM_SMT_TAC[PRODUCT_EQ];
        ASM_SMT_TAC[UNIT_IDELES_OUTSIDE]]];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: every unit idele is a unit outside a finite set of nonzero       *)
(* primes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_COVER = prove
 (`!(k:A ring) (x:adele).
        number_field k /\ ring_unit (adele_ring k) x
        ==> ?T. FINITE T /\
                (!P. P IN T
                     ==> prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})) /\
                x IN unit_ideles_outside k T`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
             (SND(x:adele)) = &0)}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `SND(x:adele)`]
      FINITE_ADELE_VALUATION_FINITE) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD; adele_ring;
      RING_UNIT_PROD_RING];
    SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General: a number field has countably many nonzero primes.                *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_NONZERO_PRIME_IDEALS = prove
 (`!k:A ring.
        number_field k
        ==> COUNTABLE {P | prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
  ASM_SMT_TAC[COUNTABLE_NOETHERIAN_RING_IDEALS; NOETHERIAN_RING_OF_INTEGERS;
    COUNTABLE_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* General: the integral of f for the S-part measure is the integral over    *)
(* the units outside s of f composed with the S-part map.                    *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_REAL_INTEGRAL_PART = prove
 (`!(k:A ring) (s:(A->bool)->bool) (m:adele measure_space) (f:adele->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> (measure_real_integrable (s_part_measure k s m) f <=>
             measure_real_integrable m
               (\x. if x IN unit_ideles_outside k s
                    then f(idele_part_at k s x) else &0)) /\
            measure_real_integral (s_part_measure k s m) f =
            measure_real_integral m
              (\x. if x IN unit_ideles_outside k s
                   then f(idele_part_at k s x) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN unit_ideles_outside (k:A ring) s ==> ring_unit (adele_ring k) x`
  ASSUME_TAC THENL
   [SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[s_part_measure; MEASURE_REAL_INTEGRAL_PUSHFORWARD;
               RESTRICT_MEASURE; IN_ELIM_THM; IDELE_PART_AT_UNIT;
               MEASURE_REAL_INTEGRAL_RESTRICT; o_THM;
                 UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS]);;

(* ------------------------------------------------------------------------- *)
(* General: the S-part map is invariant under multiplication by the          *)
(* uniformizer idele of a nonzero prime outside s.                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_UNIFORMIZER_MUL = prove
 (`!(k:A ring) (s:(A->bool)->bool) P
    (x:adele).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(P IN s) /\ x IN ring_carrier(adele_ring k)
        ==> idele_part_at k s
              (ring_mul (adele_ring k) (uniformizer_idele k P) x) =
            idele_part_at k s x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[idele_part_at; PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[UNIFORMIZER_IDELE_MUL_FST]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(q:A->bool = P)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(x:adele) IN ring_carrier(adele_ring (k:A ring))` THEN
  SPEC_TAC(`x:adele`,`x:adele`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              uniformizer_idele] THEN
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM;
                              cartesian_product; RING_OF_INTEGERS]) THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
               RING_OF_INTEGERS; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* General: a finite set whose points all lie in some member of an           *)
(* increasing sequence of sets lies in all members from some index on.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBSET_INCREASING_SEQUENCE = prove
 (`!(L:num->B->bool) M.
        (!i j. i <= j ==> L i SUBSET L j) /\ FINITE M /\
        (!a. a IN M ==> ?N. a IN L N)
        ==> ?N0. !n. N0 <= n ==> M SUBSET L n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`M:B->bool`,`M:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [MESON_TAC[EMPTY_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: for an increasing exhaustion L N of the points satisfying ok     *)
(* by finite sets and factors 1 <= S N P <= Z P with S N P -> Z P, the       *)
(* products over L N of S N tend to the supremum of the products of Z        *)
(* over the finite sets of such points (bounded by b). Its finite            *)
(* product-of-limits step copies REALLIM_PRODUCT_FINITE                      *)
(* (Probability/clt.ml, outside the closure).                                *)
(* ------------------------------------------------------------------------- *)

let REALLIM_PRODUCT_EXHAUSTION_SUP = prove
 (`!(ok:B->bool) (L:num->B->bool) (S:num->B->real) (Z:B->real) b.
        (!N. FINITE (L N) /\ !P. P IN L N ==> ok P) /\
        (!m n. m <= n ==> L m SUBSET L n) /\
        (!P. ok P ==> ?N. P IN L N) /\
        (!N P. ok P ==> &1 <= S N P /\ S N P <= Z P) /\
        (!P. ok P ==> ((\N. S N P) ---> Z P) sequentially) /\
        (!M. FINITE M /\ (!P. P IN M ==> ok P) ==> product M Z <= b)
        ==> ((\N. product (L N) (S N)) --->
             sup {product M Z | FINITE M /\ (!P. P IN M ==> ok P)})
            sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `X = {product M (Z:B->real) | FINITE M /\
                                          (!P:B. P IN M ==> ok P)}` THEN
  MP_TAC(ISPEC `X:real->bool` SUP) THEN ANTS_TAC THENL
   [EXPAND_TAC "X" THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`product {} (Z:B->real)`; `{}:B->bool`] THEN
      REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
      EXISTS_TAC `b:real` THEN ASM_SMT_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "supu") (LABEL_TAC "supl"))] THEN
  SUBGOAL_THEN
   `!M. FINITE M ==> (!P:B. P IN M ==> ok P)
        ==> ((\N. product M ((S:num->B->real) N)) ---> product M Z)
            sequentially`
  (LABEL_TAC "lim") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[PRODUCT_CLAUSES; REALLIM_CONST; FORALL_IN_INSERT] THEN
    ASM_SMT_TAC[REALLIM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. FINITE M ==> (!P:B. P IN M ==> ok P)
        ==> ?N0. !n. N0 <= n ==> M SUBSET (L:num->B->bool) n`
  (LABEL_TAC "exh") THENL
   [ASM_SIMP_TAC[FINITE_SUBSET_INCREASING_SEQUENCE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!M N. M SUBSET (L:num->B->bool) N
          ==> product M ((S:num->B->real) N) <= product (L N) (S N)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(L:num->B->bool) N = M UNION (L N DIFF M)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_UNION; FINITE_DIFF;
                 SET_RULE `DISJOINT (s:B->bool) (t DIFF s)`;
                   FINITE_SUBSET] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRODUCT_POS_LE; FINITE_SUBSET];
      ASM_SMT_TAC[PRODUCT_ONE; PRODUCT_LE; FINITE_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. product ((L:num->B->bool) N) ((S:num->B->real) N) <= sup X`
  ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC REAL_LE_TRANS
     `product ((L:num->B->bool) N) (Z:B->real)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[PRODUCT_LE];
      USE_THEN "supu" MATCH_MP_TAC THEN EXPAND_TAC "X" THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?x. x IN X /\ sup X - e / &2 < x` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(x:real) IN X` THEN EXPAND_TAC "X" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REMOVE_THEN "exh" (MP_TAC o SPEC `M:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `M:B->bool`) THEN
  ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For f >= 0 integrable for the S-part measure and phv P >= 0 with phv P 0  *)
(* = 1 off s, summable over the integers (the sum = sum over n >= 0 of phv P *)
(* n + sum over n >= 1 of phv P (-n), partial products bounded), f(S-part of *)
(* a) times the product of phv P (v_P(a)) over the primes off s with v_P(a)  *)
(* <> 0 is integrable and its integral is the S-part integral of f times the *)
(* supremum over finite sets L of primes off s of the products of the sums   *)
(* (monotone convergence over truncations and an exhaustion of the primes).  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* General: monotone convergence for nonnegative approximants that are       *)
(* eventually equal to g at every point and whose integrals converge: g is   *)
(* integrable and its integral is the limit of their integrals.              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_POS_MONOTONE_EVENTUALLY = prove
 (`!(m:A measure_space) (f:num->A->real) g c l.
        (!n. measure_real_integrable m (f n) /\
             measure_real_integral m (f n) = c n) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (c ---> l) sequentially /\
        (!x. x IN measure_carrier m ==> ?N. !n. N <= n ==> f n x = g x)
        ==> measure_real_integrable m g /\ measure_real_integral m g = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
  REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC_ALL MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[REALLIM_EVENTUALLY;
    EVENTUALLY_SEQUENTIALLY; REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY]);;

let S_PART_MEASURE_INTEGRAL_MUL_FINPROD_SUP = prove
 (`!(k:A ring) (m:adele measure_space) (s:(A->bool)->bool)
    (f:adele->real)
    (phv:(A->bool)->int->real).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        FINITE s /\
        (!P. P IN s
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!a. &0 <= f a) /\
        measure_real_integrable (s_part_measure k s m) f /\
        (!P. prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s)
             ==> (!n. &0 <= phv P n) /\ phv P (&0) = &1 /\
                 real_summable (from 0) (\n. phv P (&n)) /\
                 real_summable (from 1) (\n. phv P (--(&n)))) /\
        (?B. !L. FINITE L /\ (!P. P IN L ==> prime_ideal (ring_of_integers k)
          P /\
       ~(P = {ring_0 k}) /\ ~(P IN s))
                 ==> product L
                       (\P. real_infsum (from 0) (\n. phv P (&n)) +
                            real_infsum (from 1) (\n. phv P (--(&n)))) <= B)
        ==> measure_real_integrable m
              (\a. f(idele_part_at k s a) *
                   product {P | prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s) /\
                                ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
                     (\P. phv P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))) /\
            measure_real_integral m
              (\a. f(idele_part_at k s a) *
                   product {P | prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ ~(P IN s) /\
                                ~(finite_adele_valuation
       (ring_of_integers k) P (SND a) = &0)}
                     (\P. phv P (finite_adele_valuation
       (ring_of_integers k) P (SND a)))) =
            measure_real_integral (s_part_measure k s m) f *
            sup {product L
                   (\P. real_infsum (from 0) (\n. phv P (&n)) +
                        real_infsum (from 1) (\n. phv P (--(&n)))) |
                 FINITE L /\ (!P. P IN L ==> prime_ideal (ring_of_integers k)
                   P /\
       ~(P = {ring_0 k}) /\ ~(P IN s))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier m = {x | ring_unit (adele_ring (k:A ring)) x}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `?g:adele->real. !x. f(idele_part_at (k:A ring) s x) = g x`
  (X_CHOOSE_THEN `g:adele->real` (LABEL_TAC "gdef")) THENL
   [EXISTS_TAC `\x:adele. (f:adele->real)(idele_part_at (k:A ring) s x)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL S_PART_MEASURE_REAL_INTEGRAL_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P (x:adele). prime_ideal (ring_of_integers (k:A ring)) P /\
       ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ring_unit (adele_ring k) x
          ==> (g:adele->real)(ring_mul (adele_ring k) (uniformizer_idele k
       P) x) =
              g x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "gdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC IDELE_PART_AT_UNIFORMIZER_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:num->(A->bool). !P. prime_ideal (ring_of_integers (k:A ring)) P /\
                           ~(P = {ring_0 k}) ==> ?i. P = e i`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
                       ~(P = {ring_0 k})}` COUNTABLE_AS_IMAGE_SUBSET) THEN
    ASM_SIMP_TAC[COUNTABLE_NONZERO_PRIME_IDEALS; SUBSET; IN_ELIM_THM; IN_IMAGE;
      IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?L. !N. {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
     k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ P IN IMAGE (e:num->(A->bool)) (0..N)} =
            (L:num->(A->bool)->bool) N`
  (X_CHOOSE_THEN `L:num->(A->bool)->bool` (LABEL_TAC "Ldef")) THENL
   [EXISTS_TAC `\N. {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
     {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ P IN IMAGE (e:num->(A->bool)) (0..N)}` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N P. P IN (L:num->(A->bool)->bool) N <=>
          prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ?i. i <= N /\ P = (e:num->(A->bool)) i`
  (LABEL_TAC "Lmem") THENL
   [USE_THEN "Ldef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. FINITE ((L:num->(A->bool)->bool) N) /\ (!P. P IN L N ==> prime_ideal
     (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (e:num->(A->bool)) (0..N)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; SUBSET; IN_IMAGE; IN_NUMSEG] THEN
    MESON_TAC[LE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i <= j ==> (L:num->(A->bool)->bool) i SUBSET L j`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
    {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> ?N. P IN (L:num->(A->bool)->bool) N`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LE_REFL]; ALL_TAC] THEN
  REMOVE_THEN "Lmem" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `?TN. !N. IMAGE (\i. &i) (0..N) UNION IMAGE (\i. --(&i)) (1..N) =
             (TN:num->int->bool) N`
  (X_CHOOSE_THEN `TN:num->int->bool` (LABEL_TAC "Tdef")) THENL
   [EXISTS_TAC `\N. IMAGE (\i. &i:int) (0..N) UNION
                   IMAGE (\i. --(&i):int) (1..N)` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. i <= j ==> (TN:num->int->bool) i SUBSET TN j) /\
    (!N. &0 IN TN N) /\
    (!z:int. ?N0. !N. N0 <= N ==> z IN TN N)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_NUMSEG] THEN
    REPEAT CONJ_TAC THENL
     [MESON_TAC[LE_TRANS];
      MESON_TAC[LE_0];
      ASM_SMT_TAC[INT_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ph. !N P n. (if n IN (TN:num->int->bool) N
                  then (phv:(A->bool)->int->real) P n else &0) =
                 (ph:num->(A->bool)->int->real) N P n`
  (X_CHOOSE_THEN `ph:num->(A->bool)->int->real` (LABEL_TAC "phdef")) THENL
   [EXISTS_TAC `\N P n. if n IN (TN:num->int->bool) N
                        then (phv:(A->bool)->int->real) P n else &0` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!N P n. ~(n IN (TN:num->int->bool) N)
             ==> (ph:num->(A->bool)->int->real) N P n = &0) /\
    (!N P n. n IN TN N ==> ph N P n = (phv:(A->bool)->int->real) P n) /\
    (!N P n. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
      /\
     ~(P IN (s:(A->bool)->bool)) ==> &0 <= ph N P n) /\
    (!N P n. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
      /\
     ~(P IN (s:(A->bool)->bool)) ==> ph N P n <= ph (SUC N) P n)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "phdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
    MP_TAC(SPECL [`N:num`; `SUC N`] (ASSUME
     `!i j. i <= j ==> (TN:num->int->bool) i SUBSET TN j`)) THEN
    REWRITE_TAC[SUBSET; ARITH_RULE `N <= SUC N`] THEN
    DISCH_THEN(MP_TAC o SPEC `n:int`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?SN. !N P. sum (0..N) (\i. (phv:(A->bool)->int->real) P (&i)) +
               sum (1..N) (\i. phv P (--(&i))) =
               (SN:num->(A->bool)->real) N P`
  (X_CHOOSE_THEN `SN:num->(A->bool)->real` (LABEL_TAC "SNdef")) THENL
   [EXISTS_TAC `\N P. sum (0..N) (\i. (phv:(A->bool)->int->real) P (&i)) +
                     sum (1..N) (\i. phv P (--(&i)))` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N P. sum {n | ~((ph:num->(A->bool)->int->real) N P n = &0)} (ph N P) =
          (SN:num->(A->bool)->real) N P`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum ((TN:num->int->bool) N) ((ph:num->(A->bool)->int->real) N P)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum ((TN:num->int->bool) N) ((phv:(A->bool)->int->real) P)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "SNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER;
        IN_IMAGE; IN_NUMSEG; NOT_IN_EMPTY] THEN
      MESON_TAC[INT_POS; INT_OF_NUM_LE;
                INT_ARITH `!a b:int. &0 <= a /\ &1 <= b ==> ~(a = --b)`];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[SUM_IMAGE; INT_EQ_NEG2; INT_OF_NUM_EQ; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Z. !P. real_infsum (from 0) (\n. (phv:(A->bool)->int->real) P (&n)) +
            real_infsum (from 1) (\n. phv P (--(&n))) =
            (Z:(A->bool)->real) P`
  (X_CHOOSE_THEN `Z:(A->bool)->real` (LABEL_TAC "Zdef")) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\P. real_infsum (from 0) (\n. (phv:(A->bool)->int->real) P (&n)) +
         real_infsum (from 1) (\n. phv P (--(&n)))) = (Z:(A->bool)->real)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN USE_THEN "Zdef" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!N P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> &1 <= (SN:num->(A->bool)->real) N P /\
                       SN N P <= (Z:(A->bool)->real) P) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) ==> ((\N. SN N P) ---> Z P) sequentially)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "SNdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Zdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [CONJ_TAC THENL
       [SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= (a:real) /\ &0 <= (b:real) ==> &1 <= (&1 + a) + b`) THEN
        CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(REAL_ARITH `(a:real) <= c /\ (b:real) <= d ==> a + b <= c
          + d`) THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (&n)`;
                         `from 0`; `N:num`] REAL_PARTIAL_SUMS_LE_INFSUM);
          MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (--(&n))`;
                         `from 1`; `N:num`] REAL_PARTIAL_SUMS_LE_INFSUM)] THEN
        ASM_SIMP_TAC[FROM_INTER_NUMSEG; IN_FROM]];
      MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (&n)`; `from 0`]
          REAL_SUMS_INFSUM);
        MP_TAC(ISPECL [`\n. (phv:(A->bool)->int->real) P (--(&n))`; `from 1`]
          REAL_SUMS_INFSUM)] THEN
      ASM_SIMP_TAC[real_sums; FROM_INTER_NUMSEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:adele. &0 <= (g:adele->real) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!S1 P x. ring_unit (adele_ring (k:A ring)) x /\
              x IN unit_ideles_outside k S1 /\
              prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN S1)
              ==> finite_adele_valuation (ring_of_integers k) P (SND x) =
                  &0) /\
    (!S1 S2 x. ring_unit (adele_ring (k:A ring)) x /\
               x IN unit_ideles_outside k S1 /\ S1 SUBSET S2
               ==> x IN unit_ideles_outside k S2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "uval") (LABEL_TAC "umono")) THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    SIMP_TAC[UNIT_IDELES_OUTSIDE; ASSUME `number_field (k:A ring)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_MONOTONE_EVENTUALLY THEN
  MAP_EVERY EXISTS_TAC
   [`\N x. if x IN unit_ideles_outside (k:A ring)
                    (s UNION (L:num->(A->bool)->bool) N)
           then g x *
                product (L N)
                 (\P. (ph:num->(A->bool)->int->real) N P
                       (finite_adele_valuation (ring_of_integers k) P (SND x)))
           else &0`;
    `\N. measure_real_integral (s_part_measure (k:A ring) s m) f *
         product ((L:num->(A->bool)->bool) N) ((SN:num->(A->bool)->real) N)`]
  THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `N:num` THEN
    MP_TAC(INST
     [`(ph:num->(A->bool)->int->real) N`,`phv:(A->bool)->int->real`;
      `s:(A->bool)->bool`,`b:(A->bool)->bool`]
     (SPEC_ALL UNIT_IDELES_OUTSIDE_INTEGRAL_MUL_PRODUCT_VALUATION)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(L:num->(A->bool)->bool) N`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool))` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(TN:num->int->bool) N` THEN
      CONJ_TAC THENL
       [USE_THEN "Tdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
        SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `N:num` THEN GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!N. &0 <= product ((L:num->(A->bool)->bool) N)
                  (\P. (ph:num->(A->bool)->int->real) N P
                    (finite_adele_valuation (ring_of_integers (k:A ring))
       P (SND (x:adele))))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_POS_LE];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `x IN unit_ideles_outside (k:A ring)
               (s UNION (L:num->(A->bool)->bool) (SUC N))`
       (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "umono" MATCH_MP_TAC THEN
        EXISTS_TAC `s UNION (L:num->(A->bool)->bool) N` THEN
        ASM_SIMP_TAC[ARITH_RULE `N <= SUC N`;
          SET_RULE `L1 SUBSET L2 ==> (s:(A->bool)->bool) UNION L1 SUBSET
                                     s UNION L2`];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS
       `product ((L:num->(A->bool)->bool) N)
          (\P. (ph:num->(A->bool)->int->real) (SUC N) P
            (finite_adele_valuation (ring_of_integers (k:A ring))
       P (SND (x:adele))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_LE THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC PRODUCT_SUPERSET THEN CONJ_TAC THENL
         [ASM_SMT_TAC[ARITH_RULE `N <= SUC N`]; ALL_TAC] THEN
        X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `finite_adele_valuation (ring_of_integers (k:A ring))
       Q (SND (x:adele)) = &0` SUBST1_TAC THENL
         [USE_THEN "uval" MATCH_MP_TAC THEN
          ASM_SMT_TAC[];
          ASM_SMT_TAC[]]];
      CONJ_TAC THENL [REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_MUL]];
    MATCH_MP_TAC REALLIM_LMUL THEN
    MATCH_MP_TAC REALLIM_PRODUCT_EXHAUSTION_SUP THEN EXISTS_TAC `B:real` THEN
    ASM_SMT_TAC[];
    GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL UNIT_IDELES_OUTSIDE_COVER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `T0:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:adele)) = &0) ==> P IN T0`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:num->(A->bool)->bool`; `{P | P IN T0 /\ prime_ideal
      (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool))}`]
      FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[LE_REFL]];
      DISCH_THEN(X_CHOOSE_THEN `N1:num`
        (LABEL_TAC "n1" o REWRITE_RULE[SUBSET; IN_ELIM_THM]))] THEN
    MP_TAC(ISPECL [`TN:num->int->bool`;
                   `IMAGE (\P. finite_adele_valuation (ring_of_integers (k:A
                     ring))
       P (SND (x:adele)))
                          {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                            ~(P = {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:adele)) = &0)}`] FINITE_SUBSET_INCREASING_SEQUENCE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `T0:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
        UNDISCH_TAC
         `!z:int. ?N0. !N. N0 <= N ==> z IN (TN:num->int->bool) N` THEN
        MESON_TAC[LE_REFL]];
      DISCH_THEN(X_CHOOSE_THEN `N2:num`
        (LABEL_TAC "n2" o
         REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]))] THEN
    EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(N1:num) <= n /\ (N2:num) <= n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(N1:num) + N2 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "n1" (LABEL_TAC "n1n" o C MP (ASSUME `(N1:num) <= n`) o
                   SPEC `n:num`) THEN
    USE_THEN "n2" (LABEL_TAC "n2n" o C MP (ASSUME `(N2:num) <= n`) o
                   SPEC `n:num`) THEN
    SUBGOAL_THEN
     `x IN unit_ideles_outside (k:A ring)
             (s UNION (L:num->(A->bool)->bool) n)`
     (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "umono" MATCH_MP_TAC THEN
      EXISTS_TAC `T0:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[SUBSET; IN_UNION] THEN
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(Q:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "n1n" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `product {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k}) /\
     ~(P IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       P (SND (x:adele)) = &0)}
              (\P. (ph:num->(A->bool)->int->real) n P (finite_adele_valuation
                (ring_of_integers (k:A ring))
       P (SND (x:adele))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
        USE_THEN "n1n" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q =
        {ring_0 k}) /\
     ~(Q IN (s:(A->bool)->bool))` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `finite_adele_valuation (ring_of_integers (k:A ring))
       Q (SND (x:adele)) = &0` SUBST1_TAC THENL
       [UNDISCH_TAC `~(prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q =
         {ring_0 k}) /\
     ~(Q IN (s:(A->bool)->bool)) /\ ~(finite_adele_valuation (ring_of_integers
       (k:A ring))
       Q (SND (x:adele)) = &0))` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]]]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_UCROSS = prove
 (`!(k:A ring) S.
     unit_ideles_outside k S =
     topspace(infinite_idele_topology k) CROSS
     finite_unit_ideles_outside (ring_of_integers k) S`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; unit_ideles_outside;
              IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY; adele_ring;
              RING_UNIT_PROD_RING] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_unit_ideles_outside; IN_ELIM_THM]
      THEN
  CONV_TAC TAUT);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_F0NE = prove
 (`!k:A ring.
     number_field k
     ==> ~(finite_unit_ideles_outside (ring_of_integers k) {} = {})`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP; subgroup_of; UNIT_GROUP;
    S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_UCROSS; adele_ring;
    PROD_RING; IN_CROSS]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_NZ = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k) /\
     ~ring_unit (infinite_adele_ring k) z
     ==> infinite_idele_norm k z = &0`,
  ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING; infinite_idele_norm; PRODUCT_EQ_0;
    FINITE_COMPLEX_EMBEDDINGS; COMPLEX_NORM_ZERO]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MMUL = prove
 (`!(m:A measure_space) (u:A->real) (g:A->real).
        measure_measurable m (lift o u) /\ measure_measurable m (lift o g)
        ==> measure_measurable m (lift o (\x. u x * g x))`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_REAL_MUL);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MINV = prove
 (`!(m:A measure_space) (g:A->real).
        measure_measurable m (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 < g x)
        ==> measure_measurable m (lift o (\x. inv(g x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `t:real^1->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{y:real^1 | y IN {z:real^1 | &0 < drop z} /\ lift(inv(drop y)) IN
      t}` o
    REWRITE_RULE[measure_measurable]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\y:real^1. lift(inv(drop y))) = lift o inv o drop`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_INV; o_DEF; LIFT_DROP; CONTINUOUS_ON_ID;
        IN_ELIM_THM; REAL_LT_IMP_NZ];
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; LIFT_DROP] THEN
    ASM_MESON_TAC[]]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MEQ = prove
 (`!(m:A measure_space) (g:A->real) (u:A->real).
        measure_measurable m (lift o g) /\
        (!x. x IN measure_carrier m ==> &0 < g x)
        ==> (measure_measurable m (lift o (\x. u x * g x)) <=>
             measure_measurable m (lift o u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `lift o (\x:A. ((u:A->real) x * (g:A->real) x) * inv(g x))`
      THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MMUL THEN
      ASM_SIMP_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MINV];
      ASM_SMT_TAC[o_THM; REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_RID]];
    ASM_SIMP_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MMUL]]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_DENSPOS =
  prove
   (`!(m:A measure_space) (g:A->real) (u:A->real).
          measure_measurable m (lift o g) /\
          (!x. x IN measure_carrier m ==> &0 < g x)
          ==> (measure_real_integrable (density_measure m g) u <=>
               measure_real_integrable m (\x. u x * g x)) /\
              measure_real_integral (density_measure m g) u =
              measure_real_integral m (\x. u x * g x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v:A->real. measure_measurable (density_measure m (g:A->real)) (lift o
       v) <=>
                  measure_measurable m (lift o v)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[measure_measurable; DENSITY_MEASURE_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:A->real.
        measure_measurable m (lift o v) /\
        (!x. x IN measure_carrier m ==> &0 <= v x)
        ==> (measure_real_integrable (density_measure m (g:A->real)) v <=>
             measure_real_integrable m (\x. v x * g x)) /\
            measure_real_integral (density_measure m g) v =
            measure_real_integral m (\x. v x * g x)`
    (LABEL_TAC "dens") THENL
     [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_DENSITY];
      ALL_TAC] THEN
    ASM_CASES_TAC `measure_measurable m (lift o (u:A->real))` THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `~measure_real_integrable (density_measure m (g:A->real))
           (u:A->real) /\
        ~measure_real_integrable m (\x. u x * g x)`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                      S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MEQ];
        ASM_REWRITE_TAC[measure_real_integral]]] THEN
    SUBGOAL_THEN
     `measure_real_integrable (density_measure m (g:A->real)) (u:A->real) <=>
      measure_real_integrable m (\x. u x * g x)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
      ASM_SIMP_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MEQ] THEN
      USE_THEN "dens" (MP_TAC o SPEC `\x. abs((u:A->real) x)`) THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS] THEN
      ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON; REAL_ABS_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `measure_real_integrable m (\x. (u:A->real) x * (g:A->real)
      x)`
    THENL [ALL_TAC; ASM_REWRITE_TAC[measure_real_integral]] THEN
    SUBGOAL_THEN `measure_real_integrable (density_measure m (g:A->real))
      (u:A->real)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG)
        THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "dens" (MP_TAC o SPEC `\x. max ((u:A->real) x) (&0)`) THEN
    USE_THEN "dens" (MP_TAC o SPEC `\x. max (--((u:A->real) x)) (&0)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
      MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL]
                  THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. (u:A->real) x * (g:A->real) x`;
                   `\x. max ((u:A->real) x) (&0) * (g:A->real) x`;
                   `\x. max (--((u:A->real) x)) (&0) * (g:A->real) x`]
           MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_ZT_MEQ];
        ASM_MESON_TAC[]; ASM_SMT_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; GSYM REAL_SUB_RDISTRIB;
                     REAL_ARITH `&0 <= max (a:real) (&0)`;
                     REAL_ARITH `max (a:real) (&0) - max (--a) (&0) = a`]];
      SIMP_TAC[]]);;

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_FD = prove
 (`!(k:A ring) (m:adele measure_space)
    (mi:((A->complex)->complex)measure_space).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> ?c. &0 < c /\
             !t. borel_in (infinite_idele_topology k) t
                 ==> {x | x IN unit_ideles_outside k {} /\ FST x IN t} IN
                     measure_sets
                       (restrict_measure m (unit_ideles_outside k {})) /\
                     ({x | x IN unit_ideles_outside k {} /\ FST x IN t} IN
                      measure_finite
                        (restrict_measure m (unit_ideles_outside k {})) <=>
                      t IN measure_finite
                        (density_measure
                          (restrict_measure mi
                            {z | ring_unit (infinite_adele_ring k) z})
                          (\z. inv(infinite_idele_norm k z)))) /\
                     measure_value
                       (restrict_measure m (unit_ideles_outside k {}))
                       {x | x IN unit_ideles_outside k {} /\ FST x IN t} =
                     c * measure_value
                           (density_measure
                             (restrict_measure mi
                               {z | ring_unit (infinite_adele_ring k) z})
                             (\z. inv(infinite_idele_norm k z))) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(infinite_places (k:A ring) = {})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[infinite_places; IMAGE_EQ_EMPTY; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n (e:num->A->real).
      (!j. j <= n ==> e j IN infinite_places k) /\
      (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w) /\
      (!i j. i <= n /\ j <= n /\ e i = e j ==> i = j)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `infinite_places (k:A ring)` FINITE_INDEX_NUMSEG) THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN
    ABBREV_TAC `N = CARD(infinite_places (k:A ring))` THEN
    SUBGOAL_THEN `1 <= (N:num)` ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->A->real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(N:num) - 1`; `\j. (f:num->A->real)(j + 1)`] THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:A->real`; `i:num`] THEN STRIP_TAC THEN
      EXISTS_TAC `(i:num) - 1` THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> i - 1 + 1 = i`] THEN
      ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `(i:num) + 1 = j + 1 ==> i = j`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL IDELE_LOG_NORMS_KERNEL_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:adele->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `unit_ideles_outside (k:A ring) {} subgroup_of unit_group(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `open_in (idele_topology k) (unit_ideles_outside (k:A ring)
      {})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE]; ALL_TAC] THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) {} IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; OPEN_IMP_BOREL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),
                        unit_group(infinite_adele_ring k))
                       (FST:adele->(A->complex)->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group(adele_ring k))
       (unit_ideles_outside (k:A ring) {})`;
    `subtopology (idele_topology k) (unit_ideles_outside (k:A ring) {})`;
    `unit_group(infinite_adele_ring (k:A ring))`;
    `infinite_idele_topology (k:A ring)`;
    `restrict_measure m (unit_ideles_outside (k:A ring) {})`;
    `density_measure
       (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
       (\z:(A->complex)->complex. inv(infinite_idele_norm k z))`;
    `FST:adele->(A->complex)->complex`;
    `{group_id(subgroup_generated (unit_group(adele_ring k))
        (unit_ideles_outside (k:A ring) {}))}`;
    `d:adele->bool`; `unit_ideles_outside (k:A ring) {}`]
   HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[TRIVIAL_SUBGROUP_OF; COUNTABLE_SING; IN_SING;
    ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP;
    HAAR_MEASURE_RESTRICT_OPEN_SUBGROUP; HAAR_MEASURE_INFINITE_IDELE_DENSITY;
    SECOND_COUNTABLE_SUBTOPOLOGY; SECOND_COUNTABLE_IDELE_TOPOLOGY;
    GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
    CONTINUOUS_MAP_FROM_SUBTOPOLOGY; COMPACT_IN_SUBTOPOLOGY; idele_topology;
      CONTINUOUS_MAP_FST] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_UCROSS;
                SUBTOPOLOGY_CROSS;
                SUBTOPOLOGY_TOPSPACE; OPEN_MAP_FST];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; UNIT_GROUP;
      S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_UCROSS; IMAGE_FST_CROSS;
      TOPSPACE_INFINITE_IDELE_TOPOLOGY;
      S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_F0NE];
    REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; adele_ring; PROD_RING];
    ASM_SIMP_TAC[GROUP_SETMUL_LID; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; UNIT_GROUP;
      RESTRICTION_EXTENSION; IN_NUMSEG; INFINITE_ADELE_RING; RESTRICTION;
      INFINITE_PLACE_EMBEDDING; COMPLEX_NORM_CX; REAL_ABS_NUM; LOG_1];
    ASM_SIMP_TAC[fundamental_domain; IN_SING; RESTRICT_MEASURE; IN_ELIM_THM;
      SUBSET_REFL] THEN
    ASM_SMT_TAC[MEASURE_AE_TRIVIAL; RESTRICT_MEASURE; GROUP_MUL_LID;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* There is C > 0 such that for every Borel g on the infinite ideles, a ->   *)
(* g(infinite part of a) is integrable for the S-part measure at the empty   *)
(* set iff z -> g z / |z| is integrable for the additive Haar measure mi on  *)
(* the infinite adeles, with integral C times that integral.                 *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY =
  prove
 (`!(k:A ring) (m:adele measure_space)
    (mi:((A->complex)->complex)measure_space).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> ?C. &0 < C /\
             !g:((A->complex)->complex)->real.
               borel_measurable_map (infinite_idele_topology k,euclidean)
                                    (lift o g)
               ==> (measure_real_integrable (s_part_measure k {} m)
                      (\a. g(FST a)) <=>
                    measure_real_integrable mi
                      (\z. g z * inv(infinite_idele_norm k z))) /\
                   measure_real_integral (s_part_measure k {} m)
                     (\a. g(FST a)) =
                   C * measure_real_integral mi
                         (\z. g z * inv(infinite_idele_norm k z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_FD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fd"))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:((A->complex)->complex)->real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_IDELE_DENSITY_RADON_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) {} IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; OPEN_IMP_BOREL_IN;
     OPEN_IN_UNIT_IDELES_OUTSIDE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:adele. x IN unit_ideles_outside k {}
            ==> FST x IN {z | ring_unit (infinite_adele_ring k) z}`
  ASSUME_TAC THENL
   [SIMP_TAC[S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_UCROSS;
      FORALL_PAIR_THM; IN_CROSS; TOPSPACE_INFINITE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable (s_part_measure k {} m)
       (\a:adele. g(FST a)) <=>
     measure_real_integrable (pushforward_measure
         (FST:adele->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {}))) g) /\
    measure_real_integral (s_part_measure k {} m)
        (\a:adele. g(FST a)) =
    measure_real_integral (pushforward_measure
            (FST:adele->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {}))) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[S_PART_MEASURE_REAL_INTEGRAL_PART;
                 MEASURE_REAL_INTEGRAL_PUSHFORWARD;
                 MEASURE_REAL_INTEGRAL_RESTRICT; RESTRICT_MEASURE; o_THM;
                   idele_part_at];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex)measure_space) =
    ring_carrier (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; topological_group;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(measure_real_integrable mi
       (\z. g z * inv(infinite_idele_norm k z)) <=>
     measure_real_integrable (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z))) g) /\
    measure_real_integral mi (\z. g z * inv(infinite_idele_norm k z)) =
    measure_real_integral (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z))) g`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL
     [`restrict_measure mi {z | ring_unit (infinite_adele_ring (k:A ring)) z}`;
      `\z:(A->complex)->complex. inv(infinite_idele_norm k z)`;
      `g:((A->complex)->complex)->real`]
        S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_DENSPOS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; REAL_LT_INV_EQ;
                   INFINITE_IDELE_NORM_POS];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; MEASURE_REAL_INTEGRAL_EQ_ON;
      S_PART_MEASURE_EMPTY_INTEGRAL_INFINITE_DENSITY_NZ;
      REAL_INV_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`infinite_idele_topology (k:A ring)`; `(density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z)))`;
            `(pushforward_measure (FST:adele->(A->complex)->complex)
        {z | ring_unit (infinite_adele_ring k) z}
        (restrict_measure m (unit_ideles_outside (k:A ring) {})))`; `c:real`;
    `g:((A->complex)->complex)->real`]
   MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE_SIGNED) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `haar_measure (unit_group(infinite_adele_ring k))
                 (infinite_idele_topology k) (density_measure
        (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
        (\z:(A->complex)->complex. inv(infinite_idele_norm k z)))`
  MP_TAC THENL [ASM_SIMP_TAC[HAAR_MEASURE_INFINITE_IDELE_DENSITY]; ALL_TAC]
      THEN
  REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST:adele->(A->complex)->complex`;
    `{z | ring_unit (infinite_adele_ring (k:A ring)) z}`;
    `restrict_measure m (unit_ideles_outside (k:A ring) {})`]
   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure m (unit_ideles_outside (k:A ring) {})) =
    unit_ideles_outside k {}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY] THEN
  ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE; TOPSPACE_INFINITE_IDELE_TOPOLOGY]);;

the_interface := idelespart3_saved_interface;;
