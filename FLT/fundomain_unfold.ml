(* ========================================================================= *)
(* Unfolding an integral over a fundamental domain.                          *)
(* General measure theory: no adeles.                                        *)
(*                                                                           *)
(* The theorem. Let a group grp act on a measure space m by measure          *)
(* preserving maps, gam a countable subgroup with fundamental domain fd, xs  *)
(* a countable set with an action act2 of gam, and (fx c), c in xs, a        *)
(* family of measurable functions with                                       *)
(*     fx (act2 z c) (act z x) = fx c x   (z in gam)                         *)
(* such that the integrals over fd of the finite partial sums of the norms   *)
(* norm(fx c x) are bounded. Let rs be a set of representatives of the       *)
(* orbits of gam in xs and, for r in rs, ds r ANY fundamental domain of the  *)
(* stabilizer of r in gam. Then                                              *)
(*                                                                           *)
(*     integral over fd of (sum over c in xs of fx c)                        *)
(*       = sum over r in rs of the integral of fx r over ds r,               *)
(*                                                                           *)
(* where each fx r is integrable over ds r, the integrals are summable, the  *)
(* sum over xs is integrable over fd, and the sums are unordered sums        *)
(* (family_sum, family_summable of Multivariate/family_sums.ml):             *)
(*                                                                           *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD_GEN   for functions with values in real^N     *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD       for complex functions (an instance)     *)
(*                                                                           *)
(* The function x |-> family_sum xs (\c. fx c x) is the sum only where the   *)
(* family is summable, that is off a null set (fundamental_domain is the     *)
(* notion almost everywhere, and the measure spaces are complete).           *)
(*                                                                           *)
(* PART 1, GENERAL STATEMENTS:                                               *)
(*                                                                           *)
(*   COUNTABLE_ASCENDING_EXHAUSTION   a countable set is exhausted by an     *)
(*                             ascending sequence of finite subsets          *)
(*   COUNTABLE_INJECTIVE_SECTION   a section of a map on a countable set,    *)
(*                             indexed injectively by natural numbers        *)
(*   USUMS_EXHAUSTION          an unordered sum is the limit of the sums     *)
(*                             over an exhaustion by finite sets             *)
(*   USUM_COMPONENT_EXHAUSTION the same for one component                    *)
(*   USUM_FIBRES_NORM_LE       the sums over the fibres of a map: the norms  *)
(*                             have sums bounded by the bound of the family  *)
(*   USUMMABLE_FIBRES          the sums over the fibres are summable         *)
(*   INFSUM_REINDEX_USUM       a series over a set of natural numbers as an  *)
(*                             unordered sum over the image of an injection  *)
(*   GROUP_ACTION_COUNTABLE_TRANSVERSAL   representatives rp i (i in k, k a  *)
(*                             set of natural numbers) of the left cosets    *)
(*                             of the stabilizer of a point in a countable   *)
(*                             group; i |-> rp i . x enumerates the orbit    *)
(*   MEASURE_MONOTONE_CONVERGENCE_FINITE_SUMS   monotone convergence for     *)
(*                             the sums of functions >= 0 over an ascending  *)
(*                             sequence of finite index sets                 *)
(*   MEASURE_ABSOLUTE_CONVERGENCE_FINITE_SUMS   the same for real functions  *)
(*                             with bounded sums of the integrals of the     *)
(*                             absolute values (positive and negative parts) *)
(*   MEASURE_INTEGRAL_USUM     integral of an unordered sum over a           *)
(*                             countable set = unordered sum of the          *)
(*                             integrals, for measurable f c with bounded    *)
(*                             integrals of the partial sums of the norms    *)
(*   FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATES   the theorem on the union of    *)
(*                             the translates (FLT/fundomain.ml) for         *)
(*                             any fundamental domain of the subgroup and an *)
(*                             invariant integrand                           *)
(*                                                                           *)
(* PART 2, THE UNFOLDING:                                                    *)
(*                                                                           *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD_TRANSLATE   fx c (z^-1 x) = fx (act2 z c) x   *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD_REPRESENTATIVES   a function p from xs to rs  *)
(*                             whose fibres are the orbits                   *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD_ORBIT   one orbit: the integral of fx r over  *)
(*                             a fundamental domain of the stabilizer of r   *)
(*                             is the sum over the orbit of r of the         *)
(*                             integrals over fd                             *)
(*   FUNDAMENTAL_DOMAIN_UNFOLD_GEN, FUNDAMENTAL_DOMAIN_UNFOLD                *)
(*                                                                           *)
(* Method. (1) Sum and integral over fd are exchanged by                     *)
(* MEASURE_INTEGRAL_USUM: the index set is exhausted by an ascending         *)
(* sequence of finite sets; monotone convergence                             *)
(* (MEASURE_MONOTONE_CONVERGENCE_POS) for the norms gives summability        *)
(* almost everywhere, and for the positive and the negative parts of each    *)
(* component it gives an integrable limit function and the limit of the      *)
(* integrals. (2) The sum over xs of the integrals is regrouped by the       *)
(* orbits (FAMILY_SUMS_PARTITION, USUMMABLE_FIBRES). (3) For one orbit, the  *)
(* stabilizer of r has coset representatives rp i indexed by natural         *)
(* numbers;                                                                  *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ     *)
(* gives the integral of fx r over the union of the translates (rp i)^-1 fd  *)
(* as the integral over fd of the series of the translates fx r ((rp i)^-1   *)
(* x) = fx (act2 (rp i) r) x; the union is a fundamental domain of the       *)
(* stabilizer (FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL) and fx r is invariant     *)
(* under the stabilizer, so its integral over ds r is the same               *)
(* (FUNDAMENTAL_DOMAIN_INTEGRAL_EQ of FLT/haarquotient.ml); the series       *)
(* is the unordered sum over the orbit almost                                *)
(* everywhere (INFSUM_REINDEX_USUM), and (1) is applied to the orbit.        *)
(*                                                                           *)
(* Loading: FLT/fundomain.ml (the measure layer) and                         *)
(* FLT/mf_analysis.ml (unordered sums). The file pins the numeral            *)
(* priorities after its needs lines and restores the interface at its        *)
(* end; its text loads with type_invention_error on.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 31 phrases of this file are kept.   *)

let fundomain_unfold_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/fundomain.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := true;;

let fundomain_unfold_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Countable sets: an ascending exhaustion by finite sets (a stronger form   *)
(* of COUNTABLE_EXHAUSTION), and a section of a map on a countable set that  *)
(* is indexed injectively by natural numbers.                                *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_ASCENDING_EXHAUSTION = prove
 (`!s:A->bool.
        COUNTABLE s
        ==> ?t. (!n. FINITE(t n) /\ t n SUBSET s) /\
                (!i j:num. i <= j ==> t i SUBSET t j) /\
                (!u. FINITE u /\ u SUBSET s
                     ==> ?N. !n:num. N <= n ==> u SUBSET t n)`,
  GEN_TAC THEN REWRITE_TAC[COUNTABLE_AS_ASCENDING_FINITE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num->A->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i j. i <= j ==> (t:num->A->bool) i SUBSET t j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (t:num->A->bool) n SUBSET s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{(t:num->A->bool) n | n IN (:num)}`; `u:A->bool`]
    FINITE_SUBSET_UNIONS_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THEN ASM_SMT_TAC[]);;

let COUNTABLE_INJECTIVE_SECTION = prove
 (`!(f:A->B) s.
        COUNTABLE s
        ==> ?k (e:num->A).
                (!i. i IN k ==> e i IN s) /\
                (!i j. i IN k /\ j IN k /\ f(e i) = f(e j) ==> i = j) /\
                (!x. x IN s ==> ?i. i IN k /\ f(e i) = f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:A->B) s` COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num->B`; `k:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "inj")) THEN
  EXISTS_TAC `k:num->bool` THEN
  EXISTS_TAC `\i:num. @x:A. x IN s /\ (f:A->B) x = d i` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i:num. i IN k
            ==> (@x:A. x IN s /\ (f:A->B) x = d i) IN s /\
                f(@x. x IN s /\ f x = d i) = d i`
  (LABEL_TAC "sel") THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums: limits along an exhaustion by finite sets, the sums over  *)
(* the fibres of a map, and the bridge to series over natural numbers.       *)
(* ------------------------------------------------------------------------- *)

let USUMS_EXHAUSTION = prove
 (`!(s:A->bool) (f:A->real^N) l t.
        (f family_sums l) s /\
        (!n. FINITE(t n) /\ t n SUBSET s) /\
        (!u. FINITE u /\ u SUBSET s
             ==> ?N. !n:num. N <= n ==> u SUBSET t n)
        ==> ((\n. vsum (t n) f) --> l) sequentially`,
  ASM_SMT_TAC[family_sums; LIM_SEQUENTIALLY]);;

let USUM_COMPONENT_EXHAUSTION = prove
 (`!(s:A->bool) (f:A->real^N) t j.
        family_summable s f /\
        (!n. FINITE(t n) /\ t n SUBSET s) /\
        (!u. FINITE u /\ u SUBSET s
             ==> ?N. !n:num. N <= n ==> u SUBSET t n)
        ==> ((\n. sum (t n) (\x. f x$j)) ---> family_sum s f$j) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->real^N`; `family_sum s (f:A->real^N)`;
                 `t:num->A->bool`] USUMS_EXHAUSTION) THEN
  ASM_SIMP_TAC[USUMS_USUM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPECL
   [`sequentially`; `\n. vsum ((t:num->A->bool) n) (f:A->real^N)`;
    `j:num`; `family_sum s (f:A->real^N)`] LIM_COMPONENT)) THEN
  REWRITE_TAC[TENDSTO_REAL; o_DEF; VSUM_COMPONENT]);;

let USUM_FIBRES_NORM_LE = prove
 (`!(p:A->B) s (f:A->real^N) b k.
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= b) /\
        FINITE k
        ==> sum k (\i. norm(family_sum {x | x IN s /\ p x = i} f)) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bd") MP_TAC) THEN
  SUBGOAL_THEN
   `!k. FINITE k
        ==> !t. FINITE t /\ t SUBSET {x | x IN s /\ ~((p:A->B) x IN k)}
                ==> sum k (\i. norm(family_sum {x | x IN s /\ p x = i}
                                        (f:A->real^N))) +
                    sum t (\x. norm(f x)) <= b`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[FINITE_EMPTY; SUM_CLAUSES]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `k:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= b - (y + z) ==> (x + y) + z <= b`) THEN
  MATCH_MP_TAC USUM_NORM_LE THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMMABLE_BOUNDED];
    ALL_TAC] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `t UNION u:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (t UNION u) (\x. norm((f:A->real^N) x)) =
    sum t (\x. norm(f x)) + sum u (\x. norm(f x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_UNION THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REAL_ARITH_TAC]);;

let USUMMABLE_FIBRES = prove
 (`!(p:A->B) s (f:A->real^N) k.
        family_summable s f
        ==> family_summable k (\i. family_sum {x | x IN s /\ p x = i} f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  ASM_SMT_TAC[USUM_FIBRES_NORM_LE]);;

let INFSUM_REINDEX_USUM = prove
 (`!(e:num->A) k (f:A->real^N) h.
        (!i j. i IN k /\ j IN k /\ e i = e j ==> i = j) /\
        family_summable (IMAGE e k) f /\
        (!i. i IN k ==> h i = f(e i))
        ==> infsum k h = family_sum (IMAGE e k) f`,
  ASM_SMT_TAC[INFSUM_UNIQUE; SUMS_EQ; o_THM; FAMILY_SUM_REINDEX; USUM_SERIES;
    FAMILY_SUMMABLE_REINDEX]);;

(* ------------------------------------------------------------------------- *)
(* Group actions: a countable group has a system of representatives of the   *)
(* left cosets of the stabilizer of a point that is indexed injectively by   *)
(* natural numbers; it enumerates the orbit.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_COUNTABLE_TRANSVERSAL = prove
 (`!(grp:B group) (s:C->bool) (a:B->C->C) (x:C).
        group_action grp s a /\ x IN s /\ COUNTABLE(group_carrier grp)
        ==> ?(k:num->bool) (rp:num->B).
              (!i. i IN k ==> rp i IN group_carrier grp) /\
              (!z. z IN group_carrier grp
                   ==> ?!i. i IN k /\
                            group_mul grp (group_inv grp (rp i)) z IN
                            group_stabilizer grp a x) /\
              (!i j. i IN k /\ j IN k /\ a (rp i) x = a (rp j) x
                     ==> i = j) /\
              {a z x | z IN group_carrier grp} = IMAGE (\i. a (rp i) x) k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:B. (a:B->C->C) z x`; `group_carrier(grp:B group)`]
    COUNTABLE_INJECTIVE_SECTION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rp:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "sur"))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ACTION_EQ];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over an ascending sequence of finite index sets under the integral:  *)
(* monotone convergence for functions that are not negative, and its         *)
(* consequence for real functions whose absolute values have bounded sums    *)
(* of integrals (the limit function exists almost everywhere and is          *)
(* integrable, and the integrals converge).                                  *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MONOTONE_CONVERGENCE_FINITE_SUMS = prove
 (`!(m:A measure_space) (t:num->C->bool) (h:C->A->real) b.
        (!n. FINITE(t n)) /\ (!n. t n SUBSET t(SUC n)) /\
        (!n c. c IN t n ==> measure_real_integrable m (h c)) /\
        (!n c x. c IN t n /\ x IN measure_carrier m ==> &0 <= h c x) /\
        (!n. sum (t n) (\c. measure_real_integral m (h c)) <= b)
        ==> ?l. measure_real_integrable m l /\
                measure_ae m
                 (\x. ((\n. sum (t n) (\c. h c x)) ---> l x) sequentially) /\
                ((\n. sum (t n) (\c. measure_real_integral m (h c))) --->
                 measure_real_integral m l) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\n (x:A). sum ((t:num->C->bool) n)
                                (\c. (h:C->A->real) c x)`;
                 `b:real`] MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUM] THEN ASM_SMT_TAC[SUM_POS_LE;
    SUM_SUBSET_SIMPLE]);;

let MEASURE_ABSOLUTE_CONVERGENCE_FINITE_SUMS = prove
 (`!(m:A measure_space) (t:num->C->bool) (h:C->A->real) b.
        (!n. FINITE(t n)) /\ (!n. t n SUBSET t(SUC n)) /\
        (!n c. c IN t n ==> measure_real_integrable m (h c)) /\
        (!n. sum (t n) (\c. measure_real_integral m (\x. abs(h c x))) <= b)
        ==> ?l. measure_real_integrable m l /\
                measure_ae m
                 (\x. ((\n. sum (t n) (\c. h c x)) ---> l x) sequentially) /\
                ((\n. sum (t n) (\c. measure_real_integral m (h c))) --->
                 measure_real_integral m l) sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int") ASSUME_TAC))) THEN
  (* The positive and the negative part of each function. *)
  SUBGOAL_THEN
   `!n c. c IN (t:num->C->bool) n
          ==> measure_real_integrable m
                (\x:A. max ((h:C->A->real) c x) (&0)) /\
              measure_real_integrable m (\x. max (--(h c x)) (&0)) /\
              measure_real_integral m (h c) =
              measure_real_integral m (\x. max (h c x) (&0)) -
              measure_real_integral m (\x. max (--(h c x)) (&0)) /\
              measure_real_integral m (\x. max (h c x) (&0)) <=
              measure_real_integral m (\x. abs(h c x)) /\
              measure_real_integral m (\x. max (--(h c x)) (&0)) <=
              measure_real_integral m (\x. abs(h c x))`
  (LABEL_TAC "pn") THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POSNEG; MEASURE_REAL_INTEGRABLE_ABS_EQ;
     MEASURE_REAL_INTEGRAL_LE_AE; MEASURE_AE_TRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. sum ((t:num->C->bool) n)
             (\c. measure_real_integral m
                    (\x:A. max ((h:C->A->real) c x) (&0))) <= b) /\
    (!n. sum (t n)
             (\c. measure_real_integral m
                    (\x. max (--(h c x)) (&0))) <= b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[SUM_LE];
    ALL_TAC] THEN
  (* Monotone convergence for the two parts. *)
  MP_TAC(ISPECL [`m:A measure_space`; `t:num->C->bool`;
                 `\c (x:A). max ((h:C->A->real) c x) (&0)`; `b:real`]
    MEASURE_MONOTONE_CONVERGENCE_FINITE_SUMS) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max a (&0)`] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `t:num->C->bool`;
                 `\c (x:A). max (--((h:C->A->real) c x)) (&0)`; `b:real`]
    MEASURE_MONOTONE_CONVERGENCE_FINITE_SUMS) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max a (&0)`] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lq:A->real` STRIP_ASSUME_TAC) THEN
  (* The difference of the two limits. *)
  EXISTS_TAC `\x:A. (lp:A->real) x - lq x` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x:A. ((\n. sum ((t:num->C->bool) n)
                      (\c. max ((h:C->A->real) c x) (&0))) ---> lp x)
            sequentially /\
            ((\n. sum (t n) (\c. max (--(h c x)) (&0))) ---> lq x)
            sequentially` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_AND]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\n. sum ((t:num->C->bool) n) (\c. (h:C->A->real) c (x:A))) =
      (\n. sum (t n) (\c. max (h c x) (&0)) -
           sum (t n) (\c. max (--(h c x)) (&0)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_SUB; SUM_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REALLIM_SUB];
    SUBGOAL_THEN
     `(\n. sum ((t:num->C->bool) n)
               (\c. measure_real_integral m ((h:C->A->real) c))) =
      (\n. sum (t n)
               (\c. measure_real_integral m (\x:A. max (h c x) (&0))) -
           sum (t n)
               (\c. measure_real_integral m (\x. max (--(h c x)) (&0))))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_SUB; SUM_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REALLIM_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* The integral of an unordered sum over a countable index set: if the       *)
(* functions f c are measurable and the integrals of the finite partial      *)
(* sums of their norms are bounded, then the family (f c x) is summable for  *)
(* almost every x, the sum is integrable, the integrals are summable, and    *)
(* sum and integral may be exchanged. (Where the family is not summable the  *)
(* function x |-> family_sum s (\c. f c x) is unspecified; that set is null  *)
(* and the measure spaces are complete.)                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_USUM = prove
 (`!(m:A measure_space) (s:C->bool) (f:C->A->real^N).
        COUNTABLE s /\
        (!c. c IN s ==> measure_measurable m (f c)) /\
        (?b. !t. FINITE t /\ t SUBSET s
                 ==> measure_real_integrable m
                       (\x. sum t (\c. norm(f c x))) /\
                     measure_real_integral m
                       (\x. sum t (\c. norm(f c x))) <= b)
        ==> (!c. c IN s ==> measure_integrable m (f c)) /\
            measure_ae m (\x. family_summable s (\c. f c x)) /\
            measure_integrable m (\x. family_sum s (\c. f c x)) /\
            family_summable s (\c. measure_integral m (f c)) /\
            measure_integral m (\x. family_sum s (\c. f c x)) =
            family_sum s (\c. measure_integral m (f c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mea")
    (X_CHOOSE_THEN `b:real` (LABEL_TAC "bd")))) THEN
  (* The norms are integrable, and so is each function. *)
  SUBGOAL_THEN
   `!c. c IN s
        ==> measure_real_integrable m (\x:A. norm((f:C->A->real^N) c x))`
  (LABEL_TAC "nin") THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    USE_THEN "bd" (MP_TAC o SPEC `{c:C}`) THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c j. c IN s /\ 1 <= j /\ j <= dimindex(:N)
          ==> measure_real_integrable m (\x:A. (f:C->A->real^N) c x$j)`
  (LABEL_TAC "cin") THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_COMPONENT_NORM;
     MEASURE_MEASURABLE_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN s ==> measure_integrable m ((f:C->A->real^N) c)`
  (LABEL_TAC "fin") THENL
   [ASM_SMT_TAC[measure_integrable];
    ALL_TAC] THEN
  (* The sums of the integrals of the norms are bounded. *)
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET s
        ==> sum u (\c. measure_real_integral m
                         (\x:A. norm((f:C->A->real^N) c x))) <= b`
  (LABEL_TAC "nb") THENL
   [X_GEN_TAC `u:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\c (x:A). norm((f:C->A->real^N) c x)`; `u:C->bool`]
      MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET s
        ==> sum u (\c. norm(measure_integral m ((f:C->A->real^N) c))) <= b`
  (LABEL_TAC "ib") THENL
   [ASM_SMT_TAC[SUM_LE; MEASURE_INTEGRAL_NORM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable s (\c. measure_integral m ((f:C->A->real^N) c))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMMABLE_BOUNDED];
    ALL_TAC] THEN
  (* An ascending exhaustion of s by finite sets. *)
  FIRST_ASSUM(MP_TAC o MATCH_MP COUNTABLE_ASCENDING_EXHAUSTION) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "asc") (LABEL_TAC "exh")))) THEN
  SUBGOAL_THEN `!n. (t:num->C->bool) n SUBSET t(SUC n)` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "asc" MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  (* The norms: monotone convergence gives a bound almost everywhere. *)
  MP_TAC(ISPECL [`m:A measure_space`; `t:num->C->bool`;
                 `\c (x:A). norm((f:C->A->real^N) c x)`; `b:real`]
    MEASURE_MONOTONE_CONVERGENCE_FINITE_SUMS) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "qae") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `measure_ae m
     (\x:A. !u. FINITE u /\ u SUBSET s
                ==> sum u (\c. norm((f:C->A->real^N) c x)) <= q x)`
  (LABEL_TAC "aeb") THENL
   [MATCH_MP_TAC MEASURE_AE_MONO THEN
    ASM_SMT_TAC[REALLIM_LBOUND; TRIVIAL_LIMIT_SEQUENTIALLY;
      EVENTUALLY_SEQUENTIALLY; SUM_SUBSET_SIMPLE; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_ae m (\x:A. family_summable s (\c. (f:C->A->real^N) c x))`
  (LABEL_TAC "aes") THENL
   [ASM_SMT_TAC[MEASURE_AE_MONO; FAMILY_SUMMABLE_BOUNDED];
    ALL_TAC] THEN
  (* Each component of the sum. *)
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N)
        ==> measure_real_integrable m
              (\x:A. family_sum s (\c. (f:C->A->real^N) c x)$j) /\
            measure_real_integral m (\x. family_sum s (\c. f c x)$j) =
            family_sum s (\c. measure_integral m (f c))$j`
  (LABEL_TAC "cmp") THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `t:num->C->bool`;
                   `\c (x:A). (f:C->A->real^N) c x$j`; `b:real`]
      MEASURE_ABSOLUTE_CONVERGENCE_FINITE_SUMS) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN TRANS_TAC REAL_LE_TRANS `sum ((t:num->C->bool) n)
        (\c. measure_real_integral m (\x:A. norm((f:C->A->real^N) c x)))` THEN
      CONJ_TAC THENL
       [ALL_TAC; USE_THEN "nb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_LE_AE;
        MEASURE_REAL_INTEGRABLE_ABS_EQ; MEASURE_AE_TRIVIAL; COMPONENT_LE_NORM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A->real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lae") (LABEL_TAC "lin")))) THEN
    (* The limit function is the component of the sum almost everywhere. *)
    MP_TAC(ISPECL [`m:A measure_space`; `l:A->real`;
                   `\x:A. family_sum s (\c. (f:C->A->real^N) c x)$j`]
      MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MEASURE_AE_MONO THEN
      EXISTS_TAC
       `\x:A. family_summable s (\c. (f:C->A->real^N) c x) /\
              ((\n. sum ((t:num->C->bool) n) (\c. f c x$j)) ---> l x)
              sequentially` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[MEASURE_AE_AND]; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
      EXISTS_TAC
       `\n. sum ((t:num->C->bool) n) (\c. (f:C->A->real^N) c (x:A)$j)` THEN
      ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; USUM_COMPONENT_EXHAUSTION];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    (* The integral of the limit function. *)
    MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\n. sum ((t:num->C->bool) n)
              (\c. measure_real_integral m (\x:A. (f:C->A->real^N) c x$j))`
    THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MP_TAC(ISPECL [`s:C->bool`;
                   `\c. measure_integral m ((f:C->A->real^N) c)`;
                   `t:num->C->bool`; `j:num`]
      USUM_COMPONENT_EXHAUSTION) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[SUM_EQ; MEASURE_INTEGRAL_COMPONENT];
    ALL_TAC] THEN
  (* The conclusions. *)
  ASM_SMT_TAC[measure_integrable; MEASURE_INTEGRAL_EQ_COMPONENTS]);;

(* ------------------------------------------------------------------------- *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ of  *)
(* FLT/fundomain.ml for ANY fundamental domain of the subgroup (that         *)
(* theorem has the union of the translates) and an integrand that is         *)
(* invariant under the subgroup: with representatives rp i (i in k) of the   *)
(* left cosets of stb in gam, the integral of h over a fundamental domain    *)
(* dr of stb is the integral over a fundamental domain fd of gam of the sum  *)
(* of the translates of h.                                                   *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATES = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (stb:B->bool) (fd:A->bool) (dr:A->bool) (k:num->bool) (rp:num->B)
    (h:A->real^N).
        group_action grp (measure_carrier m) act /\
        (!z. z IN group_carrier grp
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        gam subgroup_of grp /\ stb subgroup_of grp /\ stb SUBSET gam /\
        COUNTABLE gam /\
        fundamental_domain gam act m fd /\
        (!i. i IN k ==> rp i IN gam) /\
        (!z. z IN gam
             ==> ?!i. i IN k /\
                      group_mul grp (group_inv grp (rp i)) z IN stb) /\
        fundamental_domain stb act m dr /\
        measure_measurable m h /\
        (!z x. z IN stb /\ x IN measure_carrier m ==> h(act z x) = h x) /\
        (?b. !u. FINITE u /\ u SUBSET k
                 ==> measure_real_integrable (restrict_measure m fd)
                       (\x. sum u (\i. norm(h(act (group_inv grp (rp i))
                                                  x)))) /\
                     measure_real_integral (restrict_measure m fd)
                       (\x. sum u (\i. norm(h(act (group_inv grp (rp i))
                                                  x)))) <= b)
        ==> measure_integrable (restrict_measure m dr) h /\
            measure_integral (restrict_measure m dr) h =
            measure_integral (restrict_measure m fd)
              (\x. infsum k (\i. h(act (group_inv grp (rp i)) x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:real`) THEN
  ABBREV_TAC
   `und = UNIONS {IMAGE ((act:B->A->A) (group_inv grp ((rp:num->B) i))) fd |
                  i IN k}` THEN
  (* The union of the translates is a fundamental domain of stb. *)
  MP_TAC(ISPECL [`grp:B group`; `act:B->A->A`; `m:A measure_space`;
                 `gam:B->bool`; `stb:B->bool`; `fd:A->bool`; `k:num->bool`;
                 `rp:num->B`] FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* The theorem of FLT/fundomain.ml on the union. *)
  MP_TAC(ISPECL [`grp:B group`; `act:B->A->A`; `m:A measure_space`;
                 `gam:B->bool`; `stb:B->bool`; `fd:A->bool`; `k:num->bool`;
                 `rp:num->B`]
    FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPEC `h:A->real^N` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (SUBST1_TAC o SYM))) THEN
  (* From the union to the given fundamental domain of stb. *)
  ASM_SMT_TAC[COUNTABLE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
    FUNDAMENTAL_DOMAIN_INTEGRAL_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
    GROUP_ACTION_FROM_SUBGROUP]);;

(* ========================================================================= *)
(* PART 2. UNFOLDING.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two lemmas on the family: the translate of fx c by the inverse of z is    *)
(* fx (act2 z c); and a function p that sends each element of xs to its      *)
(* representative, whose fibres are the orbits.                              *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_TRANSLATE = prove
 (`!(grp:B group) (act:B->A->A) (sp:A->bool) (gam:B->bool) (xs:C->bool)
    (act2:B->C->C) (fx:C->A->real^N) z c x.
        group_action grp sp act /\ gam subgroup_of grp /\
        (!z c x. z IN gam /\ c IN xs /\ x IN sp
                 ==> fx (act2 z c) (act z x) = fx c x) /\
        z IN gam /\ c IN xs /\ x IN sp
        ==> fx c (act (group_inv grp z) x) = fx (act2 z c) x`,
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; group_action; GROUP_INV;
    GROUP_ACTION_RINV]);;

let FUNDAMENTAL_DOMAIN_UNFOLD_REPRESENTATIVES = prove
 (`!(gam:B->bool) (xs:C->bool) (act2:B->C->C) (rs:C->bool).
        (!c. c IN xs ==> ?!r. r IN rs /\ ?z. z IN gam /\ c = act2 z r) /\
        (!z r. z IN gam /\ r IN rs ==> act2 z r IN xs)
        ==> ?p. (!c. c IN xs ==> p c IN rs) /\
                (!r. r IN rs
                     ==> {c | c IN xs /\ p c = r} = {act2 z r | z IN gam})`,
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One orbit: the integral of fx r over a fundamental domain of the          *)
(* stabilizer of r is the unordered sum, over the orbit of r, of the         *)
(* integrals over the fundamental domain of gam.                             *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_ORBIT = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (xs:C->bool) (act2:B->C->C) (dr:A->bool)
    (fx:C->A->real^N) (r:C).
        group_action grp (measure_carrier m) act /\
        (!z. z IN group_carrier grp
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        gam subgroup_of grp /\ COUNTABLE gam /\
        fundamental_domain gam act m fd /\
        group_action (subgroup_generated grp gam) xs act2 /\
        (!z c x. z IN gam /\ c IN xs /\ x IN measure_carrier m
                 ==> fx (act2 z c) (act z x) = fx c x) /\
        (!c. c IN xs ==> measure_measurable m (fx c)) /\
        (?b. !t. FINITE t /\ t SUBSET xs
                 ==> measure_real_integrable (restrict_measure m fd)
                       (\x. sum t (\c. norm(fx c x))) /\
                     measure_real_integral (restrict_measure m fd)
                       (\x. sum t (\c. norm(fx c x))) <= b) /\
        r IN xs /\
        fundamental_domain {z | z IN gam /\ act2 z r = r} act m dr
        ==> measure_integrable (restrict_measure m dr) (fx r) /\
            measure_integral (restrict_measure m dr) (fx r) =
            family_sum {act2 z r | z IN gam}
                 (\c. measure_integral (restrict_measure m fd) (fx c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2 (LABEL_TAC "mp")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "ga2")
     (CONJUNCTS_THEN2 (LABEL_TAC "eqv") (CONJUNCTS_THEN2 (LABEL_TAC "mea")
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:real` (LABEL_TAC "bd"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fdr"))))))))))) THEN
  (* The fundamental domain and the acting group. *)
  SUBGOAL_THEN `(fd:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [USE_THEN "fd" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  SUBGOAL_THEN `measure_carrier(restrict_measure m (fd:A->bool)) = fd`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated grp gam) = (gam:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN gam ==> (act2:B->C->C) z r IN xs`
  (LABEL_TAC "orb") THENL
   [ASM_SMT_TAC[group_action];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m ((fx:C->A->real^N) r)` ASSUME_TAC THENL
   [USE_THEN "mea" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* The stabilizer of r. *)
  SUBGOAL_THEN
   `group_stabilizer (subgroup_generated grp gam) (act2:B->C->C) r =
    {z | z IN gam /\ act2 z r = r}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_stabilizer]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN gam /\ (act2:B->C->C) z r = r} subgroup_of grp /\
    {z | z IN gam /\ (act2:B->C->C) z r = r} SUBSET gam`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_GROUP_STABILIZER;
     SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x. z IN {z | z IN gam /\ (act2:B->C->C) z r = r} /\
          x IN measure_carrier m
          ==> (fx:C->A->real^N) r ((act:B->A->A) z x) = fx r x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* Representatives of the cosets of the stabilizer, indexed by numbers. *)
  MP_TAC(ISPECL [`subgroup_generated (grp:B group) gam`; `xs:C->bool`;
                 `act2:B->C->C`; `r:C`]
    GROUP_ACTION_COUNTABLE_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin")
   (CONJUNCTS_THEN2 (LABEL_TAC "cos")
    (CONJUNCTS_THEN2 (LABEL_TAC "inj") SUBST1_TAC))) THEN
  (* The translates of fx r are the functions of the orbit. *)
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN measure_carrier m
          ==> (fx:C->A->real^N) r
                ((act:B->A->A) (group_inv grp ((rp:num->B) i)) x) =
              fx ((act2:B->C->C) (rp i) r) x`
  (LABEL_TAC "tr") THENL
   [ASM_SMT_TAC[FUNDAMENTAL_DOMAIN_UNFOLD_TRANSLATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET k
        ==> measure_real_integrable (restrict_measure m fd)
              (\x:A. sum u (\i. norm((fx:C->A->real^N) r
                        ((act:B->A->A) (group_inv grp ((rp:num->B) i)) x)))) /\
            measure_real_integral (restrict_measure m fd)
              (\x. sum u (\i. norm(fx r (act (group_inv grp (rp i)) x)))) <=
            b`
  (LABEL_TAC "bk") THENL
   [X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`restrict_measure m (fd:A->bool)`;
      `\x:A. sum u (\i. norm((fx:C->A->real^N) r
                ((act:B->A->A) (group_inv grp ((rp:num->B) i)) x)))`;
      `\x:A. sum (IMAGE (\i. (act2:B->C->C) ((rp:num->B) i) r) u)
                 (\c. norm((fx:C->A->real^N) c x))`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "bd" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATES for the fundamental domain dr of *)
  (* the stabilizer. *)
  MP_TAC(ISPECL [`grp:B group`; `act:B->A->A`; `m:A measure_space`;
                 `gam:B->bool`; `{z | z IN gam /\ (act2:B->C->C) z r = r}`;
                 `fd:A->bool`; `dr:A->bool`; `k:num->bool`; `rp:num->B`;
                 `(fx:C->A->real^N) r`]
    FUNDAMENTAL_DOMAIN_INTEGRAL_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  (* The sum over the orbit under the integral over fd. *)
  MP_TAC(ISPECL [`restrict_measure m (fd:A->bool)`;
                 `IMAGE (\i. (act2:B->C->C) ((rp:num->B) i) r) k`;
                 `fx:C->A->real^N`] MEASURE_INTEGRAL_USUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC[COUNTABLE_SUBSET_NUM];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[MEASURE_MEASURABLE_RESTRICT_IMP];
      EXISTS_TAC `b:real` THEN X_GEN_TAC `t:C->bool` THEN STRIP_TAC THEN
      USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `IMAGE (\i. (act2:B->C->C) ((rp:num->B) i) r) k` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "oae")
   (CONJUNCTS_THEN2 (LABEL_TAC "oin")
    (CONJUNCTS_THEN2 (K ALL_TAC) (SUBST1_TAC o SYM))))) THEN
  (* The two integrands on fd agree almost everywhere. *)
  MP_TAC(ISPECL
   [`restrict_measure m (fd:A->bool)`;
    `\x:A. family_sum (IMAGE (\i. (act2:B->C->C) ((rp:num->B) i) r) k)
                (\c. (fx:C->A->real^N) c x)`;
    `\x:A. infsum k (\i. (fx:C->A->real^N) r
                    ((act:B->A->A) (group_inv grp ((rp:num->B) i)) x))`]
   MEASURE_INTEGRAL_AE_EQ) THEN
  ASM_SMT_TAC[MEASURE_AE_MONO; INFSUM_REINDEX_USUM]);;

(* ------------------------------------------------------------------------- *)
(* The unfolding theorem, for functions with values in real^N, and the form  *)
(* of the interface (complex functions).                                     *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_GEN = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool) (fd:A->bool)
    (xs:C->bool) (act2:B->C->C) (rs:C->bool) (ds:C->A->bool)
    (fx:C->A->real^N).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     COUNTABLE xs /\ group_action (subgroup_generated grp gam) xs act2 /\
     (!z c x. z IN gam /\ c IN xs /\ x IN measure_carrier m
              ==> fx (act2 z c) (act z x) = fx c x) /\
     (!c. c IN xs ==> measure_measurable m (fx c)) /\
     (?b. !t. FINITE t /\ t SUBSET xs
              ==> measure_real_integrable (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) /\
                  measure_real_integral (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) <= b) /\
     rs SUBSET xs /\
     (!c. c IN xs ==> ?!r. r IN rs /\ ?z. z IN gam /\ c = act2 z r) /\
     (!r. r IN rs
          ==> fundamental_domain {z | z IN gam /\ act2 z r = r} act m (ds r))
     ==> (!r. r IN rs
              ==> measure_integrable (restrict_measure m (ds r)) (fx r)) /\
         family_summable rs
           (\r. measure_integral (restrict_measure m (ds r)) (fx r)) /\
         measure_integrable (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) /\
         measure_integral (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) =
         family_sum rs
             (\r. measure_integral (restrict_measure m (ds r)) (fx r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2 (LABEL_TAC "mp")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ga2") (CONJUNCTS_THEN2 (LABEL_TAC "eqv")
      (CONJUNCTS_THEN2 (LABEL_TAC "mea") (CONJUNCTS_THEN2 (LABEL_TAC "bd")
       (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "uniq") (LABEL_TAC "fds"))))))))))))) THEN
  SUBGOAL_THEN `(fd:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [USE_THEN "fd" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated grp gam) = (gam:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Sum and integral over the fundamental domain of gam. *)
  MP_TAC(ISPECL [`restrict_measure m (fd:A->bool)`; `xs:C->bool`;
                 `fx:C->A->real^N`] MEASURE_INTEGRAL_USUM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_MEASURABLE_RESTRICT_IMP];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sa") (LABEL_TAC "ea"))))) THEN
  (* Each orbit. *)
  SUBGOAL_THEN
   `!r. r IN rs
        ==> measure_integrable (restrict_measure m ((ds:C->A->bool) r))
                               ((fx:C->A->real^N) r) /\
            measure_integral (restrict_measure m (ds r)) (fx r) =
            family_sum {(act2:B->C->C) z r | z IN gam}
                 (\c. measure_integral (restrict_measure m (fd:A->bool))
                                       (fx c))`
  (LABEL_TAC "orbs") THENL
   [X_GEN_TAC `r:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC FUNDAMENTAL_DOMAIN_UNFOLD_ORBIT THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The representative of each element of xs; its fibres are the orbits. *)
  MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_UNFOLD_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[group_action];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:C->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "pin") (LABEL_TAC "pfib"))) THEN
  SUBGOAL_THEN
   `!r. r IN rs
        ==> family_sum {c | c IN xs /\ (p:C->C) c = r}
                 (\c. measure_integral (restrict_measure m (fd:A->bool))
                                       ((fx:C->A->real^N) c)) =
            measure_integral (restrict_measure m ((ds:C->A->bool) r)) (fx r)`
  (LABEL_TAC "fib") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* Regrouping the sum of the integrals by the orbits. *)
  SUBGOAL_THEN
   `((\r. measure_integral (restrict_measure m ((ds:C->A->bool) r))
                           ((fx:C->A->real^N) r))
     family_sums
         (family_sum xs (\c. measure_integral (restrict_measure m (fd:A->bool))
                                                (fx c)))) rs`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    ASM_SMT_TAC[FAMILY_SUMS_PARTITION];
    ALL_TAC] THEN
  (* The conclusions: the third is an assumption by now, and the left side
     of the fourth is rewritten by the exchange of sum and integral. *)
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[FAMILY_SUMMABLE_EQ; USUMMABLE_FIBRES];
    ASM_SMT_TAC[FAMILY_SUM_UNIQUE]]);;

let FUNDAMENTAL_DOMAIN_UNFOLD = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool) (fd:A->bool)
    (xs:C->bool) (act2:B->C->C) (rs:C->bool) (ds:C->A->bool)
    (fx:C->A->complex).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     COUNTABLE xs /\ group_action (subgroup_generated grp gam) xs act2 /\
     (!z c x. z IN gam /\ c IN xs /\ x IN measure_carrier m
              ==> fx (act2 z c) (act z x) = fx c x) /\
     (!c. c IN xs ==> measure_measurable m (fx c)) /\
     (?b. !t. FINITE t /\ t SUBSET xs
              ==> measure_real_integrable (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) /\
                  measure_real_integral (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) <= b) /\
     rs SUBSET xs /\
     (!c. c IN xs ==> ?!r. r IN rs /\ ?z. z IN gam /\ c = act2 z r) /\
     (!r. r IN rs
          ==> fundamental_domain {z | z IN gam /\ act2 z r = r} act m (ds r))
     ==> (!r. r IN rs
              ==> measure_integrable (restrict_measure m (ds r)) (fx r)) /\
         family_summable rs
           (\r. measure_integral (restrict_measure m (ds r)) (fx r)) /\
         measure_integrable (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) /\
         measure_integral (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) =
         family_sum rs
             (\r. measure_integral (restrict_measure m (ds r)) (fx r))`,
  MATCH_ACCEPT_TAC FUNDAMENTAL_DOMAIN_UNFOLD_GEN);;

the_interface := fundomain_unfold_saved_interface;;
type_invention_error := fundomain_unfold_saved_tie;;
