(* ========================================================================= *)
(* Fundamental domains of subgroup actions and integrals over them.          *)
(*                                                                           *)
(* FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL (the union of the translates of a      *)
(* fundamental domain of H1 by coset representatives of a subgroup H2 is a   *)
(* fundamental domain of H2),                                                *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ     *)
(* (integrals over a union of translates of a fundamental domain),           *)
(* FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ (two fundamental domains of a countable *)
(* subgroup cut parts of the same measure out of an invariant measurable     *)
(* set) and HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE    *)
(* (the image measure of a Haar measure restricted to a fundamental domain   *)
(* is a scalar multiple of a Haar measure). No new constants; the helpers of *)
(* each theorem are local (let ... in).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 137 theorems of this file are kept. *)

needs "FLT/measureintegral.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/haarquotient.ml";;
needs "Library/ringtheory.ml";;

(* Under a group action preserving m, translates of measurable sets are      *)
(* measurable (used by FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL and                *)
(* FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ).   *)
let MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (s:A->bool) (g:B).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     s IN measure_sets m /\ g IN group_carrier G
     ==> IMAGE (act (group_inv G g)) s IN measure_sets m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga")
   (CONJUNCTS_THEN2 (LABEL_TAC "pf") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> act (g:B) x IN
    measure_carrier m`
  ASSUME_TAC THENL
   [USE_THEN "ga" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_action]) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((act:B->A->A) (group_inv G g)) s =
                {x | x IN measure_carrier m /\ act g x IN s}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[group_action;
      GROUP_INV; GROUP_ACTION_LINV; MEASURE_SETS_SUBSET_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) IN
     measure_sets(pushforward_measure ((act:B->A->A) g) (measure_carrier m)
       m)`
  MP_TAC THENL
   [USE_THEN "pf" (fun th -> ASM_SIMP_TAC[]);
      ALL_TAC] THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; IN_ELIM_THM]);;

let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_PAIR_NULL = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B) (z:B) (w:B) (i:num) (j:num).
     H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\
     fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
     (!z. z IN H1
          ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2) /\
     z IN H2 /\ w IN H2 /\ ~(z = w) /\ i IN k /\ j IN k
     ==> measure_null m
           (IMAGE (act (group_mul G z (group_inv G (R i)))) D INTER
            IMAGE (act (group_mul G w (group_inv G (R j)))) D)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2
   (LABEL_TAC "s2") (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "r") (CONJUNCTS_THEN2
   (LABEL_TAC "u") STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `(R:num->B) i IN H1 /\ (R:num->B) j IN H1 /\ (z:B) IN H1 /\
                (w:B) IN H1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "fd" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[fundamental_domain]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "e") THEN
  SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
   [USE_THEN "s2" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
    SUBGOAL_THEN `group_mul G (group_inv G ((R:num->B) j)) (R i) IN H2`
    ASSUME_TAC THENL
     [REMOVE_THEN "e" MP_TAC THEN
      ASM_SIMP_TAC[GROUP_RULE
       `group_mul (G:B group) z (group_inv G a) =
        group_mul G w (group_inv G b) <=>
        group_mul G (group_inv G b) a = group_mul G (group_inv G w) z`];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_MUL_LINV];
    ALL_TAC] THEN
  REMOVE_THEN "e" MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RCANCEL]);;

let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_MEASURABLE = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     H1 subgroup_of G /\ fundamental_domain H1 act m D /\
     (!i. i IN k ==> R i IN H1)
     ==> UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k} IN
           measure_sets m`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
    MESON_TAC[NUM_COUNTABLE; COUNTABLE_SUBSET; SUBSET_UNIV];
    ASM_SMT_TAC[MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE; subgroup_of;
      fundamental_domain]]);;

let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_AE = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B).
     group_action G (measure_carrier m) act /\ H1 subgroup_of G /\
     fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
     (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
     ==> measure_ae m
           (\x. ?z. z IN H2 /\
                    act z x IN
                    UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (CONJUNCTS_THEN2
   (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "r") (LABEL_TAC "u"))))) THEN
  USE_THEN "fd" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MEASURE_AE_MONO) th)) THEN
  REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
  USE_THEN "u" (MP_TAC o SPEC `g:B`) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `group_mul G (group_inv G ((R:num->B) i)) g` THEN
  ASM_REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_IMAGE; group_action; subgroup_of]);;

let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_NULL_INTER = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B) (z:B) (w:B).
     group_action G (measure_carrier m) act /\
     H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\
     fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
     (!z. z IN H1
          ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2) /\
     z IN H2 /\ w IN H2 /\ ~(z = w)
     ==> measure_null m
           (IMAGE (act z)
              (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k}) INTER
            IMAGE (act w)
              (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ga s1 s2 sub fd r u zh wh ne" THEN
  USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  USE_THEN "ga" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `UNIONS {UNIONS {if i IN k /\ j IN k
                    then IMAGE ((act:B->A->A)
                           (group_mul G z (group_inv G ((R:num->B) i)))) D
                         INTER
                         IMAGE (act (group_mul G w (group_inv G (R j)))) D
                    else {} | j IN (:num)} | i IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
    ASM_SMT_TAC[MEASURE_NULL_EMPTY; FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_PAIR_NULL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; UNIONS_GSPEC; IN_ELIM_THM;
              IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y1:A` (CONJUNCTS_THEN2 (LABEL_TAC "x1")
     (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `d1:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))))
   (X_CHOOSE_THEN `y2:A` (CONJUNCTS_THEN2 (LABEL_TAC "x2")
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `d2:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))))))
  THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
  ASM_SMT_TAC[IN_IMAGE; fundamental_domain;
    MEASURE_SETS_SUBSET_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The translates of a fundamental domain by coset representatives.          *)
(* ------------------------------------------------------------------------- *)

(* For a group action preserving m, countable subgroups H2 <= H1, a          *)
(* fundamental domain D of H1 and representatives R i (i in k) of the left   *)
(* cosets of H2 in H1: the union of the translates (R i)^-1 D is a           *)
(* fundamental domain of H2.                                                 *)
let FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL =
  prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
   (D:A->bool) (k:num->bool) (R:num->B).
        group_action G (measure_carrier m) act /\
        (!z. z IN group_carrier G
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\ COUNTABLE H1 /\
        fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
        (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
        ==> fundamental_domain H2 act m
             (UNIONS {IMAGE (act (group_inv G (R i))) D | i IN k})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_MEASURABLE];
      MATCH_MP_TAC FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_AE THEN
        EXISTS_TAC `H1:B->bool` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC
        FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL_FD3_UNION_NULL_INTER THEN
      MAP_EVERY EXISTS_TAC [`H1:B->bool`; `H2:B->bool`] THEN
      ASM_REWRITE_TAC[]]);;


let
  FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE
  = prove
 (`!(m:A measure_space) (g:num->A->real).
     (!n. measure_real_integrable m (g n)) /\
     (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
     real_summable (from 0) (\n. measure_real_integral m (g n))
     ==> measure_ae m (\x. real_summable (from 0) (\n. g n x)) /\
         measure_real_integrable m (\x. real_infsum (from 0) (\n. g n x)) /\
         measure_real_integral m (\x. real_infsum (from 0) (\n. g n x)) =
         real_infsum (from 0) (\n. measure_real_integral m (g n))`,
  MATCH_ACCEPT_TAC PROD_FUBINI_SERIES_MP_L69_SPOS);;

let
  FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE_CONV
  = prove
 (`!(m:A measure_space) (g:num->A->real).
     (!n. measure_measurable m (lift o g n)) /\
     (!n x. x IN measure_carrier m ==> &0 <= g n x) /\
     measure_ae m (\x. real_summable (from 0) (\n. g n x)) /\
     measure_real_integrable m (\x. real_infsum (from 0) (\n. g n x))
     ==> (!n. measure_real_integrable m (g n)) /\
         real_summable (from 0) (\n. measure_real_integral m (g n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[measure_ae] THEN DISCH_THEN(X_CHOOSE_THEN `z:A->bool`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = measure_carrier m DIFF (z:A->bool)` THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_SETS_COMPL; MEASURE_NULL_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN `!k x. x IN e ==> sum(0..k) (\i. (g:num->A->real) i x) <=
                                 real_infsum (from 0) (\n. g n x)` (LABEL_TAC
                                   "le") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\n. (g:num->A->real) n x`; `from 0`; `k:num`]
      REAL_PARTIAL_SUMS_LE_INFSUM) THEN
    SUBGOAL_THEN `from 0 INTER (0..k) = 0..k` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_FROM; LE_0]; ALL_TAC]
       THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m
     (\x:A. if x IN e then real_infsum (from 0) (\n. (g:num->A->real) n x)
       else &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_AE_EQ; measure_ae];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. measure_real_integrable m ((g:num->A->real) n)` (LABEL_TAC
    "gi") THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. if x IN e then (g:num->A->real)
      n x else &0`;
                   `(g:num->A->real) n`] MEASURE_REAL_INTEGRAL_AE_EQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`;
                       `\x:A. if x IN e then (g:num->A->real) n x else &0`;
                       `\x:A. if x IN e then real_infsum (from 0) (\n.
                         (g:num->A->real) n x)
                              else &0`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
        MATCH_MP_TAC(TAUT `a ==> (a ==> x /\ y) ==> x`) THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO; ETA_AX];
          FIRST_ASSUM ACCEPT_TAC;
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          TRANS_TAC REAL_LE_TRANS `sum(0..n) (\i. (g:num->A->real) i x)` THEN CONJ_TAC
            THENL
           [STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
            ASM_SMT_TAC[SUM_CLAUSES_NUMSEG; SUM_POS_LE_NUMSEG];
            USE_THEN "le" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
        ASM_SMT_TAC[measure_ae]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\n. measure_real_integral m ((g:num->A->real) n)`; `0`;
                 `measure_real_integral m (\x:A. real_infsum (from 0) (\n.
                   (g:num->A->real) n x))`]
    REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
      X_GEN_TAC `k:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `g:num->A->real`; `0..k`]
        MEASURE_REAL_INTEGRAL_SUM) THEN
      ASM_SMT_TAC[FINITE_NUMSEG; MEASURE_REAL_INTEGRAL_LE_AE; measure_ae]];
    SIMP_TAC[]]);;

(* Monotone convergence for a series over a set k of indices of functions    *)
(* that are not negative: if the integrals are summable, the series          *)
(* converges almost everywhere and its sum is integrable, with the sum of    *)
(* the integrals as its integral.                                            *)
let MEASURE_REAL_INTEGRAL_SERIES_POS_AE_IDX = prove
 (`!(m:A measure_space) (g:num->A->real) (k:num->bool).
     (!n. n IN k ==> measure_real_integrable m (g n)) /\
     (!n x. n IN k /\ x IN measure_carrier m ==> &0 <= g n x) /\
     real_summable k (\n. measure_real_integral m (g n))
     ==> measure_ae m (\x. real_summable k (\n. g n x)) /\
         measure_real_integrable m (\x. real_infsum k (\n. g n x)) /\
         measure_real_integral m (\x. real_infsum k (\n. g n x)) =
         real_infsum k (\n. measure_real_integral m (g n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\n. if n IN k then (g:num->A->real) n else (\x:A. &0)`]
         FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE)
           THEN
  REWRITE_TAC[FROM_0; COND_RATOR; COND_RAND; MEASURE_REAL_INTEGRAL_ZERO;
              REAL_SUMMABLE_RESTRICT; REAL_INFSUM_RESTRICT] THEN
  ASM_SMT_TAC[]);;

let
  FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE_CONV_IDX
  = prove
 (`!(m:A measure_space) (g:num->A->real) (k:num->bool).
     (!n. n IN k ==> measure_measurable m (lift o g n)) /\
     (!n x. n IN k /\ x IN measure_carrier m ==> &0 <= g n x) /\
     measure_ae m (\x. real_summable k (\n. g n x)) /\
     measure_real_integrable m (\x. real_infsum k (\n. g n x))
     ==> (!n. n IN k ==> measure_real_integrable m (g n)) /\
         real_summable k (\n. measure_real_integral m (g n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x:A. &0))` ASSUME_TAC THENL
   [REWRITE_TAC[o_DEF; MEASURE_MEASURABLE_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\n. if n IN k then (g:num->A->real) n else (\x:A. &0)`]
         FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE_CONV)
           THEN
  REWRITE_TAC[FROM_0; COND_RATOR; COND_RAND; MEASURE_REAL_INTEGRAL_ZERO;
              REAL_SUMMABLE_RESTRICT; REAL_INFSUM_RESTRICT] THEN
  ASM_SMT_TAC[]);;

(* The translates (R i)^-1 D are measurable, so is their union, and outside  *)
(* a null set every point lies in at most one of them: the cut- offs of f to *)
(* the translates sum to the cut-off of f to the union.                      *)
let FUNDAMENTAL_DOMAIN_TRANSLATES_UNION_AE = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     H1 subgroup_of G /\ H2 subgroup_of G /\
     fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
     (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
     ==> (!i. i IN k ==> IMAGE (act (group_inv G (R i))) D IN measure_sets m)
       /\
         UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R i))) D) k) IN
           measure_sets m /\
         ?N. measure_null m N /\
             !x (f:A->real). x IN measure_carrier m /\ ~(x IN N)
                 ==> ((\i. if x IN IMAGE (act (group_inv G (R i))) D then f x
                   else &0)
                      real_sums
                      (if x IN UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
                        i))) D) k)
                       then f x else &0)) k`,
  REPEAT GEN_TAC THEN INTRO_TAC "ga pf s1 s2 fd r u" THEN
  USE_THEN "s1" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  USE_THEN "fd" (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nul" o CONJUNCT2) o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  SUBGOAL_THEN `!i j. i IN k /\ j IN k /\ (R:num->B) i = R j ==> i = j`
  (LABEL_TAC "inj") THENL
   [ASM_SMT_TAC[GROUP_MUL_LINV; subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D IN
            measure_sets m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_UNIONS; COUNTABLE_IMAGE; COUNTABLE_SUBSET_NUM;
      SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS {UNIONS {if i IN k /\ j IN k /\ ~(i = j)
                    then IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D
                         INTER IMAGE (act (group_inv G (R j))) D
                    else {} | j IN (:num)} | i IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
    ASM_SMT_TAC[MEASURE_NULL_EMPTY; GROUP_INV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN X_GEN_TAC `f:A->real` THEN
  REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xn")) THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!i j. i IN k /\ j IN k /\
          (x:A) IN IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D /\
          x IN IMAGE (act (group_inv G (R j))) D
          ==> i = j`
  (LABEL_TAC "one") THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?i. i IN k /\
        (x:A) IN IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SUMS_EQ THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. if i = i0 then (f:A->real) x else &0` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MP_TAC(ISPECL
       [`\i:num. if i = i0 then (f:A->real) x else &0`; `{i0:num}`;
        `k:num->bool`] REAL_SERIES_FINITE_SUPPORT) THEN
      SUBGOAL_THEN `{i0:num} INTER k = {i0}` SUBST1_TAC THENL
       [UNDISCH_TAC `(i0:num) IN k` THEN SET_TAC[]; ALL_TAC] THEN
      SIMP_TAC[FINITE_SING; SUM_SING; IN_SING]];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    EXISTS_TAC `\i:num. &0` THEN ASM_SIMP_TAC[REAL_SERIES_0]]);;

let
  FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_TRANSLATE_PIECE
  = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (D:A->bool) (g:B)
   (f:A->real).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     D IN measure_sets m /\ g IN group_carrier G /\
     measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m ==> &0 <=
       f x)
     ==> measure_measurable m
           (lift o (\x. if x IN IMAGE (act (group_inv G g)) D then f x else
             &0)) /\
         measure_measurable (restrict_measure m D) (lift o (\x. f (act
           (group_inv G g) x))) /\
         (!x. x IN measure_carrier (restrict_measure m D) ==> &0 <= f (act
           (group_inv G g) x)) /\
         (measure_real_integrable m
            (\x. if x IN IMAGE (act (group_inv G g)) D then f x else &0) <=>
          measure_real_integrable (restrict_measure m D) (\x. f (act
            (group_inv G g) x))) /\
         measure_real_integral m (\x. if x IN IMAGE (act (group_inv G g)) D
           then f x else &0) =
         measure_real_integral (restrict_measure m D) (\x. f (act (group_inv G
           g) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_inv G (g:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN D ==> x IN measure_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((act:B->A->A) (group_inv G g)) D IN measure_sets m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_PRESERVING_GROUP_ACTION_IMAGE_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> (act:B->A->A) (group_inv G g) x IN measure_carrier m`
  ASSUME_TAC THENL [ASM_MESON_TAC[group_action]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable m
     (lift o (\x. (f:A->real) ((act:B->A->A) (group_inv G g) x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(act:B->A->A) (group_inv G g)`; `measure_carrier (m:A measure_space)`;
      `m:A measure_space`; `lift o (f:A->real)`]
      MEASURE_MEASURABLE_PUSHFORWARD) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT; MEASURE_MEASURABLE_REAL_CASES_ZERO;
               RESTRICT_MEASURE; MEASURE_REAL_INTEGRAL_RESTRICT] THEN
  MP_TAC(ISPECL
   [`(act:B->A->A) (group_inv G g)`; `measure_carrier(m:A measure_space)`;
    `m:A measure_space`;
    `\x:A. if x IN IMAGE ((act:B->A->A) (group_inv G g)) D
           then (f:A->real) x else &0`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON; o_THM; IN_IMAGE;
    GROUP_ACTION_RINV]);;

let
  FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_TRANSFER
  = prove
 (`!(m:A measure_space) (m':A measure_space) (kk:num->A->real)
   (hh:num->A->real)
    (k:num->bool).
     (!i. i IN k
          ==> measure_measurable m (lift o kk i) /\
              measure_measurable m' (lift o hh i) /\
              (!x. x IN measure_carrier m' ==> &0 <= hh i x) /\
              (measure_real_integrable m (kk i) <=> measure_real_integrable m'
                (hh i)) /\
              measure_real_integral m (kk i) = measure_real_integral m' (hh
                i)) /\
     (!i x. i IN k /\ x IN measure_carrier m ==> &0 <= kk i x) /\
     measure_ae m (\x. real_summable k (\i. kk i x))
     ==> (measure_real_integrable m (\x. real_infsum k (\i. kk i x)) <=>
          measure_ae m' (\x. real_summable k (\i. hh i x)) /\
          measure_real_integrable m' (\x. real_infsum k (\i. hh i x))) /\
         (measure_real_integrable m (\x. real_infsum k (\i. kk i x))
          ==> measure_real_integral m (\x. real_infsum k (\i. kk i x)) =
              measure_real_integral m' (\x. real_infsum k (\i. hh i x)))`,
  ASM_SMT_TAC[REAL_SUMMABLE_EQ;
    FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_POS_AE_CONV_IDX;
    MEASURE_REAL_INTEGRAL_SERIES_POS_AE_IDX; REAL_INFSUM_EQ]);;

(* The theorem on the union of the translates for functions that are not     *)
(* negative.                                                                 *)
let FUNDAMENTAL_DOMAIN_TRANSLATES_REAL_INTEGRAL_POS = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
    (D:A->bool) (k:num->bool) (R:num->B).
     group_action G (measure_carrier m) act /\
     (!z. z IN group_carrier G
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     H1 subgroup_of G /\ H2 subgroup_of G /\
     fundamental_domain H1 act m D /\ (!i. i IN k ==> R i IN H1) /\
     (!z. z IN H1 ==> ?!i. i IN k /\ group_mul G (group_inv G (R i)) z IN H2)
     ==> !f:A->real.
           measure_measurable m (lift o f) /\
           (!x. x IN measure_carrier m ==> &0 <= f x)
           ==> (measure_real_integrable
            (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
              i))) D) k))) f <=>
          measure_ae (restrict_measure m D)
            (\x. real_summable k (\i. f (act (group_inv G (R i)) x))) /\
          measure_real_integrable (restrict_measure m D)
            (\x. real_infsum k (\i. f (act (group_inv G (R i)) x)))) /\
         (measure_real_integrable
            (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv G (R
              i))) D) k))) f
          ==> measure_real_integral
                (restrict_measure m (UNIONS (IMAGE (\i. IMAGE (act (group_inv
                  G (R i))) D) k))) f =
              measure_real_integral (restrict_measure m D)
                (\x. real_infsum k (\i. f (act (group_inv G (R i)) x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:A->real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_TRANSLATES_UNION_AE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `N:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sums"))))) THEN
  SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN k ==> (R:num->B) i IN group_carrier G` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`G:B group`; `H1:B->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `UNIONS (IMAGE (\i. IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D)
                   k)`;
    `f:A->real`] MEASURE_REAL_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`m:A measure_space`;
     `\x. if x IN UNIONS (IMAGE (\i. IMAGE ((act:B->A->A) (group_inv G
       ((R:num->B) i))) D) k)
          then (f:A->real) x else &0`;
     `\x. real_infsum k (\i. if x IN IMAGE ((act:B->A->A) (group_inv G
       ((R:num->B) i))) D
                             then (f:A->real) x else &0)`]
     MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[measure_ae; REAL_INFSUM_UNIQUE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `restrict_measure m (D:A->bool)`;
     `\i x. if x IN IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D
            then (f:A->real) x else &0`;
     `\i x. (f:A->real) ((act:B->A->A) (group_inv G ((R:num->B) i)) x)`;
     `k:num->bool`]
       FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_SERIES_TRANSFER)
       THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC
        FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ_FD6_TRANSLATE_PIECE
        THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[measure_ae; real_summable]];
    SIMP_TAC[]]);;

(* Functions that are not negative whose finite partial sums have bounded    *)
(* integrals are integrable, and their integrals are summable.               *)
let MEASURE_REAL_INTEGRAL_BOUNDED_PARTIAL_SUMS = prove
 (`!(m:A measure_space) (g:num->A->real) (k:num->bool) (c:real).
     (!i x. i IN k /\ x IN measure_carrier m ==> &0 <= g i x) /\
     (!J. FINITE J /\ J SUBSET k
          ==> measure_real_integrable m (\x. sum J (\i. g i x)) /\
              measure_real_integral m (\x. sum J (\i. g i x)) <= c)
     ==> (!i. i IN k ==> measure_real_integrable m (g i)) /\
         real_summable k (\i. measure_real_integral m (g i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))
    THEN
  SUBGOAL_THEN `!i. i IN k ==> measure_real_integrable m ((g:num->A->real) i)`
    ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "bd" (MP_TAC o SPEC `{i:num}`) THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING; ETA_AX] THEN
      ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUMMABLE_RESTRICT] THEN REWRITE_TAC[GSYM FROM_0]
    THEN
  MP_TAC(ISPECL [`\i. if i IN k then measure_real_integral m ((g:num->A->real)
    i) else &0`;
                 `0`; `c:real`] REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET; GSYM INTER] THEN
  SUBGOAL_THEN `FINITE((0..n) INTER k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG; INTER_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_SUM]);;

(* A component of the sum of a series with summable norms, by the positive   *)
(* and the negative parts of the components of its terms.                    *)
let INFSUM_COMPONENT_POSNEG = prove
 (`!(a:num->real^N) (k:num->bool) j.
     real_summable k (\i. norm (a i)) /\ 1 <= j /\ j <= dimindex(:N)
     ==> real_summable k (\i. max (a i$j) (&0)) /\
         real_summable k (\i. max (--(a i$j)) (&0)) /\
         infsum k a$j =
         real_infsum k (\i. max (a i$j) (&0)) - real_infsum k (\i. max (--(a
           i$j)) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_summable k (\i. max ((a:num->real^N) i$j) (&0)) /\
                real_summable k (\i. max (--((a:num->real^N) i$j)) (&0))`
                  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[REAL_SUMMABLE_COMPARISON; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `real_infsum k (\i. (a:num->real^N) i$j)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    REWRITE_TAC[REAL_SUMS; o_DEF] THEN
    MATCH_MP_TAC SERIES_COMPONENT THEN ASM_REWRITE_TAC[SUMS_INFSUM] THEN
    MATCH_MP_TAC SERIES_NORMCONV_IMP_CONV THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM REAL_INFSUM_SUB] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over a union of translates of a fundamental domain.             *)
(* ------------------------------------------------------------------------- *)

(* For a group action preserving m, countable subgroups H2 <= H1, a          *)
(* fundamental domain F of H1 and representatives R i (i in I) of the cosets *)
(* of H2 in H1: integrability on the union of the translates (R i)^-1 F is   *)
(* equivalent to integrability on F of the sum over I of the translates of   *)
(* the integrand, and the two integrals are equal.                           *)
let FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ =
  prove
   (`!(G:B group) (act:B->A->A) (m:A measure_space) (H1:B->bool) (H2:B->bool)
     (F:A->bool)
     (I:num->bool) (R:num->B).
        group_action G (measure_carrier m) act /\
        (!z. z IN group_carrier G
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        H1 subgroup_of G /\ H2 subgroup_of G /\ H2 SUBSET H1 /\ COUNTABLE H1 /\
        fundamental_domain H1 act m F /\ (!i. i IN I ==> R i IN H1) /\
        (!z. z IN H1 ==> ?!i. i IN I /\ group_mul G (group_inv G (R i)) z IN H2)
        ==> (!f:A->real.
               measure_measurable m (lift o f) /\ (!x. x IN measure_carrier m
                 ==> &0 <= f x)
               ==> (measure_real_integrable
                      (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                        i))) F | i IN I})) f <=>
                    measure_ae (restrict_measure m F)
                      (\x. real_summable I (\i. f (act (group_inv G (R i)) x)))
                        /\
                    measure_real_integrable (restrict_measure m F)
                      (\x. real_infsum I (\i. f (act (group_inv G (R i)) x))))
                        /\
                   (measure_real_integrable
                      (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                        i))) F | i IN I})) f
                    ==> measure_real_integral
                          (restrict_measure m (UNIONS {IMAGE (act (group_inv G
                            (R i))) F | i IN I})) f =
                        measure_real_integral (restrict_measure m F)
                          (\x. real_infsum I (\i. f (act (group_inv G (R i))
                            x))))) /\
            (!h:A->real^N.
               measure_measurable m h /\
               (?c:real. !J. FINITE J /\ J SUBSET I
                    ==> measure_real_integrable (restrict_measure m F)
                          (\x. sum J (\i. norm (h (act (group_inv G (R i)) x))))
                            /\
                        measure_real_integral (restrict_measure m F)
                          (\x. sum J (\i. norm (h (act (group_inv G (R i)) x))))
                            <= c)
               ==> measure_integrable
                     (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                       i))) F | i IN I})) h /\
                   measure_ae (restrict_measure m F)
                     (\x. real_summable I (\i. norm (h (act (group_inv G (R i))
                       x)))) /\
                   measure_integral
                     (restrict_measure m (UNIONS {IMAGE (act (group_inv G (R
                       i))) F | i IN I})) h =
                   measure_integral (restrict_measure m F)
                     (\x. infsum I (\i. h (act (group_inv G (R i)) x))))`,
    REWRITE_TAC[SIMPLE_IMAGE] THEN
    MAP_EVERY X_GEN_TAC
     [`G:B group`; `act:B->A->A`; `m:A measure_space`; `H1:B->bool`;
      `H2:B->bool`; `D:A->bool`; `k:num->bool`; `R:num->B`] THEN
    STRIP_TAC THEN
    (* Functions that are not negative: the lemma. It serves the second part. *)
    MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_TRANSLATES_REAL_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(a ==> b) ==> a ==> a /\ b`) THEN
    DISCH_THEN(LABEL_TAC "pos") THEN X_GEN_TAC `h:A->real^N` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:real`)) THEN
    SUBGOAL_THEN `(D:A->bool) IN measure_sets m` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_TRANSLATES_UNION_AE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= dimindex(:N)
          ==> measure_measurable m (lift o (\x:A. (h:A->real^N) x$j))`
    (LABEL_TAC "hj") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      ASM_SMT_TAC[MEASURE_MEASURABLE_COMPONENTWISE];
      ALL_TAC] THEN
    (* The norms: the sum of the translates is integrable over D, so the    *)
    (* norm of h is integrable over the union, and with it h.               *)
    MP_TAC(ISPECL
     [`restrict_measure m (D:A->bool)`;
      `\i x. norm((h:A->real^N) (act (group_inv G ((R:num->B) i)) (x:A)))`;
      `k:num->bool`; `c:real`] MEASURE_REAL_INTEGRAL_BOUNDED_PARTIAL_SUMS) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`restrict_measure m (D:A->bool)`;
      `\i x. norm((h:A->real^N) (act (group_inv G ((R:num->B) i)) (x:A)))`;
      `k:num->bool`] MEASURE_REAL_INTEGRAL_SERIES_POS_AE_IDX) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN STRIP_TAC THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x:A. norm((h:A->real^N) x)`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[NORM_POS_LE] THEN
      SUBGOAL_THEN
       `lift o (\x:A. norm((h:A->real^N) x)) = (\y. lift(norm y)) o h`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[MEASURE_MEASURABLE_COMPOSE_CONTINUOUS;
        CONTINUOUS_LIFT_NORM_COMPOSE; CONTINUOUS_AT_ID];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `measure_integrable
       (restrict_measure m (UNIONS (IMAGE
          (\i. IMAGE ((act:B->A->A) (group_inv G ((R:num->B) i))) D) k)))
       (h:A->real^N)`
    (LABEL_TAC "hU") THENL
     [ASM_SIMP_TAC[measure_integrable; MEASURE_REAL_INTEGRABLE_COMPONENT_NORM;
        MEASURE_MEASURABLE_RESTRICT; MEASURE_MEASURABLE_REAL_CASES_ZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    (* Each component, by its positive and negative part. *)
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= dimindex(:N)
          ==> measure_real_integrable (restrict_measure m D)
                (\x:A. infsum k (\i. (h:A->real^N)
                   (act (group_inv G ((R:num->B) i)) x))$j) /\
              measure_real_integral
                (restrict_measure m (UNIONS (IMAGE
                   (\i. IMAGE (act (group_inv G (R i))) D) k)))
                (\x. h x$j) =
              measure_real_integral (restrict_measure m D)
                (\x. infsum k (\i. h (act (group_inv G (R i)) x))$j)`
    (LABEL_TAC "cmp") THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      USE_THEN "hU" (MP_TAC o SPEC `j:num` o
        GEN_REWRITE_RULE I [measure_integrable]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o MATCH_MP
        MEASURE_REAL_INTEGRAL_POSNEG) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "pos" (MP_TAC o SPEC `\x:A. max ((h:A->real^N) x$j) (&0)`) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`; MEASURE_MEASURABLE_REAL_MAX;
          MEASURE_MEASURABLE_REAL_CONST];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "pos" (MP_TAC o SPEC
       `\x:A. max (--((h:A->real^N) x$j)) (&0)`) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`;
          MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_CONST;
          MEASURE_MEASURABLE_REAL_NEG];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`restrict_measure m (D:A->bool)`;
        `\x:A. real_infsum k (\i. max ((h:A->real^N)
           (act (group_inv G ((R:num->B) i)) x)$j) (&0)) -
               real_infsum k (\i. max (--((h:A->real^N)
           (act (group_inv G ((R:num->B) i)) x)$j)) (&0))`;
        `\x:A. infsum k (\i. (h:A->real^N)
           (act (group_inv G ((R:num->B) i)) x))$j`]
        MEASURE_REAL_INTEGRABLE_INTEGRAL_AE_EQ) THEN
      ASM_SMT_TAC[MEASURE_AE_MONO; INFSUM_COMPONENT_POSNEG; MEASURE_REAL_INTEGRAL_SUB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[measure_integrable; MEASURE_INTEGRAL_EQ_COMPONENTS;
      MEASURE_INTEGRAL_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Preliminaries for pushing a restricted Haar measure forward along a     *)
(* fundamental domain: disjoint unions, the pushforward of a               *)
(* restriction, compact products and lifts, Borel preimages.               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_DISJOINT_UNIONS_SEQ_EQ = prove
 (`!(m:A measure_space) a b.
        (!n. a n IN measure_sets m) /\ (!n. b n IN measure_sets m) /\
        (!i j. ~(i = j) ==> DISJOINT (a i) (a j)) /\
        (!i j. ~(i = j) ==> DISJOINT (b i) (b j)) /\
        (!n. (a n IN measure_finite m <=> b n IN measure_finite m) /\
             measure_value m (a n) = measure_value m (b n))
        ==> (UNIONS {a n | n IN (:num)} IN measure_finite m <=>
             UNIONS {b n | n IN (:num)} IN measure_finite m) /\
            measure_value m (UNIONS {a n | n IN (:num)}) =
            measure_value m (UNIONS {b n | n IN (:num)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `b:num->A->bool`]
    MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  MP_TAC(SPEC_ALL MEASURE_VALUE_COUNTABLE_UNIONS) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_SERIES_UNIQUE;
    MEASURE_VALUE_NOT_FINITE]);;

let PUSHFORWARD_RESTRICT_MEASURE = prove
 (`!(m:A measure_space) (f:A->B) u th.
        th IN measure_sets m /\ (!x. x IN th ==> f x IN u)
        ==> measure_carrier(pushforward_measure f u (restrict_measure m th)) =
            u /\
            (!t. t IN measure_sets
                        (pushforward_measure f u (restrict_measure m th)) <=>
                 t SUBSET u /\ {x | x IN th /\ f x IN t} IN measure_sets m) /\
            (!t. t IN measure_finite
                        (pushforward_measure f u (restrict_measure m th)) <=>
                 t SUBSET u /\ {x | x IN th /\ f x IN t} IN measure_finite m) /\
            (!t. t SUBSET u
                 ==> measure_value
                       (pushforward_measure f u (restrict_measure m th)) t =
                     measure_value m {x | x IN th /\ f x IN t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. {x | x IN th /\ (f:A->B) x IN t} SUBSET th` ASSUME_TAC
  THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; PUSHFORWARD_MEASURE; RESTRICT_MEASURE]);;

let COMPACT_IN_GROUP_SETMUL = prove
 (`!(G:A group) (top:A topology) (k:A->bool) (l:A->bool).
        topological_group G top /\ compact_in top k /\ compact_in top l
        ==> compact_in top (group_setmul G k l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_setmul G k l =
    IMAGE (\w:A#A. group_mul G (FST w) (SND w)) (k CROSS l)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_setmul; EXTENSION; IN_IMAGE; IN_CROSS;
                EXISTS_PAIR_THM; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IMAGE_COMPACT_IN; COMPACT_IN_CROSS; CONTINUOUS_MAP_GROUP_MUL;
    CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]);;

let COMPACT_IN_OPEN_MAP_LIFT = prove
 (`!top top' (f:A->B) k.
        locally_compact_space top /\ open_map (top,top') f /\
        IMAGE f (topspace top) = topspace top' /\ compact_in top' k
        ==> ?d. compact_in top d /\ k SUBSET IMAGE f d`,
  REPEAT GEN_TAC THEN INTRO_TAC "lc om im ck" THEN
  USE_THEN "ck" (MP_TAC o REWRITE_RULE[compact_in]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `{v | open_in top' v /\
                        ?c. compact_in top c /\ v SUBSET IMAGE (f:A->B) c}`))
  THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; SUBSET; IN_UNIONS] THEN
    ASM_SMT_TAC[IN_IMAGE; locally_compact_space; open_map];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM])
                    ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(B->bool)->A->bool` o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `UNIONS (IMAGE (c:(B->bool)->A->bool) V)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IN_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    REMOVE_THEN "lc" (K ALL_TAC) THEN REMOVE_THEN "om" (K ALL_TAC) THEN
    REMOVE_THEN "ck" (K ALL_TAC) THEN ASM SET_TAC[]]);;

let HAAR_MEASURE_PREIMAGE_BOREL = prove
 (`!(G:A group) (topG:A topology) (topH:B topology) (m:A measure_space)
    (f:A->B) t.
        haar_measure G topG m /\ continuous_map (topG,topH) f /\
        borel_in topH t
        ==> {x | x IN group_carrier G /\ f x IN t} IN measure_sets m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `topspace topG = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`topG:A topology`; `topH:B topology`; `f:A->B`; `t:B->bool`]
         BOREL_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental domains: left cosets, exact versions, invariant sets, and   *)
(* HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE (the      *)
(* image measure of a Haar measure restricted to a fundamental domain is a *)
(* scalar multiple of a Haar measure).                                     *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_LEFT_COSET = prove
 (`!G gam (m:A measure_space) theta a.
        abelian_group G /\ left_invariant_measure G m /\
        gam SUBSET group_carrier G /\ a IN group_carrier G /\
        fundamental_domain gam (group_mul G) m theta
        ==> fundamental_domain gam (group_mul G) m (left_coset G a theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. measure_null m s /\ s SUBSET group_carrier G
        ==> measure_null m (left_coset G (a:A) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[measure_null; LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> group_mul G a (group_mul G (group_inv G a) y) = (y:A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y. z IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G z (group_mul G a y) =
              group_mul G a (group_mul G z (y:A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE];
    UNDISCH_TAC
     `measure_ae m (\x:A. ?z. z IN gam /\ group_mul G z x IN theta)` THEN
    REWRITE_TAC[measure_ae] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `left_coset G (a:A) (n INTER group_carrier G)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[INTER_SUBSET; MEASURE_NULL_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G a) (x:A)`) THEN
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV; LEFT_COSET_AS_IMAGE; IN_IMAGE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `left_coset G (a:A) (IMAGE (group_mul G z) theta INTER
                                    IMAGE (group_mul G w) theta)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; GROUP_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; IN_IMAGE; IN_INTER; IMP_CONJ;
      LEFT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[GROUP_MUL_LCANCEL; GROUP_MUL]]);;

let FUNDAMENTAL_DOMAIN_EXACT_SUPERSET = prove
 (`!G gam (m:A measure_space) theta.
        left_invariant_measure G m /\ gam subgroup_of G /\
        fundamental_domain gam (group_mul G) m theta
        ==> ?theta1. fundamental_domain gam (group_mul G) m theta1 /\
                     (!x. x IN group_carrier G
                          ==> ?z. z IN gam /\ group_mul G z x IN theta1) /\
                     theta SUBSET theta1 /\
                     measure_null m (theta1 DIFF theta)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a s. a IN group_carrier G /\ measure_null m s /\ s SUBSET group_carrier G
          ==> measure_null m (left_coset G (a:A) s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[measure_null; LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN `gam SUBSET group_carrier (G:A group) /\ group_id G IN gam`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  UNDISCH_TAC
   `measure_ae m (\x:A. ?z. z IN gam /\ group_mul G z x IN theta)` THEN
  ASM_SIMP_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `e = {x:A | x IN group_carrier G /\
               ~(?z. z IN gam /\ group_mul G z x IN theta)}` THEN
  SUBGOAL_THEN `measure_null m (e:A->bool) /\ e SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_NULL_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `theta UNION e:A->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_SETS_UNION; measure_null; MEASURE_FINITE_IMP_SETS];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `(IMAGE (group_mul G z) theta INTER IMAGE (group_mul G w) theta) UNION
      (IMAGE (group_mul G z) e UNION IMAGE (group_mul G (w:A)) e)` THEN
    ASM_SMT_TAC[IMAGE_UNION; MEASURE_NULL_UNION; LEFT_COSET_AS_IMAGE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?z. z IN gam /\ group_mul G z (x:A) IN theta` THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_LID; IN_UNION] THEN
    EXPAND_TAC "e" THEN ASM SET_TAC[];
    SET_TAC[];
    ASM_SMT_TAC[MEASURE_NULL_SUBSET]]);;

(* On the restriction of m to e the indicator function of s is integrable    *)
(* exactly when e INTER s has finite measure, and then its integral is that  *)
(* measure.                                                                  *)
let MEASURE_REAL_INTEGRAL_RESTRICT_INDICATOR = prove
 (`!(m:A measure_space) e s.
        e IN measure_sets m /\ s IN measure_sets m
        ==> (measure_real_integrable (restrict_measure m e)
               (\x. if x IN s then &1 else &0) <=>
             e INTER s IN measure_finite m) /\
            (e INTER s IN measure_finite m
             ==> measure_real_integral (restrict_measure m e)
                   (\x. if x IN s then &1 else &0) =
                 measure_value m (e INTER s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
  SUBGOAL_THEN
   `(\x:A. if x IN e then (if x IN s then &1 else &0) else &0) =
    (\x. if x IN e INTER s then &1 else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(q ==> p /\ r) /\ (p ==> q) ==> (p <=> q) /\ (q ==> r)`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if x IN e INTER s then &1 else &0`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2` o CONJUNCT1 o CONJUNCT2) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]);;

let FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ =
  prove
 (`!G gam (m:A measure_space) theta theta' s.
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m theta /\
        fundamental_domain gam (group_mul G) m theta' /\
        s IN measure_sets m /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
        ==> (theta INTER s IN measure_finite m <=>
             theta' INTER s IN measure_finite m) /\
            measure_value m (theta INTER s) = measure_value m (theta' INTER s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!z x:A. z IN gam /\ x IN group_carrier G
            ==> (group_mul G z x IN s <=> x IN s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (gam:A->bool)`; `group_mul (G:A group)`;
    `m:A measure_space`; `theta:A->bool`; `theta':A->bool`;
    `\x:A. if x IN s then &1 else &0`] FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_action;
               MEASURE_MEASURABLE_REAL_INDICATOR; fundamental_domain] THEN
  ASM_SMT_TAC[SUBGROUP_GENERATED; GROUP_MUL; GROUP_MUL_LID; GROUP_MUL_ASSOC;
    MEASURE_REAL_INTEGRAL_RESTRICT_INDICATOR; MEASURE_VALUE_NOT_FINITE; fundamental_domain]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_INVARIANT_SET_MEASURABLE
  = prove
(`!G gam (m:A measure_space) theta s.
    left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
    theta IN measure_sets m /\
    (!x. x IN group_carrier G
         ==> ?z. z IN gam /\ group_mul G z x IN theta) /\
    s SUBSET group_carrier G /\
    (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
    ==> (theta INTER s IN measure_sets m <=> s IN measure_sets m)`,
 INTRO_TAC "!G gam m theta s; li sg cg th cov ss inv" THEN
 USE_THEN "sg" (MP_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
 INTRO_TAC "gs g1 gi gm" THEN
 USE_THEN "ss" (LABEL_TAC "sc" o REWRITE_RULE[SUBSET]) THEN
 EQ_TAC THENL
  [INTRO_TAC "ts"; INTRO_TAC "sm" THEN ASM_SIMP_TAC[MEASURE_SETS_INTER]] THEN
 SUBGOAL_THEN
  `s = UNIONS {left_coset G (group_inv G z) (theta INTER s) | (z:A) IN gam}`
 SUBST1_TAC THENL
  [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
   REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; LEFT_COSET_AS_IMAGE;
               IN_IMAGE; IN_INTER] THEN
   ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID];
   MATCH_MP_TAC MEASURE_SETS_UNIONS THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[SIMPLE_IMAGE; COUNTABLE_IMAGE]; ALL_TAC] THEN
   ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_COSET_INTER_INVARIANT
  = prove
(`!G gam g (theta:A->bool) s.
    abelian_group G /\ gam SUBSET group_carrier G /\ g IN group_carrier G /\
    theta SUBSET group_carrier G /\ s SUBSET group_carrier G /\
    (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
    ==> left_coset G (group_inv G g) (theta INTER left_coset G g s) =
        left_coset G (group_inv G g) theta INTER s /\
        left_coset G g s SUBSET group_carrier G /\
        (!z x. z IN gam /\ x IN left_coset G g s
               ==> group_mul G z x IN left_coset G g s)`,
 INTRO_TAC "!G gam g theta s; ab gs gg tg sg inv" THEN
 REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN REPEAT CONJ_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_INTER] THEN ASM_SMT_TAC[GROUP_MUL_ASSOC;
     GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_MUL_RINV];
   REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[GROUP_MUL];
   ASM_SMT_TAC[IN_IMAGE; GROUP_MUL_ASSOC; abelian_group]]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PREIMAGE_TRANSLATE
  = prove
(`!G H (f:A->B) theta g t.
    group_homomorphism (G,H) f /\ theta SUBSET group_carrier G /\
    g IN group_carrier G
    ==> {x | x IN theta /\ f x IN t} =
        theta INTER {x | x IN group_carrier G /\ f x IN t} /\
        {x | x IN theta /\
             f x IN {y | y IN group_carrier H /\ group_mul H (f g) y IN t}} =
        theta INTER
        left_coset G (group_inv G g) {x | x IN group_carrier G /\ f x IN t}`,
 INTRO_TAC "!G H f theta g t; hom tg gg" THEN
 USE_THEN "hom" (STRIP_ASSUME_TAC o
   REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
 REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; LEFT_COSET_AS_IMAGE;
             IN_IMAGE] THEN
 CONJ_TAC THEN X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN theta` THEN
 ASM_REWRITE_TAC[] THEN
 (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[]]) THEN
 ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
   GROUP_MUL_LID]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_INVARIANT_TRANSLATE_FD
  = prove
(`!G gam (m:A measure_space) theta g s.
    abelian_group G /\ left_invariant_measure G m /\ gam subgroup_of G /\
    COUNTABLE gam /\ fundamental_domain gam (group_mul G) m theta /\
    (!x. x IN group_carrier G
         ==> ?z. z IN gam /\ group_mul G z x IN theta) /\
    g IN group_carrier G /\ s SUBSET group_carrier G /\
    (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
    ==> (theta INTER left_coset G g s IN measure_sets m <=>
         theta INTER s IN measure_sets m) /\
        (theta INTER left_coset G g s IN measure_finite m <=>
         theta INTER s IN measure_finite m) /\
        measure_value m (theta INTER left_coset G g s) =
        measure_value m (theta INTER s)`,
 INTRO_TAC "!G gam m theta g s; ab li sg cg fd cov gg ss inv" THEN
 USE_THEN "fd" (LABEL_TAC "tm" o CONJUNCT1 o
   REWRITE_RULE[fundamental_domain]) THEN
 USE_THEN "sg" (LABEL_TAC "gs" o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
 SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` (LABEL_TAC "tg")
 THENL
  [ASM_SMT_TAC[left_invariant_measure; MEASURE_SETS_SUBSET_CARRIER];
   ALL_TAC] THEN
 MP_TAC(SPEC_ALL
   HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_COSET_INTER_INVARIANT)
                  THEN
 ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_INVARIANT_SET_MEASURABLE;
   LEFT_INVARIANT_MEASURE_TRANSLATE; FUNDAMENTAL_DOMAIN_LEFT_COSET; GROUP_INV;
   FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ; MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_NOT_FINITE]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PUSHFORWARD_LEFT_INVARIANT
  = prove
(`!G H (m:A measure_space) (f:A->B) gam theta.
    abelian_group G /\ left_invariant_measure G m /\
    group_homomorphism (G,H) f /\
    IMAGE f (group_carrier G) = group_carrier H /\
    gam subgroup_of G /\ COUNTABLE gam /\
    (!z. z IN gam ==> f z = group_id H) /\
    fundamental_domain gam (group_mul G) m theta /\
    (!x. x IN group_carrier G
         ==> ?z. z IN gam /\ group_mul G z x IN theta)
    ==> left_invariant_measure H
         (pushforward_measure f (group_carrier H) (restrict_measure m theta))`,
 INTRO_TAC "!G H m f gam theta; ab li hom onto sg cg fz fd cov" THEN
 USE_THEN "fd" (LABEL_TAC "tm" o CONJUNCT1 o
   REWRITE_RULE[fundamental_domain]) THEN
 USE_THEN "sg" (LABEL_TAC "gs" o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
 SUBGOAL_THEN `theta SUBSET group_carrier (G:A group)` (LABEL_TAC "tg")
 THENL
  [ASM_SMT_TAC[left_invariant_measure; MEASURE_SETS_SUBSET_CARRIER];
   ALL_TAC] THEN
 SUBGOAL_THEN `!x. x IN theta ==> (f:A->B) x IN group_carrier H`
 (LABEL_TAC "fth") THENL
  [ASM_SMT_TAC[FUN_IN_IMAGE];
   ALL_TAC] THEN
 MP_TAC(ISPECL [`m:A measure_space`; `f:A->B`; `group_carrier (H:B group)`;
                `theta:A->bool`] PUSHFORWARD_RESTRICT_MEASURE) THEN
 ANTS_TAC THENL [ASM_REWRITE_TAC[]; INTRO_TAC "mc ms mf mv"] THEN
 USE_THEN "mc" (fun th -> REWRITE_TAC[left_invariant_measure; th]) THEN
 X_GEN_TAC `a:B` THEN DISCH_TAC THEN
 SUBGOAL_THEN `?g:A. g IN group_carrier G /\ (f:A->B) g = a`
 (X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
 THENL
  [ASM_SMT_TAC[IN_IMAGE];
   ALL_TAC] THEN
 MP_TAC(ISPECL
  [`pushforward_measure (f:A->B) (group_carrier H) (restrict_measure m theta)`;
   `group_mul H ((f:A->B) g)`; `group_carrier (H:B group)`]
  PUSHFORWARD_MEASURE_EQ_SELF) THEN
 ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
 X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
 ASM_SIMP_TAC[SUBSET_RESTRICT] THEN
 MP_TAC(SPEC_ALL HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PREIMAGE_TRANSLATE)
                  THEN
 ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_INVARIANT_TRANSLATE_FD;
   GROUP_INV; group_homomorphism; GROUP_MUL; GROUP_MUL_LID]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_FD_SATURATION_FINITE
  = prove
(`!G gam (m:A measure_space) theta e.
       left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
       fundamental_domain gam (group_mul G) m theta /\ e IN measure_finite m
       ==> theta INTER group_setmul G gam e IN measure_finite m`,
 REPEAT GEN_TAC THEN INTRO_TAC "li sg cg fd ef" THEN
 USE_THEN "fd" (STRIP_ASSUME_TAC o REWRITE_RULE[fundamental_domain]) THEN
 USE_THEN "sg" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of]) THEN
 SUBGOAL_THEN `!t:A->bool. t IN measure_sets m ==> t SUBSET group_carrier G`
 ASSUME_TAC THENL [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER;
   left_invariant_measure]; ALL_TAC] THEN
 SUBGOAL_THEN `(e:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
  [ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
 SUBGOAL_THEN
  `?en:num->A. (!i. en i IN gam) /\ (!z. z IN gam ==> ?i. en i = z)`
 (X_CHOOSE_THEN `en:num->A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ens")))
 THENL
  [ASM_SMT_TAC[COUNTABLE_AS_IMAGE; IN_IMAGE];
   ALL_TAC] THEN
 SUBGOAL_THEN `!i. (en:num->A) i IN group_carrier G` ASSUME_TAC THENL
  [ASM_SMT_TAC[]; ALL_TAC] THEN
 SUBGOAL_THEN `!g x:A. g IN group_carrier G /\ x IN group_carrier G
     ==> group_mul G (group_inv G g) (group_mul G g x) = x` ASSUME_TAC THENL
  [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
   ALL_TAC] THEN
 SUBGOAL_THEN `!i j. group_mul G (group_mul G ((en:num->A) i)
     (group_inv G (en j))) (en j) = en i` (LABEL_TAC "fa") THENL
  [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                GROUP_MUL_RID]; ALL_TAC] THEN
 ABBREV_TAC `nn = \n. if (en:num->A) n = group_id G then {}
    else IMAGE (group_mul G (en n)) theta INTER
         IMAGE (group_mul G (group_id G)) theta` THEN
 ABBREV_TAC `N = UNIONS {(nn:num->A->bool) n | n IN (:num)}` THEN
 SUBGOAL_THEN `measure_null m (N:A->bool)` ASSUME_TAC THENL
  [EXPAND_TAC "N" THEN MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
   ASM_SMT_TAC[MEASURE_NULL_EMPTY]; ALL_TAC] THEN
 ABBREV_TAC `a = \n. (theta DIFF N) INTER left_coset G ((en:num->A) n) e` THEN
 SUBGOAL_THEN `!n. (a:num->A->bool) n IN measure_sets m` ASSUME_TAC THENL
  [ASM_SMT_TAC[MEASURE_SETS_INTER; MEASURE_SETS_DIFF; MEASURE_NULL_IMP_SETS;
    LEFT_INVARIANT_MEASURE_TRANSLATE; MEASURE_FINITE_IMP_SETS];
   ALL_TAC] THEN
 MP_TAC(SPEC_ALL MEASURE_DISJOINTED_SETS) THEN ASM_REWRITE_TAC[] THEN
 DISCH_THEN(X_CHOOSE_THEN `b:num->A->bool` STRIP_ASSUME_TAC) THEN
 SUBGOAL_THEN `!n x:A. x IN (b:num->A->bool) n
     ==> x IN theta /\ ~(x IN N) /\
         ?y. y IN e /\ x = group_mul G (en n) y` (LABEL_TAC "bch") THENL
  [ASM_SMT_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE];
    ALL_TAC] THEN
 ABBREV_TAC `c = \n. {x:A | x IN group_carrier G /\
                            group_mul G (en n) x IN (b:num->A->bool) n}` THEN
 SUBGOAL_THEN
  `!n. (c:num->A->bool) n = left_coset G (group_inv G (en n)) (b n)`
 ASSUME_TAC THENL
  [GEN_TAC THEN EXPAND_TAC "c" THEN
   REWRITE_TAC[EXTENSION; IN_ELIM_THM; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
   ASM_SMT_TAC[];
   ALL_TAC] THEN
 SUBGOAL_THEN `!n. (c:num->A->bool) n IN measure_sets m /\
      (c n IN measure_finite m <=> (b:num->A->bool) n IN measure_finite m) /\
      measure_value m (c n) = measure_value m (b n)` ASSUME_TAC THENL
  [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]; ALL_TAC] THEN
 SUBGOAL_THEN `!i j. ~(i = j) ==> DISJOINT ((c:num->A->bool) i) (c j)`
 ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
   REWRITE_TAC[IN_DISJOINT; IN_ELIM_THM; NOT_EXISTS_THM] THEN
   X_GEN_TAC `x:A` THEN DISCH_THEN STRIP_ASSUME_TAC THEN
   ASM_CASES_TAC `(en:num->A) i = en j` THENL
    [ASM_SMT_TAC[IN_DISJOINT]; ALL_TAC] THEN
   SUBGOAL_THEN `group_mul G ((en:num->A) i) x IN N` MP_TAC THENL
    [ALL_TAC; ASM_SMT_TAC[]] THEN
   SUBGOAL_THEN `group_mul G ((en:num->A) i) (group_inv G (en j)) IN gam`
   MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th -> USE_THEN "ens"
     (X_CHOOSE_TAC `k:num` o C MATCH_MP th)) THEN
   EXPAND_TAC "N" THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
   EXISTS_TAC `(nn:num->A->bool) k` THEN CONJ_TAC THENL
    [EXISTS_TAC `k:num` THEN REWRITE_TAC[]; ALL_TAC] THEN
   EXPAND_TAC "nn" THEN
   SUBGOAL_THEN `~((en:num->A) k = group_id G)` (fun th -> REWRITE_TAC[th])
   THENL
    [ASM_SMT_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
   REWRITE_TAC[IN_INTER; IN_IMAGE] THEN ASM_SMT_TAC[GROUP_MUL_ASSOC;
     GROUP_MUL_LID];
   ALL_TAC] THEN
 SUBGOAL_THEN `UNIONS {(c:num->A->bool) n | n IN (:num)} IN measure_finite m`
 ASSUME_TAC THENL
  [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `e:A->bool` THEN
   ASM_SIMP_TAC[MEASURE_SETS_UNIONS_SEQ; UNIONS_SUBSET; FORALL_IN_GSPEC;
     IN_UNIV] THEN
   X_GEN_TAC `n:num` THEN
   REWRITE_TAC[SUBSET; LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
   ASM_SMT_TAC[];
   ALL_TAC] THEN
 SUBGOAL_THEN `UNIONS {(b:num->A->bool) n | n IN (:num)} IN measure_finite m`
 ASSUME_TAC THENL
  [MP_TAC(ISPECL [`m:A measure_space`; `b:num->A->bool`; `c:num->A->bool`]
     MEASURE_DISJOINT_UNIONS_SEQ_EQ) THEN
   ASM_SMT_TAC[]; ALL_TAC] THEN
 SUBGOAL_THEN `group_setmul G gam e =
               UNIONS {left_coset G ((en:num->A) n) e | n IN (:num)}`
 SUBST1_TAC THENL
  [REWRITE_TAC[group_setmul; UNIONS_GSPEC; EXTENSION; IN_ELIM_THM;
               LEFT_COSET_AS_IMAGE; IN_IMAGE; IN_UNIV] THEN
   ASM_SMT_TAC[]; ALL_TAC] THEN
 MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
 EXISTS_TAC `UNIONS {(b:num->A->bool) n | n IN (:num)} UNION N` THEN
 REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC MEASURE_SETS_UNIONS_SEQ THEN
   ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; MEASURE_FINITE_IMP_SETS];
   ASM_SIMP_TAC[MEASURE_FINITE_UNION; MEASURE_NULL_IMP_FINITE];
   ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN
   REWRITE_TAC[UNIONS_GSPEC; SUBSET; IN_INTER; IN_UNION; IN_ELIM_THM;
               IN_DIFF; IN_UNIV; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
   MESON_TAC[]]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PREIMAGE_SUBSET_SETMUL
  = prove
(`!G H (f:A->B) gam d D1 k.
       abelian_group G /\ group_homomorphism (G,H) f /\
       gam SUBSET group_carrier G /\ d SUBSET group_carrier G /\
       group_kernel (G,H) f SUBSET group_setmul G gam d /\
       D1 SUBSET group_carrier G /\ k SUBSET IMAGE f D1
       ==> {x | x IN group_carrier G /\ f x IN k} SUBSET
           group_setmul G gam (group_setmul G D1 d)`,
 REPEAT GEN_TAC THEN INTRO_TAC "ab hom sg sd ker d1 kf" THEN
 USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism]) THEN
 REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
 SUBGOAL_THEN `?y:A. y IN D1 /\ (f:A->B) x = f y` STRIP_ASSUME_TAC THENL
  [ASM SET_TAC[]; ALL_TAC] THEN
 SUBGOAL_THEN `(y:A) IN group_carrier G /\ (f:A->B) y IN group_carrier H`
 STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
 SUBGOAL_THEN `group_mul G (group_inv G y) (x:A) IN group_setmul G gam d`
 MP_TAC THENL
  [USE_THEN "ker" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
   ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_MUL; GROUP_INV;
     GROUP_MUL_LINV];
   ALL_TAC] THEN
 REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
 DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
 SUBGOAL_THEN `x:A = group_mul G y (group_mul G (group_inv G y) x)`
 SUBST1_TAC THENL
  [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
   ALL_TAC] THEN
 ASM_SMT_TAC[abelian_group; GROUP_MUL_ASSOC]);;

(* The part of a fundamental domain th that f maps into a compact set k has  *)
(* finite Haar measure (H need only be a Hausdorff topological group).       *)
let HAAR_MEASURE_FUNDAMENTAL_DOMAIN_PREIMAGE_COMPACT_FINITE = prove
(`!(G:A group) (topG:A topology) (H:B group) (topH:B topology)
   (m:A measure_space) (f:A->B) gam d th k.
       abelian_group G /\ haar_measure G topG m /\
       topological_group H topH /\ hausdorff_space topH /\
       group_homomorphism (G,H) f /\ continuous_map (topG,topH) f /\
       open_map (topG,topH) f /\
       IMAGE f (group_carrier G) = group_carrier H /\
       gam subgroup_of G /\ COUNTABLE gam /\
       compact_in topG d /\
       group_kernel (G,H) f SUBSET group_setmul G gam d /\
       fundamental_domain gam (group_mul G) m th /\
       compact_in topH k
       ==> {x | x IN th /\ f x IN k} IN measure_finite m`,
 REPEAT GEN_TAC THEN
 INTRO_TAC "ab hG tH t2 hom cont op surj sg cg cd ker fd ck" THEN
 USE_THEN "hG" (STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure; radon_measure])
   THEN
 SUBGOAL_THEN `topspace topG = group_carrier (G:A group) /\
               topspace topH = group_carrier (H:B group)` STRIP_ASSUME_TAC
 THENL [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
 SUBGOAL_THEN `th SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
  [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
    THEN
 MP_TAC(ISPECL [`topG:A topology`; `topH:B topology`; `f:A->B`; `k:B->bool`]
        COMPACT_IN_OPEN_MAP_LIFT) THEN
 ASM_REWRITE_TAC[] THEN
 DISCH_THEN(X_CHOOSE_THEN `D1:A->bool` STRIP_ASSUME_TAC) THEN
 MP_TAC(SPEC_ALL
   HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PREIMAGE_SUBSET_SETMUL)
          THEN
 ANTS_TAC THENL
  [ASM_SMT_TAC[subgroup_of; COMPACT_IN_SUBSET_TOPSPACE];
   DISCH_TAC] THEN
 MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
 EXISTS_TAC `th INTER group_setmul G gam (group_setmul G D1 (d:A->bool))`
   THEN
 ASM_SIMP_TAC[HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_FD_SATURATION_FINITE;
   COMPACT_IN_GROUP_SETMUL] THEN CONJ_TAC THENL
  [SUBGOAL_THEN `{x | x IN th /\ (f:A->B) x IN k} =
                 th INTER {x | x IN group_carrier G /\ f x IN k}`
   SUBST1_TAC THENL
    [MP_TAC(ASSUME `th SUBSET group_carrier (G:A group)`) THEN SET_TAC[];
     ALL_TAC] THEN
   MATCH_MP_TAC MEASURE_SETS_INTER THEN CONJ_TAC THENL
    [ASM_SMT_TAC[fundamental_domain]; ALL_TAC] THEN
   ASM_SMT_TAC[HAAR_MEASURE_PREIMAGE_BOREL; CLOSED_IMP_BOREL_IN;
     COMPACT_IN_IMP_CLOSED_IN];
   ASM_SMT_TAC[]]);;

let
  HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_FD_EXACT_NULL_CARRIER
  = prove
(`!G gam (m:A measure_space) th.
    left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
    th SUBSET group_carrier G /\
    (!x. x IN group_carrier G ==> ?z. z IN gam /\ group_mul G z x IN th) /\
    measure_null m th
    ==> measure_null m (group_carrier G)`,
 REPEAT STRIP_TAC THEN
 SUBGOAL_THEN `gam SUBSET group_carrier (G:A group) /\ group_id G IN gam`
 STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
 MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
 ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
 DISCH_THEN(X_CHOOSE_TAC `r:num->A`) THEN
 SUBGOAL_THEN `!n. (r:num->A) n IN group_carrier G` ASSUME_TAC THENL
  [ASM SET_TAC[]; ALL_TAC] THEN
 MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
 EXISTS_TAC
  `UNIONS {left_coset G (group_inv G ((r:num->A) n)) th | n IN (:num)}` THEN
 CONJ_TAC THENL
  [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
  ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; GROUP_INV; measure_null];
   REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN
   X_GEN_TAC `x:A` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `?n. z = (r:num->A) n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
   THENL [ASM SET_TAC[]; ALL_TAC] THEN
   EXISTS_TAC `left_coset G (group_inv G ((r:num->A) n)) th` THEN
   ASM_SMT_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
     GROUP_MUL_LID; GROUP_INV]]);;

let HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE =
  prove
   (`!(G:A group) (topG:A topology) (H:B group) (topH:B topology)
   (m:A measure_space) (n:B measure_space) (f:A->B) gam d theta.
        abelian_group G /\ abelian_group H /\
        haar_measure G topG m /\ haar_measure H topH n /\
        second_countable topG /\
        group_homomorphism (G,H) f /\ continuous_map (topG,topH) f /\
        open_map (topG,topH) f /\
        IMAGE f (group_carrier G) = group_carrier H /\
        gam subgroup_of G /\ COUNTABLE gam /\
        (!z. z IN gam ==> f z = group_id H) /\
        compact_in topG d /\
        group_kernel (G,H) f SUBSET group_setmul G gam d /\
        fundamental_domain gam (group_mul G) m theta
        ==> ?c. &0 < c /\
                !t. borel_in topH t
                    ==> {x | x IN theta /\ f x IN t} IN measure_sets m /\
                        ({x | x IN theta /\ f x IN t} IN measure_finite m <=>
                         t IN measure_finite n) /\
                        measure_value m {x | x IN theta /\ f x IN t} =
                        c * measure_value n t`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "abG abH hG hH sc hom cont op surj sg cg fz cd ker fd" THEN
  USE_THEN "hG" (STRIP_ASSUME_TAC o REWRITE_RULE[haar_measure]) THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism]) THEN
  SUBGOAL_THEN `topspace topG = group_carrier (G:A group) /\
                topspace topH = group_carrier (H:B group) /\
                measure_carrier m = group_carrier G` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[topological_group; haar_measure;
                       left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `theta IN measure_sets m /\ theta SUBSET group_carrier (G:A
    group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
     THEN
  MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_EXACT_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta1:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `theta1 IN measure_sets m /\
                theta1 SUBSET group_carrier (G:A group)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC]
     THEN
  SUBGOAL_THEN `!z x. z IN gam /\ x IN group_carrier G
                      ==> (z:A) IN group_carrier G /\
                          group_mul G z x IN group_carrier G /\
                          (f:A->B) (group_mul G z x) = f x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; GROUP_MUL; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `borel_in topH (group_carrier (H:B group))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BOREL_IN_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN theta1 /\ (f:A->B) x IN group_carrier H} = theta1`
  ASSUME_TAC THENL
   [MAP_EVERY MP_TAC [ASSUME `theta1 SUBSET group_carrier (G:A group)`;
                      ASSUME `IMAGE (f:A->B) (group_carrier G) = group_carrier
                        H`]
    THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->B`; `group_carrier (H:B group)`;
                 `theta1:A->bool`] PUSHFORWARD_RESTRICT_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY MP_TAC [ASSUME `theta1 SUBSET group_carrier (G:A group)`;
                      ASSUME `IMAGE (f:A->B) (group_carrier G) = group_carrier
                        H`]
    THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A measure_space`; `f:A->B`;
                 `gam:A->bool`; `theta1:A->bool`]
         HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_PUSHFORWARD_LEFT_INVARIANT)
           THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m' = pushforward_measure (f:A->B) (group_carrier H)
                     (restrict_measure m theta1)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:B group`; `topH:B topology`; `n:B measure_space`;
                 `m':B measure_space`] LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE)
                   THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SECOND_COUNTABLE_OPEN_MAP_IMAGE];
      X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[BOREL_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      SUBGOAL_THEN `{x | x IN theta1 /\ (f:A->B) x IN s} =
                    theta1 INTER {x | x IN group_carrier G /\ f x IN s}`
      SUBST1_TAC THENL
       [MP_TAC(ASSUME `theta1 SUBSET group_carrier (G:A group)`) THEN
        SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MEASURE_SETS_INTER; HAAR_MEASURE_PREIMAGE_BOREL];
      X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
      MATCH_MP_TAC HAAR_MEASURE_FUNDAMENTAL_DOMAIN_PREIMAGE_COMPACT_FINITE THEN
      ASM_SMT_TAC[haar_measure]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cm"))) THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [ASM_SMT_TAC[measure_null;
     HAAR_MEASURE_PUSHFORWARD_RESTRICT_FUNDAMENTAL_DOMAIN_EQ_SCALE_FD_EXACT_NULL_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN group_carrier G /\ (f:A->B) x IN t} IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HAAR_MEASURE_PREIMAGE_BOREL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN theta /\ (f:A->B) x IN t} =
    theta INTER {x | x IN group_carrier G /\ f x IN t} /\
    {x | x IN theta1 /\ (f:A->B) x IN t} =
    theta1 INTER {x | x IN group_carrier G /\ f x IN t}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ; MEASURE_SETS_INTER; BOREL_IN_SUBSET_TOPSPACE]);;
