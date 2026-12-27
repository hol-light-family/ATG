(* ========================================================================= *)
(* Tilings of the upper half-plane by translates of the fundamental domain   *)
(* of the modular group, and the unfolding of an integral along a tiling.    *)
(*                                                                           *)
(* Below, L is group_carrier modular_group, D is modular_fundamental_domain  *)
(* and g z is fractional_linear g z.                                         *)
(*                                                                           *)
(* Main results:                                                             *)
(*   modular_tiling m G J D: the finite family of the measurable subsets     *)
(*     D j, j in J, of the upper half-plane is a tiling of multiplicity m    *)
(*     for the set G of matrices, that is, for almost every z the numbers    *)
(*     of the g in G with z in g(D j) are finite and add up, over j in J,    *)
(*     to m.                                                                 *)
(*   MODULAR_TILING_COSETS_GEN: if every element of L is g (r j) with g in   *)
(*     G and j in J, for only one j, then the translates (r j)(D) of the     *)
(*     fundamental domain form a tiling of multiplicity 2 for G, whether G   *)
(*     contains -I or not (by MODULAR_FUNDAMENTAL_DOMAIN_IMAGES of           *)
(*     Modular/modular_action.ml: almost every z lies in the images of D     *)
(*     under exactly two matrices h and -h).                                 *)
(*   MODULAR_TILING_INTEGRAL_SERIES: the unfolding step: the integrals over  *)
(*     the intersections of a set s with the translates of the tiles sum to  *)
(*     m times the integral over s.                                          *)
(*   MODULAR_TILING_REPRESENTATIVES: for a subgroup G of the modular group,  *)
(*     the translates x(D) of the fundamental domain by a finite set of      *)
(*     representatives x of the cosets G x form a tiling of multiplicity 2   *)
(*     for G.                                                                *)
(*                                                                           *)
(* The counting lemma on which the unfolding rests is general measure        *)
(* theory and is in Multivariate/measure.ml (INTEGRAL_MULTIPLICITY_SERIES):  *)
(* if f is absolutely integrable on s and almost every point of s lies in    *)
(* finitely many, at most m, of the measurable sets a i, i in k, then the    *)
(* integrals of f over the sets s INTER a i sum to the integral over s of f  *)
(* times the number of the a i that contain the point, and so to m times     *)
(* the integral of f over s if that number is m almost everywhere            *)
(* (INTEGRAL_CONSTANT_MULTIPLICITY_SERIES).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 40 theorems of this file are kept.   *)

needs "Modular/petersson.ml";;
needs "Modular/hecke.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Tilings. The finite family of the measurable subsets D j, j in J, of the  *)
(* upper half-plane is a tiling of multiplicity m for the set G of matrices  *)
(* if for almost every z the numbers of the g in G with z in the image of    *)
(* D j under g are finite and add up, over j in J, to m.                     *)
(* ------------------------------------------------------------------------- *)

let modular_tiling = new_definition
 `modular_tiling m (G:int^2^2->bool) (J:A->bool) (D:A->complex->bool) <=>
        FINITE J /\
        (!j. j IN J
             ==> D j SUBSET upper_halfplane /\ lebesgue_measurable(D j)) /\
        ?t. negligible t /\
            !z. z IN upper_halfplane DIFF t
                ==> (!j. j IN J
                         ==> FINITE {g | g IN G /\
                                         z IN IMAGE (fractional_linear g)
                                                    (D j)}) /\
                    nsum J (\j. CARD {g | g IN G /\
                                          z IN IMAGE (fractional_linear g)
                                                     (D j)}) = m`;;

let MODULAR_TILING_COSETS_GEN_LEMMA_1 = prove
 (`!(a:B) b p q.
        (p /\ q ==> ~(a = b))
        ==> CARD((if p then {a} else {}) UNION (if q then {b} else {})) =
            (if p then 1 else 0) + (if q then 1 else 0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`p:bool`; `q:bool`] THEN
  ASM_REWRITE_TAC[UNION_EMPTY; CARD_SING; CARD_CLAUSES; ARITH] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SET_RULE `{a:B} UNION {b} = {a,b}`; CARD_CLAUSES;
               FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
               ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The translates of the fundamental domain by a system of representatives r *)
(* j of the cosets G r of a set G of matrices of the modular group form a    *)
(* tiling of multiplicity 2, whether G contains -I or not: almost every z    *)
(* lies in the images of the fundamental domain under exactly two matrices h *)
(* and -h, and each of them is g (r j) for one pair g, j.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_COSETS_GEN = prove
 (`!G (J:A->bool) r.
        G SUBSET group_carrier modular_group /\
        FINITE J /\
        (!j. j IN J ==> r j IN group_carrier modular_group) /\
        (!h. h IN group_carrier modular_group
             ==> ?g j. g IN G /\ j IN J /\
                       h = group_mul modular_group g (r j)) /\
        (!g g' j j'.
             g IN G /\ g' IN G /\ j IN J /\ j' IN J /\
             group_mul modular_group g (r j) =
             group_mul modular_group g' (r j')
             ==> j = j')
        ==> modular_tiling 2 G J
              (\j. IMAGE (fractional_linear (r j))
                         modular_fundamental_domain)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ e ==> f <=>
        a /\ b /\ c /\ d /\ ~f ==> ~e`]))))) THEN
  ASM_REWRITE_TAC[modular_tiling] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_GROUP;
     IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE;
     LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE;
     MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
     LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN];
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS {IMAGE (fractional_linear g)
                  (frontier modular_fundamental_domain) |
            g IN group_carrier modular_group}` THEN
  REWRITE_TAC[NEGLIGIBLE_UNIONS_MODULAR_IMAGES_FRONTIER] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IMAGES) THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `h1 = group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1)) h0` THEN
  SUBGOAL_THEN
   `h1 IN group_carrier modular_group /\ ~(h1:int^2^2 = h0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; MODULAR_GROUP_NEG_1; GROUP_MUL_RCANCEL; GROUP_ID;
     GROUP_MUL_LID; MODULAR_GROUP_ID; MODULAR_GROUP_NEG_1_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?g0 j0. g0 IN G /\ (j0:A) IN J /\
             h0 = group_mul modular_group g0 (r j0)) /\
    (?g1 j1. g1 IN G /\ (j1:A) IN J /\
             h1 = group_mul modular_group g1 (r j1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN G ==> g IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> {g | g IN G /\
                 z IN IMAGE (fractional_linear g)
                            (IMAGE (fractional_linear ((r:A->int^2^2) j))
                                   modular_fundamental_domain)} =
            (if j = j0 then {g0} else {}) UNION
            (if j = j1 then {g1} else {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!g. g IN G
          ==> (z IN IMAGE (fractional_linear g)
                          (IMAGE (fractional_linear ((r:A->int^2^2) j))
                                 modular_fundamental_domain) <=>
               group_mul modular_group g (r j) = h0 \/
               group_mul modular_group g (r j) = h1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(SPECL
       [`g:int^2^2`; `(r:A->int^2^2) j`; `modular_fundamental_domain`]
       IMAGE_FRACTIONAL_LINEAR_MUL) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[IN_MODULAR_GROUP;
         MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `group_mul modular_group g ((r:A->int^2^2) j)` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL; IN_INSERT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
    ASM_SMT_TAC[GROUP_MUL_RCANCEL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; FINITE_SING; FINITE_EMPTY];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `nsum (J:A->bool) (\j. (if j = j0 then 1 else 0) + (if j =
    j1 then 1 else 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULAR_TILING_COSETS_GEN_LEMMA_1 THEN
      ASM_SMT_TAC[];
    ASM_SIMP_TAC[NSUM_ADD; NSUM_DELTA] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding along a tiling: if G is the injective image of a set k of       *)
(* natural numbers under e, then the integrals of f over the intersections   *)
(* of s with the images of the tiles under the e i, i in k, sum to m times   *)
(* the integral of f over s.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_INTEGRAL_SERIES = prove
 (`!m (J:A->bool) D (e:num->int^2^2) k s (f:complex->real^N).
        modular_tiling m (IMAGE e k) J D /\
        (!i. i IN k ==> e i IN group_carrier modular_group) /\
        (!i i'. i IN k /\ i' IN k /\ e i = e i' ==> i = i') /\
        s SUBSET upper_halfplane /\ f absolutely_integrable_on s
        ==> ((\i. vsum J
                   (\j. integral
                         (s INTER IMAGE (fractional_linear (e i)) (D j)) f))
             sums (&m % integral s f)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tiling] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (ASSUME_TAC o ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c ==> d <=> a /\ b /\ ~d ==> ~c`])
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x j. x IN upper_halfplane DIFF t /\ j IN J
          ==> FINITE {i | i IN k /\
                          x IN IMAGE (fractional_linear ((e:num->int^2^2) i))
                                     ((D:A->complex->bool) j)} /\
              CARD {i | i IN k /\
                        x IN IMAGE (fractional_linear (e i)) (D j)} =
              CARD {g | g IN IMAGE e k /\
                        x IN IMAGE (fractional_linear g) (D j)}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{g | g IN IMAGE (e:num->int^2^2) k /\
           x IN IMAGE (fractional_linear g) ((D:A->complex->bool) j)} =
      IMAGE e {i | i IN k /\ x IN IMAGE (fractional_linear (e i)) (D j)}`
    ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ; CARD_IMAGE_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (\x. &(CARD {i | i IN k /\
                             x IN IMAGE (fractional_linear
                                          ((e:num->int^2^2) i))
                                        ((D:A->complex->bool) j)}) %
                 (f:complex->real^N) x) absolutely_integrable_on s /\
            ((\i. integral (s INTER IMAGE (fractional_linear (e i)) (D j)) f)
             sums
             integral s
              (\x. &(CARD {i | i IN k /\
                               x IN IMAGE (fractional_linear (e i)) (D j)}) %
                   f x)) k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->real^N`; `s:complex->bool`;
      `\i. IMAGE (fractional_linear ((e:num->int^2^2) i))
                 ((D:A->complex->bool) j)`;
      `k:num->bool`; `m:num`] INTEGRAL_MULTIPLICITY_SERIES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE;
       IN_MODULAR_GROUP];
      EXISTS_TAC `t:complex->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN upper_halfplane DIFF t` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[NSUM_SUBSET_SIMPLE; NSUM_SING; SING_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j i. integral
            (s INTER IMAGE (fractional_linear ((e:num->int^2^2) i))
                           ((D:A->complex->bool) j))
            (f:complex->real^N)`;
    `\j. integral s
          (\x. &(CARD {i | i IN k /\
                           x IN IMAGE (fractional_linear
                                        ((e:num->int^2^2) i))
                                      ((D:A->complex->bool) j)}) %
               (f:complex->real^N) x)`;
    `k:num->bool`; `J:A->bool`] SERIES_VSUM_FINITE) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_VSUM; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  TRANS_TAC EQ_TRANS `integral s (\x. &m % (f:complex->real^N) x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]] THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `t:complex->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN upper_halfplane DIFF t` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check
   (is_conj o snd o dest_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* More on tilings. A set r of representatives of the cosets G x of a        *)
(* subgroup G gives a tiling of multiplicity 2 by the translates of the      *)
(* fundamental domain.                                                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_REPRESENTATIVES = prove
 (`!G r. G subgroup_of modular_group /\
         FINITE r /\ r SUBSET group_carrier modular_group /\
         (!g. g IN group_carrier modular_group
              ==> ?!x. x IN r /\ g IN right_coset modular_group G x)
         ==> modular_tiling 2 G r
               (\x. IMAGE (fractional_linear x) modular_fundamental_domain)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_TILING_COSETS_GEN THEN
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; RIGHT_COSET_AS_IMAGE; IN_IMAGE;
    GROUP_MUL]);;
