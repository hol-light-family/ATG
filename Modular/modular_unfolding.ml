(* ========================================================================= *)
(* Unfolding of an integral over a quotient of the upper half-plane.         *)
(*                                                                           *)
(* Let f be a function on the upper half-plane H that is absolutely          *)
(* integrable for the invariant measure dx dy / y^2, and G a subgroup of     *)
(* the modular group such that the sum                                       *)
(*                                                                           *)
(*   F(z) = family_sum G (\g. f(fractional_linear g z))                      *)
(*                                                                           *)
(* of the translates of f under G exists at every point z of H. Then F is    *)
(* invariant under G, it is absolutely integrable over every translate of    *)
(* the standard fundamental domain of the modular group, and for G of        *)
(* finite index the integral of F over the quotient of H by G is twice the   *)
(* integral of f over H:                                                     *)
(*                                                                           *)
(*   modular_quotient_integral G F =                                         *)
(*   Cx(&2) * integral upper_halfplane (\z. f z / Cx(Im z pow 2)).           *)
(*                                                                           *)
(* The factor is 2 whether -I is in G or not: the sum is over the matrices   *)
(* of G, and g and -g act in the same way, while                             *)
(* modular_quotient_integral G is a sum over the cosets G x in the modular   *)
(* group. Below, L is group_carrier modular_group, D is                      *)
(* modular_fundamental_domain, g z is fractional_linear g z, and "f is       *)
(* integrable over H" is                                                     *)
(* (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane.      *)
(*                                                                           *)
(* Main results:                                                             *)
(*   FRACTIONAL_LINEAR_MODULAR_MUL: (g h) z = g (h z) for g, h in L and z    *)
(*     in H.                                                                 *)
(*   UNFOLD_MODULAR_INVARIANT: the sum F of the translates of f under a      *)
(*     subgroup G is invariant under G (as a value of family_sum; no         *)
(*     convergence is assumed).                                              *)
(*   UNFOLD_MODULAR_INTEGRABLE: if f is integrable over H and the family of  *)
(*     the f(g z), g in G, is summable for every z in H, then F o x is       *)
(*     absolutely integrable over D for every x in L.                        *)
(*   UNFOLD_MODULAR_REPRESENTATIVES: under the same hypotheses, for a        *)
(*     finite set r of representatives of the cosets G x, the integrals of   *)
(*     the F o x over D, x in r, add up to 2 times the integral of f over    *)
(*     H.                                                                    *)
(*   UNFOLD_MODULAR: the formula above for modular_quotient_integral, for G  *)
(*     of finite index.                                                      *)
(*                                                                           *)
(* Two general facts proved on the way:                                      *)
(*   UNF_FAMILY_SUM_INTEGRAL: a countable family of absolutely integrable    *)
(*     functions u a on a set s, for which the integrals of the norms form   *)
(*     a summable family and which is summable at every point of s, can be   *)
(*     integrated term by term: its sum is absolutely integrable on s, and   *)
(*     the integrals of the u a form a summable family whose sum is the      *)
(*     integral of the sum.                                                  *)
(*   UNF_RMUL_BIJ: the right multiplication by an element of a subgroup is   *)
(*     a bijection of the subgroup.                                          *)
(*                                                                           *)
(* Method. The translates g(D), g in L, tile H with multiplicity 2           *)
(* (MODULAR_TILING_REPRESENTATIVES of Modular/hecke_adjoint.ml for the       *)
(* subgroup L and the representative I), so that the integrals of f, and of  *)
(* |f|, over the g(D) sum to twice the integral over H along every           *)
(* enumeration of L (MODULAR_TILING_INTEGRAL_SERIES); the integral of f      *)
(* over g(D) is the integral of f o g over D by the invariance of            *)
(* dx dy / y^2, and a series that converges absolutely is a summable family  *)
(* with the same sum. This is UNF_GROUP_GEN, for functions with values in    *)
(* real^N; translation by x in L permutes L (UNF_GROUP_TRANSLATE_GEN). For a *)
(* subgroup G and x in L, the functions                                      *)
(* z |-> f(g (x z)) / y^2, g in G, are absolutely integrable over D, the     *)
(* integrals of their norms form a summable family, as a subfamily of that   *)
(* of the group theorem for |f|, and their sum at a point z of D is          *)
(* F(x z) / y^2: so they can be integrated term by term, which gives the     *)
(* integrability of F o x and the integral of F o x over D as the sum over   *)
(* G of the integrals of f over the sets g(x(D)) (UNF_TERMWISE). For a set   *)
(* r of representatives the sets x(D), x in r, form a tiling of              *)
(* multiplicity 2 for G, so the sum over x in r of these series is twice     *)
(* the integral of f over H. Term by term integration is the theorem of      *)
(* Beppo Levi for series (ABSOLUTELY_INTEGRABLE_SERIES of                    *)
(* Multivariate/mellin.ml), transported to an unordered sum over a           *)
(* countable index set along an enumeration.                                 *)
(*                                                                           *)
(* Sources: the unfolding of an integral over a fundamental domain against   *)
(* a sum over a group is the first step of the method of R. A. Rankin and    *)
(* A. Selberg, see D. Bump, Automorphic Forms and Representations, section   *)
(* 1.6, and H. Iwaniec, Spectral Methods of Automorphic Forms; for the       *)
(* integration of a series term by term, W. Rudin, Real and Complex          *)
(* Analysis, chapter 1.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

needs "Multivariate/family_sums.ml";;
needs "Modular/hecke_adjoint.ml";;
needs "Modular/quotient_integral.ml";;
needs "Multivariate/mellin.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Term by term integration of a countable family of functions. If the       *)
(* functions u a, a in k, are absolutely integrable on s, the integrals of   *)
(* their norms form a summable family, and the family of the values u a x    *)
(* is summable for every x in s, then the sum is absolutely integrable on s  *)
(* and its integral is the sum of the integrals.                             *)
(* ------------------------------------------------------------------------- *)

let UNF_FAMILY_SUM_INTEGRAL = prove
 (`!(u:A->real^M->real^N) k s.
        COUNTABLE k /\
        (!a. a IN k ==> u a absolutely_integrable_on s) /\
        family_summable k (\a. integral s (\x. lift(norm(u a x)))) /\
        (!x. x IN s ==> family_summable k (\a. u a x))
        ==> (\x. family_sum k (\a. u a x)) absolutely_integrable_on s /\
            ((\a. integral s (u a)) family_sums
             integral s (\x. family_sum k (\a. u a x))) k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num->A`; `j:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `summable j
     (\i. integral s
            (\x. lift(norm((u:A->real^M->real^N) ((e:num->A) i) x))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMMABLE_REINDEX; family_summable; summable; o_DEF;
     FAMILY_SUMS_SERIES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. (u:A->real^M->real^N) ((e:num->A) i)`;
    `\x. family_sum (IMAGE (e:num->A) j) (\a. (u:A->real^M->real^N) a x)`;
    `s:real^M->bool`; `j:num->bool`] ABSOLUTELY_INTEGRABLE_SERIES) THEN
  ASM_SIMP_TAC[REAL_SUMMABLE; o_DEF; LIFT_DROP] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FAMILY_SUMS_FAMILY_SUM; FAMILY_SUMS_REINDEX; o_DEF;
     FAMILY_SUMS_SERIES];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THEN
  REWRITE_TAC[o_DEF] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_SERIES_EQ o snd) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\i. drop(integral s
               (\x. lift(norm((u:A->real^M->real^N) ((e:num->A) i) x))))` THEN
  ASM_REWRITE_TAC[o_DEF; LIFT_DROP] THEN EXISTS_TAC `0` THEN
  ASM_SMT_TAC[NORM_LIFT; REAL_ABS_NORM; ABSOLUTELY_INTEGRABLE_LE]);;

(* ------------------------------------------------------------------------- *)
(* The right multiplication by an element of a subgroup permutes it.         *)
(* ------------------------------------------------------------------------- *)

let UNF_RMUL_BIJ = prove
 (`!(G:A group) h a.
        h subgroup_of G /\ a IN h
        ==> (!x. x IN h ==> group_mul G x a IN h) /\
            (!y. y IN h ==> ?!x. x IN h /\ group_mul G x a = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `group_mul G y (group_inv G (a:A))` THEN
   ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; GROUP_MUL_ASSOC;
     GROUP_MUL_LINV; GROUP_MUL_RID];
    ASM_SMT_TAC[GROUP_MUL_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* The action of a product of two matrices of the modular group.             *)
(* ------------------------------------------------------------------------- *)

let FRACTIONAL_LINEAR_MODULAR_MUL = prove
 (`!g h z. g IN group_carrier modular_group /\
           h IN group_carrier modular_group /\ z IN upper_halfplane
           ==> fractional_linear (group_mul modular_group g h) z =
               fractional_linear g (fractional_linear h z)`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; MODULAR_GROUP_MUL;
    FRACTIONAL_LINEAR_MUL_POS]);;

(* ------------------------------------------------------------------------- *)
(* A translate of an integrable function is integrable over the fundamental  *)
(* domain D, and its integral is the integral of the function over the       *)
(* translate of D, by the invariance of dx dy / y^2: for functions with      *)
(* values in real^N, for one matrix and for a product g x, and for complex   *)
(* functions.                                                                *)
(* ------------------------------------------------------------------------- *)

let UNF_DIV_CMUL = prove
 (`!w y. w / Cx(y pow 2) = inv(y pow 2) % w`,
  REWRITE_TAC[COMPLEX_CMUL; CX_INV; complex_div] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let UNF_NORM_DIV = prove
 (`!w y. lift(norm(w / Cx(y pow 2))) = inv(y pow 2) % lift(norm w)`,
  ASM_SMT_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_POW; REAL_POW2_ABS;
    LIFT_CMUL; real_div]);;

let UNF_IMAGE_DOMAIN = prove
 (`!g. g IN group_carrier modular_group
       ==> IMAGE (fractional_linear g) modular_fundamental_domain SUBSET
           upper_halfplane /\
           lebesgue_measurable
            (IMAGE (fractional_linear g) modular_fundamental_domain)`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE;
    LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE;
    LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let UNF_TRANSLATE_GEN = prove
 (`!(h:complex->real^N) g.
        (\z. inv(Im z pow 2) % h z) absolutely_integrable_on upper_halfplane /\
        g IN group_carrier modular_group
        ==> (\z. inv(Im z pow 2) % h(fractional_linear g z))
            absolutely_integrable_on modular_fundamental_domain /\
            integral modular_fundamental_domain
              (\z. inv(Im z pow 2) % h(fractional_linear g z)) =
            integral (IMAGE (fractional_linear g) modular_fundamental_domain)
              (\z. inv(Im z pow 2) % h z)`,
  ASM_SMT_TAC[HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN;
    LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; IN_MODULAR_GROUP;
    ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET; UNF_IMAGE_DOMAIN]);;

let UNF_TRANSLATE2_GEN = prove
 (`!(h:complex->real^N) g x.
        (\z. inv(Im z pow 2) % h z) absolutely_integrable_on upper_halfplane /\
        g IN group_carrier modular_group /\ x IN group_carrier modular_group
        ==> (\z. inv(Im z pow 2) %
                 h(fractional_linear g (fractional_linear x z)))
            absolutely_integrable_on modular_fundamental_domain /\
            integral modular_fundamental_domain
              (\z. inv(Im z pow 2) %
                   h(fractional_linear g (fractional_linear x z))) =
            integral
              (IMAGE (fractional_linear g)
                     (IMAGE (fractional_linear x) modular_fundamental_domain))
              (\z. inv(Im z pow 2) % h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `group_mul modular_group g x`]
    UNF_TRANSLATE_GEN) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  SUBGOAL_THEN
   `!z. z IN modular_fundamental_domain
        ==> fractional_linear (group_mul modular_group g x) z =
            fractional_linear g (fractional_linear x z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_MUL;
     MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (fractional_linear (group_mul modular_group g x))
          modular_fundamental_domain =
    IMAGE (fractional_linear g)
          (IMAGE (fractional_linear x) modular_fundamental_domain)`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; INTEGRAL_EQ]);;

let UNF_TRANSLATE2 = prove
 (`!f g x.
        (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
        g IN group_carrier modular_group /\ x IN group_carrier modular_group
        ==> (\z. f(fractional_linear g (fractional_linear x z)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain /\
            integral modular_fundamental_domain
              (\z. f(fractional_linear g (fractional_linear x z)) /
                   Cx(Im z pow 2)) =
            integral
              (IMAGE (fractional_linear g)
                     (IMAGE (fractional_linear x) modular_fundamental_domain))
              (\z. f z / Cx(Im z pow 2))`,
  REWRITE_TAC[UNF_DIV_CMUL] THEN MATCH_ACCEPT_TAC UNF_TRANSLATE2_GEN);;

(* ------------------------------------------------------------------------- *)
(* Unfolding for the modular group. The translates of D by all matrices of   *)
(* the modular group tile the upper half-plane twice (g and -g give the      *)
(* same translate), so the integrals of an integrable function over them     *)
(* sum to twice its integral over the upper half-plane, along every          *)
(* enumeration of the group; the series converges absolutely, since the      *)
(* same holds for the norm of the function.                                  *)
(* ------------------------------------------------------------------------- *)

let UNF_TILING_SERIES = prove
 (`!(f:complex->real^N) (e:num->int^2^2) k.
        group_carrier modular_group = IMAGE e k /\
        (!i j. i IN k /\ j IN k /\ e i = e j ==> i = j) /\
        f absolutely_integrable_on upper_halfplane
        ==> ((\i. integral
                    (IMAGE (fractional_linear (e i))
                           modular_fundamental_domain) f)
             sums (&2 % integral upper_halfplane f)) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k ==> (e:num->int^2^2) i IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `{group_id modular_group:int^2^2}`;
    `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
    `e:num->int^2^2`; `k:num->bool`; `upper_halfplane`;
    `f:complex->real^N`] MODULAR_TILING_INTEGRAL_SERIES) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[MODULAR_TILING_REPRESENTATIVES; CARRIER_SUBGROUP_OF;
     FINITE_SING; GROUP_ID; IN_SING; RIGHT_COSET_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_SING; MODULAR_GROUP_ID] THEN
  SUBGOAL_THEN `fractional_linear (ring_matrix_1 integer_ring) = \z. z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FRACTIONAL_LINEAR_ID]; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_ID] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE `(t:A->bool) SUBSET s ==> s INTER t = t`) THEN
  ASM_SIMP_TAC[UNF_IMAGE_DOMAIN]);;

let UNF_GROUP_GEN = prove
 (`!h:complex->real^N.
        (\z. inv(Im z pow 2) % h z) absolutely_integrable_on upper_halfplane
        ==> ((\g. integral modular_fundamental_domain
                    (\z. inv(Im z pow 2) % h(fractional_linear g z)))
             family_sums
             (&2 % integral upper_halfplane (\z. inv(Im z pow 2) % h z)))
            (group_carrier modular_group)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\g. integral (IMAGE (fractional_linear g) modular_fundamental_domain)
                 (\z. inv(Im z pow 2) % (h:complex->real^N) z)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[UNF_TRANSLATE_GEN]; ALL_TAC] THEN
  MP_TAC COUNTABLE_MODULAR_GROUP THEN
  GEN_REWRITE_TAC LAND_CONV [COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num->int^2^2`; `k:num->bool`] THEN STRIP_TAC THEN
  ABBREV_TAC `f = \z. inv(Im z pow 2) % (h:complex->real^N) z` THEN
  SUBGOAL_THEN
   `!i. i IN k ==> (e:num->int^2^2) i IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THEN
  REWRITE_TAC[o_DEF] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_SERIES_EQ o snd) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[UNF_TILING_SERIES]] THEN
  MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC
   `\i. drop(integral
              (IMAGE (fractional_linear ((e:num->int^2^2) i))
                     modular_fundamental_domain)
              (\z. lift(norm((f:complex->real^N) z))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_DROP] THEN MATCH_MP_TAC SUMS_SUMMABLE THEN
    EXISTS_TAC
     `&2 % integral upper_halfplane
                    (\z. lift(norm((f:complex->real^N) z)))` THEN
    ASM_SIMP_TAC[UNF_TILING_SERIES; ABSOLUTELY_INTEGRABLE_NORM];
    EXISTS_TAC `0` THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[NORM_LIFT; REAL_ABS_NORM] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_LE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_SIMP_TAC[UNF_IMAGE_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the translates f o g o x with a fixed matrix x of the        *)
(* modular group: g |-> g x permutes the group. In particular the integrals  *)
(* over D of the norms of these translates form a summable family.           *)
(* ------------------------------------------------------------------------- *)

let UNF_GROUP_TRANSLATE_GEN = prove
 (`!(h:complex->real^N) x.
        (\z. inv(Im z pow 2) % h z) absolutely_integrable_on upper_halfplane /\
        x IN group_carrier modular_group
        ==> ((\g. integral modular_fundamental_domain
                    (\z. inv(Im z pow 2) %
                         h(fractional_linear g (fractional_linear x z))))
             family_sums
             (&2 % integral upper_halfplane (\z. inv(Im z pow 2) % h z)))
            (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP UNF_GROUP_GEN) THEN
  MP_TAC(ISPECL
   [`modular_group`; `group_carrier modular_group`; `x:int^2^2`]
   UNF_RMUL_BIJ) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP FAMILY_SUMS_BIJECTION th)]) THEN
  ASM_SMT_TAC[FAMILY_SUMS_EQ; o_THM; INTEGRAL_EQ;
    FRACTIONAL_LINEAR_MODULAR_MUL;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let UNF_NORM_SUMMABLE = prove
 (`!f x.
        (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
        x IN group_carrier modular_group
        ==> family_summable (group_carrier modular_group)
             (\g. integral modular_fundamental_domain
                    (\z. lift(norm(f(fractional_linear g
                                       (fractional_linear x z)) /
                                   Cx(Im z pow 2)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) ASSUME_TAC) THEN
  REWRITE_TAC[UNF_NORM_DIV] THEN DISCH_TAC THEN
  MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
  EXISTS_TAC
   `&2 % integral upper_halfplane
           (\z. inv(Im z pow 2) % lift(norm((f:complex->complex) z)))` THEN
  MP_TAC(ISPECL [`\z. lift(norm((f:complex->complex) z))`; `x:int^2^2`]
    UNF_GROUP_TRANSLATE_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the translates of f under a subgroup G is invariant under G.   *)
(* ------------------------------------------------------------------------- *)

let UNFOLD_MODULAR_INVARIANT = prove
 (`!G (f:complex->real^N) g z.
        G subgroup_of modular_group /\ g IN G /\ z IN upper_halfplane
        ==> family_sum G
              (\h. f(fractional_linear h (fractional_linear g z))) =
            family_sum G (\h. f(fractional_linear h z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `g:int^2^2`]
    UNF_RMUL_BIJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    ISPEC `\h. (f:complex->real^N)(fractional_linear h z)` o
    MATCH_MP FAMILY_SUM_BIJECTION) THEN
  ASM_SMT_TAC[FAMILY_SUM_EQ; o_THM; FRACTIONAL_LINEAR_MODULAR_MUL;
    SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Term by term integration over D of the sum of the translates of f under   *)
(* a set G of matrices of the modular group, composed with a matrix x of     *)
(* the modular group: the sum is absolutely integrable over D for            *)
(* dx dy / y^2, and its integral is the sum over g in G of the integrals of  *)
(* the functions z |-> f(g (x z)).                                           *)
(* ------------------------------------------------------------------------- *)

let UNF_TERMWISE = prove
 (`!G f x.
        G SUBSET group_carrier modular_group /\
        (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
        (!z. z IN upper_halfplane
             ==> family_summable G (\g. f(fractional_linear g z))) /\
        x IN group_carrier modular_group
        ==> (\z. family_sum G
                   (\g. f(fractional_linear g (fractional_linear x z))) /
                 Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain /\
            ((\g. integral modular_fundamental_domain
                    (\z. f(fractional_linear g (fractional_linear x z)) /
                         Cx(Im z pow 2)))
             family_sums
             integral modular_fundamental_domain
               (\z. family_sum G
                      (\g. f(fractional_linear g (fractional_linear x z))) /
                    Cx(Im z pow 2))) G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\g z. (f:complex->complex)
             (fractional_linear g (fractional_linear x z)) /
           Cx(Im z pow 2)`;
    `G:int^2^2->bool`; `modular_fundamental_domain`]
   UNF_FAMILY_SUM_INTEGRAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[COUNTABLE_SUBSET; COUNTABLE_MODULAR_GROUP; UNF_TRANSLATE2;
      FAMILY_SUMMABLE_SUBSET; UNF_NORM_SUMMABLE; FAMILY_SUMMABLE_COMPLEX_DIV;
        FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
        MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRAL_EQ; ABSOLUTELY_INTEGRABLE_EQ; FAMILY_SUM_COMPLEX_DIV;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let UNFOLD_MODULAR_INTEGRABLE = prove
 (`!G f x.
        G subgroup_of modular_group /\
        (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
        (!z. z IN upper_halfplane
             ==> family_summable G (\g. f(fractional_linear g z))) /\
        x IN group_carrier modular_group
        ==> (\z. family_sum G
                   (\g. f(fractional_linear g (fractional_linear x z))) /
                 Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain`,
  ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; UNF_TERMWISE]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding for a set r of representatives of the cosets G x: the           *)
(* translates x(D), x in r, form a tiling of multiplicity 2 for G, and the   *)
(* integral of the sum over x(D) is the series of the integrals of f over    *)
(* the sets g(x(D)), g in G.                                                 *)
(* ------------------------------------------------------------------------- *)

let UNFOLD_MODULAR_REPRESENTATIVES = prove
 (`!G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
        (!z. z IN upper_halfplane
             ==> family_summable G (\g. f(fractional_linear g z)))
        ==> vsum r (\x. integral modular_fundamental_domain
                          (\z. family_sum G
                                 (\g. f(fractional_linear g
                                          (fractional_linear x z))) /
                               Cx(Im z pow 2))) =
            Cx(&2) * integral upper_halfplane (\z. f z / Cx(Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `COUNTABLE(G:int^2^2->bool)` MP_TAC THENL
   [ASM_MESON_TAC[COUNTABLE_SUBSET; COUNTABLE_MODULAR_GROUP]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num->int^2^2`; `k:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!i. i IN k ==> (e:num->int^2^2) i IN group_carrier modular_group) /\
    (!x. x IN r ==> x IN group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC
   `\i. vsum r
         (\x. integral
               (IMAGE (fractional_linear ((e:num->int^2^2) i))
                      (IMAGE (fractional_linear x)
                             modular_fundamental_domain))
               (\z. (f:complex->complex) z / Cx(Im z pow 2)))` THEN
  EXISTS_TAC `k:num->bool` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`IMAGE (e:num->int^2^2) k`; `f:complex->complex`; `x:int^2^2`]
     UNF_TERMWISE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUMS_REINDEX th]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    ASM_SMT_TAC[o_THM; UNF_TRANSLATE2];
    MP_TAC(ISPECL
     [`2`; `r:int^2^2->bool`;
      `\x. IMAGE (fractional_linear x) modular_fundamental_domain`;
      `e:num->int^2^2`; `k:num->bool`; `upper_halfplane`;
      `\z. (f:complex->complex) z / Cx(Im z pow 2)`]
     MODULAR_TILING_INTEGRAL_SERIES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN
      MATCH_MP_TAC MODULAR_TILING_REPRESENTATIVES THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE `(t:A->bool) SUBSET s ==> s INTER t = t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding for the integral over the quotient by a subgroup G of finite    *)
(* index: the sum of the translates of f under G is invariant under G, so    *)
(* its integral over the quotient is the sum over a set of representatives   *)
(* of the cosets G x.                                                        *)
(* ------------------------------------------------------------------------- *)

let UNFOLD_MODULAR = prove
 (`!G f. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on upper_halfplane /\
         (!z. z IN upper_halfplane
              ==> family_summable G (\g. f(fractional_linear g z)))
         ==> modular_quotient_integral G
               (\z. family_sum G (\g. f(fractional_linear g z))) =
             Cx(&2) * integral upper_halfplane (\z. f z / Cx(Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SMT_TAC[MODULAR_QUOTIENT_INTEGRAL_REPRESENTATIVES;
    UNFOLD_MODULAR_INVARIANT; UNFOLD_MODULAR_REPRESENTATIVES]);;
