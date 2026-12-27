(* ========================================================================= *)
(* Modular forms for subgroups of finite index of the modular group: cusps,  *)
(* the general slash, the norm, the Sturm bound.                             *)
(*                                                                           *)
(* Throughout, G is a subgroup of finite index of the modular group, which   *)
(* is written                                                                *)
(*                                                                           *)
(*   G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)     *)
(*                                                                           *)
(* with the cosets of Library/grouptheory.ml: group_cosets modular_group G   *)
(* is the set of the right cosets right_coset modular_group G x = G x, and   *)
(* y IN right_coset modular_group G x says that y = g x for some g in G      *)
(* (RIGHT_COSET_AS_IMAGE). Nothing here refers to particular subgroups, and  *)
(* several statements need less than a subgroup of finite index.             *)
(*                                                                           *)
(* One constant is defined: for g in the modular group,                      *)
(*                                                                           *)
(*   modular_cusp_width G g = the least n >= 1 such that g T^n g^-1 is in G, *)
(*                                                                           *)
(* where T^n = ring_mat2 (&1) (&n) (&0) (&1) (MODULAR_GROUP_POW_T) and       *)
(* g x g^-1 is group_conjugation modular_group g x. For f invariant under G  *)
(* the function modular_slash k g f has the period modular_cusp_width G g.   *)
(* (If -T^n is in g^-1 G g and T^n is not, an "irregular cusp", this is      *)
(* twice the width of the cusp in the geometric sense.)                      *)
(*                                                                           *)
(* Cosets and widths:                                                        *)
(*   MODULAR_COSET_REPRESENTATIVES_EXIST: there is a finite set r of         *)
(*     representatives of the right cosets of G in the modular group: every  *)
(*     x of the group lies in right_coset modular_group G y for exactly one  *)
(*     y in r. This condition on r, with r inside the group, is the          *)
(*     hypothesis "r is a set of representatives" of all later statements.   *)
(*     It is the case of the modular group of the theorems on                *)
(*     representatives of the cosets of a subgroup h of any group, which are *)
(*     in Library/grouptheory.ml (existence, the splitting of the condition  *)
(*     into existence and injectivity, r has as many elements as there are   *)
(*     cosets, exactly one element of r lies in h, two sets of               *)
(*     representatives correspond to each other) and in                      *)
(*     Library/symmetric_group.ml (right multiplication by an element of the *)
(*     group permutes r up to left factors in h).                            *)
(*   MODULAR_CUSP_WIDTH_LEMMA (with MODULAR_CUSP_WIDTH_POS,                  *)
(*   MODULAR_CUSP_WIDTH, MODULAR_CUSP_WIDTH_DIVIDES, _DIVIDES_NUM): the      *)
(*     width is at least 1 and at most the index, and g T^n g^-1 is in G iff *)
(*     the width divides n, for every integer n (by                          *)
(*     GROUP_POW_IN_SUBGROUP_FINITE_INDEX of Library/grouptheory.ml: some    *)
(*     power x^n with 1 <= n <= index lies in a subgroup of finite index,    *)
(*     and SUBGROUP_OF_INTEGER_GROUP: the subgroups of the integers are the  *)
(*     sets of the multiples of a number d).                                 *)
(*   MODULAR_CUSP_WIDTH_EQ_1, _ID, _ID_EQ_1: the width is 1 iff              *)
(*     g T g^-1 is in G; T^n is in G iff the width at the identity divides   *)
(*     n, so this width is 1 iff T is in G.                                  *)
(*                                                                           *)
(* Forms and cusps:                                                          *)
(*   MODULAR_SLASH_MODULAR_FORMS, MODULAR_SLASH_CUSP_FORMS: the general      *)
(*     slash. If h is an integer matrix of positive determinant and for      *)
(*     every g' in G' there is g in G with h g' = g h, then                  *)
(*     modular_slash k h maps modular_forms k G into modular_forms k G' and  *)
(*     cusp forms into cusp forms (G is any set of matrices and G' any       *)
(*     subset of the modular group).                                         *)
(*   MODULAR_FORMS_CUSP_REPRESENTATIVES: the condition at the cusps needs    *)
(*     only be checked on a set s such that every element of the modular     *)
(*     group is g' x h with g' in G, x in s and h in the stabilizer of       *)
(*     infinity.                                                             *)
(*   MODULAR_FORMS_QSERIES_CUSP: for f in modular_forms k G and g in the     *)
(*     modular group, with w = modular_cusp_width G g, modular_slash k g f   *)
(*     is on the upper half-plane the sum of the series of the               *)
(*     qcoefficient (&w) (modular_slash k g f) n * nome (&w) z pow n.        *)
(*     MODULAR_FORMS_QSERIES_PERIOD is the expansion in nome (&n) for any    *)
(*     n >= 1 with g T^n g^-1 in G, and MODULAR_FORMS_QSERIES_WIDTH is the   *)
(*     expansion of f itself.                                                *)
(*                                                                           *)
(* The norm, for a finite set r of representatives of the cosets G x:        *)
(*   MODULAR_FORMS_NORM: the product over x in r of the modular_slash k x f  *)
(*     is a modular form of weight k * &(CARD r) and level one;              *)
(*   MODULAR_SLASH_CPRODUCT_EQ_0: the product vanishes on the upper          *)
(*     half-plane iff f does.                                                *)
(*   MODULAR_FORMS_NORM_GEN is the same from G' to G, for subgroups          *)
(*   G' SUBSET G of the modular group and r representing the cosets G' x     *)
(*   inside G.                                                               *)
(*                                                                           *)
(* Consequences, with the index m = CARD(group_cosets modular_group G):      *)
(*   MODULAR_FORMS_WEIGHT_ZERO_GEN: forms of weight 0 are constant.          *)
(*   MODULAR_FORMS_STURM: the Sturm bound. If T is in G, a form f of weight  *)
(*     k with qcoefficient (&1) f n = 0 for all n such that 12 n <= k m      *)
(*     vanishes on the upper half-plane. MODULAR_FORMS_STURM_GEN: the same   *)
(*     without T in G, for the coefficients of the expansion of f in         *)
(*     nome (&w), w = modular_cusp_width G (group_id modular_group).         *)
(*                                                                           *)
(* The general facts used here are in earlier files. Library/grouptheory.ml  *)
(* has the theorems on representatives of cosets (IN_RIGHT_COSET_EQ and      *)
(* RIGHT_COSET_REPRESENTATIVES_EXIST, _ALT, _IMAGE, _CARD, _IN_SUBGROUP,     *)
(* _BIJECTION), GROUP_POW_IN_SUBGROUP_FINITE_INDEX, and the theorems on the  *)
(* cosets of a conjugate subgroup (CARD_EQ_GROUP_COSETS_CONJUGATION with its *)
(* two corollaries FINITE_GROUP_COSETS_CONJUGATION and                       *)
(* CARD_GROUP_COSETS_CONJUGATION); Library/symmetric_group.ml has            *)
(* RIGHT_COSET_REPRESENTATIVES_PERMUTES.                                     *)
(* Multivariate/canal.ml has EVENTUALLY_BOUNDED_CPRODUCT, and                *)
(* Multivariate/periodic_holomorphic.ml has QSERIES_BOUNDED_DIV_NOME_POW and *)
(* NOME_POW_NUM. Modular/modular_group.ml has the translations as the powers *)
(* of sl2_t (GROUP_HOMOMORPHISM_MODULAR_TRANSLATION, MODULAR_GROUP_ZPOW_T,   *)
(* MODULAR_GROUP_POW_T).                                                     *)
(* Modular/modular_forms.ml has the lemmas on the slash operator: finite     *)
(* products, functions vanishing after a slash, the slash by two matrices of *)
(* the same coset G x for a function that is invariant under G               *)
(* (MODULAR_SLASH_CPRODUCT, MODULAR_SLASH_EQ_0, MODULAR_SLASH_RIGHT_COSET,   *)
(* MODULAR_SLASH_MUL_MUL_INVARIANT), and the slash by an upper triangular    *)
(* integer matrix h of positive determinant (h$2$1 = &0), which keeps        *)
(* boundedness and limits at +i oo                                           *)
(* (EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN,                   *)
(* LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN).                                  *)
(*                                                                           *)
(* Method. For x in a set r of representatives and g in the modular group,   *)
(* x g = g' p(x) with g' in G and p a permutation of r, so that slashing by  *)
(* g permutes the functions modular_slash k x f; hence their product is      *)
(* invariant. The product N, of weight k m, is the norm of f. The            *)
(* holomorphic functions on the upper half-plane have no zero divisors       *)
(* (HOLOMORPHIC_FUNCTION_ENTIRE_PRODUCT), so N vanishes only if f does, and  *)
(* the statement on weight 0 (through the norm of f - f(i)) and the Sturm    *)
(* bound follow from those of level one in Modular/level_one.ml. For the     *)
(* Sturm bound, w of the factors of N are the translates f(z + j), j < w,    *)
(* the other factors are bounded at +i oo, and                               *)
(* nome (&w) z pow w = nome (&1) z; so if the expansion of f in nome (&w)    *)
(* starts at the index n, then N / nome (&1) z pow n is bounded at +i oo     *)
(* (MODULAR_FORMS_NORM_ORDER) and the expansion of N starts at n as well     *)
(* (QSERIES_BOUNDED_DIV_NOME_POW). The conditions at the cusps for the       *)
(* general slash come from HECKE_MATRICES_EXISTS of Modular/hecke.ml: h x is *)
(* y m with y in the modular group and m upper triangular.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 92 theorems of this file are kept.  *)

needs "Modular/hecke.ml";;
needs "Modular/level_one.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Multivariate/complex_ring.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A fact about groups: the subgroups of the integers are the sets of the    *)
(* multiples of a number d (compare SUBGROUP_OF_CYCLIC_GROUP_EXPLICIT of     *)
(* Library/grouptheory.ml, on the subgroups of a cyclic group).              *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_INTEGER_GROUP = prove
 (`!s. s subgroup_of integer_group <=> ?d. s = {n | &d divides n}`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    REWRITE_TAC[subgroup_of; INTEGER_GROUP; SUBSET_UNIV; IN_ELIM_THM] THEN
    CONV_TAC INTEGER_RULE] THEN
  MP_TAC(SPEC `s:int->bool`
   (CONJUNCT2(REWRITE_RULE[PID] PID_INTEGER_RING))) THEN
  REWRITE_TAC[ring_ideal; principal_ideal; INTEGER_RING; IN_UNIV; SUBSET_UNIV;
              INTEGER_RING_IDEAL_GENERATED_SING] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[INTEGER_GROUP; SUBSET_UNIV] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ZPOW; GROUP_ZPOW_INTEGER_GROUP];
    DISCH_THEN(X_CHOOSE_THEN `a:int` (SUBST1_TAC o SYM)) THEN
    EXISTS_TAC `num_of_int(abs a)` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_LABS]]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the cosets of a subgroup of finite index of the        *)
(* modular group: there is a finite set of them, with as many elements as    *)
(* there are cosets, and one of its elements can be taken in the subgroup.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COSET_REPRESENTATIVES_EXIST = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> ?r. FINITE r /\ CARD r = CARD(group_cosets modular_group G) /\
               r SUBSET group_carrier modular_group /\
               !g. g IN group_carrier modular_group
                   ==> ?!x. x IN r /\ g IN right_coset modular_group G x`,
  ASM_SMT_TAC[RIGHT_COSET_REPRESENTATIVES_EXIST; RIGHT_COSET_REPRESENTATIVES_CARD]);;

let MODULAR_COSET_REPRESENTATIVES_LEMMA = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> ?r x. FINITE r /\ CARD r = CARD(group_cosets modular_group G) /\
                 r SUBSET group_carrier modular_group /\
                 (!g. g IN group_carrier modular_group
                      ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
                 x IN r /\ x IN G`,
  ASM_SMT_TAC[MODULAR_COSET_REPRESENTATIVES_EXIST;
    RIGHT_COSET_REPRESENTATIVES_IN_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The width of a cusp: modular_cusp_width G g is the least n >= 1 such      *)
(* that g T^n g^-1 is in G. For a subgroup G of finite index the integers n  *)
(* with g T^n g^-1 in G are a subgroup of the integers that contains some    *)
(* n with 1 <= n <= index, hence the multiples of the width.                 *)
(* ------------------------------------------------------------------------- *)

let modular_cusp_width = new_definition
 `modular_cusp_width (G:int^2^2->bool) (g:int^2^2) =
        minimal n. 1 <= n /\
                   group_conjugation modular_group g
                     (ring_mat2 (&1) (&n) (&0) (&1)) IN G`;;

let MODULAR_TRANSLATION_CONJUGATION_IN_SUBGROUP = prove
 (`!G g. G subgroup_of modular_group /\ g IN group_carrier modular_group
         ==> ?d. !n. group_conjugation modular_group g
                       (ring_mat2 (&1) n (&0) (&1)) IN G <=>
                     &d divides n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_group`; `modular_group`;
    `group_conjugation modular_group g o (\n. ring_mat2 (&1) n (&0) (&1))`;
    `G:int^2^2->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_HOMOMORPHISM_MODULAR_TRANSLATION;
      GROUP_HOMOMORPHISM_CONJUGATION];
    ASM_SIMP_TAC[SUBGROUP_OF_INTEGER_GROUP; INTEGER_GROUP; IN_UNIV; o_THM; EXTENSION;
      IN_ELIM_THM]]);;

let MODULAR_CUSP_WIDTH_LEMMA = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> 1 <= modular_cusp_width G g /\
            modular_cusp_width G g <= CARD(group_cosets modular_group G) /\
            (group_conjugation modular_group g
               (ring_mat2 (&1) n (&0) (&1)) IN G <=>
             &(modular_cusp_width G g) divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_TRANSLATION_CONJUGATION_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  MP_TAC(ISPECL
   [`modular_group`; `G:int^2^2->bool`;
    `group_conjugation modular_group g sl2_t`]
   GROUP_POW_IN_SUBGROUP_FINITE_INDEX) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; MODULAR_GROUP_GENERATORS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[DIVIDES_LE; DIVIDES_ZERO; modular_cusp_width; MINIMAL_UNIQUE; num_divides;
    DIVIDES_REFL; GROUP_HOMOMORPHISM_CONJUGATION; GROUP_HOMOMORPHISM_POW;
      MODULAR_GROUP_GENERATORS; MODULAR_GROUP_POW_T]);;

let MODULAR_CUSP_WIDTH_POS = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> 1 <= modular_cusp_width G g`,
  MESON_TAC[MODULAR_CUSP_WIDTH_LEMMA]);;

let MODULAR_CUSP_WIDTH_DIVIDES = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g
               (ring_mat2 (&1) n (&0) (&1)) IN G <=>
             &(modular_cusp_width G g) divides n)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_LEMMA]);;

let MODULAR_CUSP_WIDTH_DIVIDES_NUM = prove
 (`!G g n.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        g IN group_carrier modular_group
        ==> (group_conjugation modular_group g
               (ring_mat2 (&1) (&n) (&0) (&1)) IN G <=>
             modular_cusp_width G g divides n)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_DIVIDES; num_divides]);;

let MODULAR_CUSP_WIDTH = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> group_conjugation modular_group g
               (ring_mat2 (&1) (&(modular_cusp_width G g)) (&0) (&1)) IN G`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_DIVIDES_NUM; DIVIDES_REFL]);;

let MODULAR_CUSP_WIDTH_EQ_1 = prove
 (`!G g. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G) /\
         g IN group_carrier modular_group
         ==> (modular_cusp_width G g = 1 <=>
              group_conjugation modular_group g sl2_t IN G)`,
  ASM_SIMP_TAC[sl2_t; MODULAR_CUSP_WIDTH_DIVIDES_NUM; DIVIDES_ONE]);;

let MODULAR_CUSP_WIDTH_ID = prove
 (`!G n. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
         ==> (ring_mat2 (&1) n (&0) (&1) IN G <=>
              &(modular_cusp_width G (group_id modular_group)) divides n)`,
  ASM_SMT_TAC[MODULAR_CUSP_WIDTH_DIVIDES; GROUP_ID; GROUP_CONJUGATION_BY_ID;
    MODULAR_GROUP_TRANSLATION]);;

let MODULAR_CUSP_WIDTH_ID_EQ_1 = prove
 (`!G. G subgroup_of modular_group /\ FINITE(group_cosets modular_group G)
       ==> (modular_cusp_width G (group_id modular_group) = 1 <=>
            sl2_t IN G)`,
  SIMP_TAC[MODULAR_CUSP_WIDTH_EQ_1; GROUP_ID; GROUP_CONJUGATION_BY_ID;
           MODULAR_GROUP_GENERATORS]);;

(* ------------------------------------------------------------------------- *)
(* The general slash. For an integer matrix h of positive determinant and    *)
(* g in the modular group, h g = g' m with g' in the modular group and m     *)
(* upper triangular (HECKE_MATRICES_EXISTS), so the slash by h keeps the     *)
(* conditions at the cusps; and if for every g' in G' there is g in G with   *)
(* h g' = g h, it maps functions invariant under G to functions invariant    *)
(* under G'.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_SLASH_UPPER_TRIANGULAR = prove
 (`!k h g f.
        &0 < ring_matrix_det integer_ring h /\
        g IN group_carrier modular_group
        ==> ?g' a b d.
                g' IN group_carrier modular_group /\ &0 < a /\ &0 < d /\
                !z. z IN upper_halfplane
                    ==> modular_slash k g (modular_slash k h f) z =
                        modular_slash k (ring_mat2 a b (&0) d)
                                        (modular_slash k g' f) z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = num_of_int(ring_matrix_det integer_ring (h:int^2^2))` THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (h:int^2^2) = &n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `ring_matrix_mul integer_ring (h:int^2^2) (g:int^2^2)`]
   HECKE_MATRICES_EXISTS) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN ANTS_TAC THENL
   [UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g':int^2^2`; `m:int^2^2`] THEN
  REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC))) ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`g':int^2^2`; `&a:int`; `&b:int`; `&d:int`] THEN
  ASM_SMT_TAC[MULT_EQ_0; INTEGER_MATRIX_DET_MUL; IN_MODULAR_GROUP; MODULAR_SLASH_MUL]);;

let EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH = prove
 (`!k h f.
        &0 < ring_matrix_det integer_ring h /\
        (!g. g IN group_carrier modular_group
             ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                at_im_posinfinity)
        ==> !g. g IN group_carrier modular_group
                ==> ?B. eventually
                         (\z. norm(modular_slash k g (modular_slash k h f) z)
                              <= B)
                         at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_SLASH_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `modular_slash k g (modular_slash k h f)`;
    `modular_slash k (ring_mat2 a b (&0) d) (modular_slash k g' f)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO];
    ASM_SIMP_TAC[EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR]]);;

let LIM_NULL_MODULAR_SLASH_SLASH = prove
 (`!k h f.
        &0 < ring_matrix_det integer_ring h /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)
        ==> !g. g IN group_carrier modular_group
                ==> (modular_slash k g (modular_slash k h f) --> Cx(&0))
                    at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_SLASH_SLASH_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `modular_slash k (ring_mat2 a b (&0) d) (modular_slash k g' f)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO];
    MP_TAC(ISPECL
     [`k:int`; `a:int`; `b:int`; `d:int`; `modular_slash k g' f`; `Cx(&0)`]
     LIM_MODULAR_SLASH_UPPER_TRIANGULAR) THEN
    ASM_SIMP_TAC[complex_div; COMPLEX_MUL_LZERO]]);;

let MODULAR_SLASH_INVARIANT_SLASH = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g' z. g' IN G' /\ z IN upper_halfplane
                   ==> modular_slash k g' (modular_slash k h f) z =
                       modular_slash k h f z`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; INTEGER_MATRIX_DET_MUL; INT_EQ_MUL_RCANCEL;
    MODULAR_SLASH_MUL; MODULAR_SLASH; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_SLASH_MODULAR_FORMS = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        f IN modular_forms k G
        ==> modular_slash k h f IN modular_forms k G'`,
  ASM_SMT_TAC[IN_MODULAR_FORMS; HOLOMORPHIC_ON_MODULAR_SLASH;
    MODULAR_SLASH_INVARIANT_SLASH; EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH]);;

let MODULAR_SLASH_CUSP_FORMS = prove
 (`!k G G' h f.
        &0 < ring_matrix_det integer_ring h /\
        G' SUBSET group_carrier modular_group /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring h g' =
                      ring_matrix_mul integer_ring g h) /\
        f IN cusp_forms k G
        ==> modular_slash k h f IN cusp_forms k G'`,
  ASM_SMT_TAC[IN_CUSP_FORMS; HOLOMORPHIC_ON_MODULAR_SLASH; MODULAR_SLASH_INVARIANT_SLASH;
    LIM_NULL_MODULAR_SLASH_SLASH]);;

(* ------------------------------------------------------------------------- *)
(* The conditions at the cusps on representatives: it is enough to check     *)
(* them on a set s such that every element of the modular group is g' x h    *)
(* with g' in G, x in s and h in the stabilizer of infinity (h$2$1 = &0).    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_CUSP_REPRESENTATIVES = prove
 (`!k G s f.
        G SUBSET group_carrier modular_group /\
        s SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?g' x h.
                     g' IN G /\ x IN s /\
                     h IN group_carrier modular_group /\ h$2$1 = &0 /\
                     g = group_mul modular_group g'
                          (group_mul modular_group x h))
        ==> (f IN modular_forms k G <=>
             f holomorphic_on upper_halfplane /\
             (!g z. g IN G /\ z IN upper_halfplane
                    ==> modular_slash k g f z = f z) /\
             (!x. x IN s
                  ==> ?B. eventually (\z. norm(modular_slash k x f z) <= B)
                                     at_im_posinfinity))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "*"))) THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPEC `g:int^2^2`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`; `modular_slash k g f`;
    `modular_slash k h (modular_slash k x f)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO;
      MODULAR_SLASH_MUL_MUL_INVARIANT];
    ASM_SMT_TAC[EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN;
      IN_MODULAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Expansions at the cusps. If g T^n g^-1 is in G, then modular_slash k g f  *)
(* has the period n for f invariant under G, and for a form f it is the sum  *)
(* of a series in nome (&n); in particular for n the width of the cusp.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_PERIODIC = prove
 (`!k G f g n z.
        G SUBSET group_carrier modular_group /\
        (!g' w. g' IN G /\ w IN upper_halfplane
                ==> modular_slash k g' f w = f w) /\
        g IN group_carrier modular_group /\
        group_conjugation modular_group g (ring_mat2 (&1) n (&0) (&1)) IN G /\
        z IN upper_halfplane
        ==> modular_slash k g f (z + Cx(real_of_int n)) =
            modular_slash k g f z`,
  ASM_SMT_TAC[MODULAR_SLASH_TRANSLATION; MODULAR_SLASH_MUL_MODULAR;
    MODULAR_GROUP_TRANSLATION; MODULAR_SLASH_RIGHT_COSET; IN_RIGHT_COSET; GROUP_MUL;
    group_conjugation; GROUP_MUL_ASSOC; GROUP_INV]);;

let MODULAR_FORMS_QSERIES_PERIOD = prove
 (`!k G f g n.
        G SUBSET group_carrier modular_group /\ f IN modular_forms k G /\
        g IN group_carrier modular_group /\ ~(n = 0) /\
        group_conjugation modular_group g
          (ring_mat2 (&1) (&n) (&0) (&1)) IN G
        ==> !z. z IN upper_halfplane
                ==> ((\i. qcoefficient (&n) (modular_slash k g f) i *
                          nome (&n) z pow i)
                     sums modular_slash k g f z) (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN
  ASM_SMT_TAC[upper_halfplane; IN_UPPER_HALFPLANE;
    HOLOMORPHIC_ON_MODULAR_SLASH; IN_MODULAR_GROUP; MODULAR_SLASH_PERIODIC;
    int_of_num_th]);;

let MODULAR_FORMS_QSERIES_CUSP = prove
 (`!k G f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\ g IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&(modular_cusp_width G g))
                                       (modular_slash k g f) n *
                          nome (&(modular_cusp_width G g)) z pow n)
                     sums modular_slash k g f z) (from 0)`,
  ASM_SMT_TAC[MODULAR_FORMS_QSERIES_PERIOD; SUBGROUP_OF_IMP_SUBSET; MODULAR_CUSP_WIDTH;
    MODULAR_CUSP_WIDTH_POS]);;

let MODULAR_FORMS_QSERIES_WIDTH = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ f IN modular_forms k G
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient
                           (&(modular_cusp_width G (group_id modular_group)))
                           f n *
                          nome
                           (&(modular_cusp_width G (group_id modular_group)))
                           z pow n)
                     sums f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `f:complex->complex`;
    `group_id modular_group`] MODULAR_FORMS_QSERIES_CUSP) THEN
  ASM_SIMP_TAC[GROUP_ID; MODULAR_GROUP_ID; MODULAR_SLASH_ID]);;

(* ------------------------------------------------------------------------- *)
(* The norm. Let G' SUBSET G be subgroups of the modular group and r a       *)
(* finite set of representatives of the cosets G' x in G. The slash by an    *)
(* element of G permutes the functions modular_slash k x f, x in r, for f    *)
(* invariant under G'; so their product (the norm) is invariant under G.     *)
(* MODULAR_FORMS_NORM is the case where G is the modular group.              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_COSET_PERMUTES = prove
 (`!k G G' r f g.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        (!g' z. g' IN G' /\ z IN upper_halfplane
                ==> modular_slash k g' f z = f z) /\
        g IN G
        ==> ?p. p permutes r /\
                !x z. x IN r /\ z IN upper_halfplane
                      ==> modular_slash k g (modular_slash k x f) z =
                          modular_slash k (p x) f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (G:int^2^2->bool)`;
    `G':int^2^2->bool`; `r:int^2^2->bool`; `g:int^2^2`]
   RIGHT_COSET_REPRESENTATIVES_PERMUTES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
               RIGHT_COSET_SUBGROUP_GENERATED;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:int^2^2->int^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `G SUBSET group_carrier modular_group /\
    G' SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\
    g IN group_carrier modular_group /\
    (p:int^2^2->int^2^2) x IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL_MODULAR] THEN
  MATCH_MP_TAC MODULAR_SLASH_RIGHT_COSET THEN
  EXISTS_TAC `G':int^2^2->bool` THEN ASM_SIMP_TAC[]);;

let MODULAR_FORMS_NORM_GEN = prove
 (`!k G G' r f.
        G subgroup_of modular_group /\ G' subgroup_of modular_group /\
        G' SUBSET G /\ FINITE r /\ r SUBSET G /\
        (!g. g IN G
             ==> ?!x. x IN r /\ g IN right_coset modular_group G' x) /\
        f IN modular_forms k G'
        ==> (\z. cproduct r (\x. modular_slash k x f z)) IN
            modular_forms (k * &(CARD r)) G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN r ==> &0 < ring_matrix_det integer_ring x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (k * &(CARD r)) g
                (\z. cproduct r (\x. modular_slash k x f z)) z =
              cproduct r (\x. modular_slash k g (modular_slash k x f) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `g:int^2^2`; `\x:int^2^2. modular_slash k x f`;
      `r:int^2^2->bool`; `z:complex`] MODULAR_SLASH_CPRODUCT) THEN
    ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_CPRODUCT; ETA_AX; HOLOMORPHIC_ON_MODULAR_SLASH];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC_ALL MODULAR_SLASH_COSET_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `cproduct r ((\x. modular_slash k x f z) o (p:int^2^2->int^2^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[o_THM];
      REWRITE_TAC[cproduct] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        (MATCH_MP ITERATE_PERMUTE MONOIDAL_COMPLEX_MUL)) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`;
      `modular_slash (k * &(CARD(r:int^2^2->bool))) g
        (\z. cproduct r (\x. modular_slash k x f z))`;
      `\z. cproduct r (\x. modular_slash k g (modular_slash k x f) z)`]
     EVENTUALLY_BOUNDED_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[EVENTUALLY_BOUNDED_CPRODUCT; EVENTUALLY_BOUNDED_MODULAR_SLASH_SLASH]]);;

let MODULAR_FORMS_NORM = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN modular_forms k G
        ==> (\z. cproduct r (\x. modular_slash k x f z)) IN
            modular_forms (k * &(CARD r)) (group_carrier modular_group)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_NORM_GEN THEN
  EXISTS_TAC `G:int^2^2->bool` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The norm vanishes on the upper half-plane only if f does (for any finite  *)
(* set r of elements of the modular group that is not empty).                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CPRODUCT_EQ_0 = prove
 (`!k r f.
        FINITE r /\ ~(r = {}) /\ r SUBSET group_carrier modular_group /\
        f holomorphic_on upper_halfplane
        ==> ((!z. z IN upper_halfplane
                  ==> cproduct r (\x. modular_slash k x f z) = Cx(&0)) <=>
             (!z. z IN upper_halfplane ==> f z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`\x:int^2^2. modular_slash k x f`; `upper_halfplane`;
      `r:int^2^2->bool`] HOLOMORPHIC_FUNCTION_ENTIRE_PRODUCT) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[HOLOMORPHIC_ON_MODULAR_SLASH; IN_MODULAR_GROUP];
      ASM_SMT_TAC[MODULAR_SLASH_EQ_0]];
    ASM_SMT_TAC[CPRODUCT_EQ_0; modular_slash; complex_div; COMPLEX_ENTIRE;
      FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Forms of weight 0 are constant, by the same statement for the norm,       *)
(* which is a form of level one: the norm of f - f(i) is constant and        *)
(* vanishes at i.                                                            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_WEIGHT_ZERO_GEN = prove
 (`!G f. G subgroup_of modular_group /\
         FINITE(group_cosets modular_group G)
         ==> (f IN modular_forms (&0) G <=>
              ?c. !z. z IN upper_halfplane ==> f z = c)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[MODULAR_FORMS_EQ; MODULAR_FORMS_CONST; SUBGROUP_OF_IMP_SUBSET]] THEN
  DISCH_TAC THEN EXISTS_TAC `(f:complex->complex) ii` THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  ABBREV_TAC `f' = \z. (f:complex->complex) z - f ii` THEN
  SUBGOAL_THEN `!z. (f:complex->complex) z - f ii = f' z`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "f'" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `f' IN modular_forms (&0) G` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_SUB; MODULAR_FORMS_CONST];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MODULAR_COSET_REPRESENTATIVES_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2->bool`; `x0:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0:int`; `r:int^2^2->bool`; `f':complex->complex`]
    MODULAR_SLASH_CPRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL
   [`&0:int`; `G:int^2^2->bool`; `r:int^2^2->bool`; `f':complex->complex`]
   MODULAR_FORMS_NORM) THEN
  ASM_SMT_TAC[MODULAR_FORMS_WEIGHT_ZERO; II_IN_UPPER_HALFPLANE;
    CPRODUCT_EQ_0; IN_MODULAR_FORMS; COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound. Let w be the width at the identity. The matrices T^j,    *)
(* j < w, lie in w different cosets, and the corresponding factors of the    *)
(* norm are the translates f(z + j); so if the expansion of f in nome (&w)   *)
(* starts at the index m, the norm divided by nome (&1) z pow m is bounded   *)
(* at +i oo, and its expansion starts at m as well. The bound of level one   *)
(* for the norm gives the bound for f.                                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_NORM_ORDER = prove
 (`!k G r f m.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        f IN modular_forms k G /\
        (!n. n < m
             ==> qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f n =
                 Cx(&0))
        ==> ?B. eventually
                 (\z. norm(cproduct r (\x. modular_slash k x f z) /
                           nome (&1) z pow m) <= B)
                 at_im_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w = modular_cusp_width G (group_id modular_group)` THEN
  SUBGOAL_THEN `~(w = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_CUSP_WIDTH_POS; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(r:int^2^2->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RIGHT_COSET_REPRESENTATIVES_CARD];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  SUBGOAL_THEN
   `!j. ?B. eventually
             (\z. norm(f(z + Cx(&j)) / nome (&w) z pow m) <= B)
             at_im_posinfinity`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `?B. eventually (\z. norm(f z / nome (&w) z pow m) <= B)
                     at_im_posinfinity`
    (X_CHOOSE_TAC `B:real`) THENL
     [MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
      MAP_EVERY EXISTS_TAC
       [`&w:real`; `\i. qcoefficient (&w) (f:complex->complex) (i + m)`;
        `&0`] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
      MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[MODULAR_FORMS_QSERIES_WIDTH];
      ALL_TAC] THEN
    EXISTS_TAC `B * norm(nome (&w) (Cx(&j)) pow m)` THEN
    MP_TAC(ISPECL
     [`\z. norm((f:complex->complex) z / nome (&w) z pow m) <= B`;
      `&1`; `Cx(&j)`] EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
    ASM_REWRITE_TAC[REAL_LT_01; COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[NOME_ADD; COMPLEX_POW_MUL; complex_div; COMPLEX_INV_MUL;
                COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; COMPLEX_NORM_NZ;
      COMPLEX_POW_EQ_0; NOME_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. !j. p j IN r /\
            ring_mat2 (&1) (&j) (&0) (&1) IN right_coset modular_group G (p j)`
  (X_CHOOSE_TAC `p:num->int^2^2`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < w /\ j < w /\ (p:num->int^2^2) i = p j ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `&i - &j:int`] MODULAR_CUSP_WIDTH_ID) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[INT_DIVIDES_LE]] THEN
    MP_TAC(SPECL [`&i:int`; `&j:int`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV
       GROUP_HOMOMORPHISM_MODULAR_TRANSLATION)) THEN
    ASM_SMT_TAC[INTEGER_GROUP; group_div; INT_SUB; RIGHT_COSET_EQ;
      MODULAR_GROUP_TRANSLATION; IN_RIGHT_COSET_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `u = IMAGE (p:num->int^2^2) {j | j < w}` THEN
  SUBGOAL_THEN `FINITE(u:int^2^2->bool) /\ u SUBSET r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET;
      FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\z. cproduct r (\x. modular_slash k x f z) / nome (&1) z pow m`;
    `\z. cproduct {j | j < w} (\j. f(z + Cx(&j)) / nome (&w) z pow m) *
         cproduct (r DIFF u) (\x. modular_slash k x f z)`]
   EVENTUALLY_BOUNDED_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC EVENTUALLY_BOUNDED_CPRODUCT THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_DIFF] THEN
    ASM_SMT_TAC[]] THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cproduct r (\x. modular_slash k x f z) =
    cproduct {j | j < w} (\j. f(z + Cx(&j))) *
    cproduct (r DIFF u) (\x. modular_slash k x f z)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `r = (u:int^2^2->bool) UNION (r DIFF u)` (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_UNION o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "u" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o lhand o snd) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN ASM_SMT_TAC[MODULAR_SLASH_RIGHT_COSET;
      SUBGROUP_OF_IMP_SUBSET; MODULAR_SLASH_TRANSLATION];
    ALL_TAC] THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[CPRODUCT_MUL; FINITE_NUMSEG_LT; CPRODUCT_CONST; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[COMPLEX_POW_INV; COMPLEX_POW_POW; NOME_POW_NUM; COMPLEX_MUL_AC]);;

let MODULAR_FORMS_STURM_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient
                  (&(modular_cusp_width G (group_id modular_group))) f n =
                 Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_COSET_REPRESENTATIVES_LEMMA) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int^2^2->bool`; `x0:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_SLASH_CPRODUCT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_FORMS];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ABBREV_TAC `m = CARD(group_cosets modular_group (G:int^2^2->bool))` THEN
  ABBREV_TAC `N = \z. cproduct r (\x. modular_slash k x f z)` THEN
  SUBGOAL_THEN
   `N IN modular_forms (k * &m) (group_carrier modular_group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. cproduct r (\x. modular_slash k x f z) = (N:complex->complex) z`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "N" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_STURM THEN
  EXISTS_TAC `k * &m:int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `N:complex->complex`; `qcoefficient (&1) N`; `&0`; `n + 1`]
   QSERIES_BOUNDED_DIV_NOME_POW) THEN
  REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORMS_QSERIES; MODULAR_GROUP_GENERATORS];
    EXPAND_TAC "N" THEN
    ASM_SMT_TAC[MODULAR_FORMS_NORM_ORDER]]);;

let MODULAR_FORMS_STURM = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN modular_forms k G /\
        (!n. &12 * &n <= k * &(CARD(group_cosets modular_group G))
             ==> qcoefficient (&1) f n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  ASM_SMT_TAC[MODULAR_FORMS_STURM_GEN; MODULAR_CUSP_WIDTH_ID_EQ_1]);;
