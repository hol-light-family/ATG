(* ========================================================================= *)
(* The arithmetic embeddings (branches) of a number field K into C_p, an     *)
(* integral basis indexed by them, the discriminant as the square of their   *)
(* determinant, the unramified separation of branches, the ring              *)
(* R = A_inf tensor O_K with its evaluations at every shift and branch, the  *)
(* norm formula, the element xi s and its divisibility, the unit criterion   *)
(* and the determinant bound.                                                *)
(*                                                                           *)
(*   beal_jets_fontaine_restriction f g  the branch g as a map on O_K with   *)
(*                                       values in C_p                       *)
(*   beal_jets_fontaine_arith_basis k    an integral basis indexed by the    *)
(*                                       branches                            *)
(*   beal_jets_fontaine_r k p f          the ring R                          *)
(*   beal_jets_fontaine_incl k p f       incl: the homomorphism A_inf -> R   *)
(*   beal_jets_fontaine_const k p f      const: the homomorphism O_K -> R    *)
(*   beal_jets_fontaine_pair k p f b fa g                                    *)
(*                                       pair fa g: the homomorphism R -> b  *)
(*                                       that is fa on A_inf and g on O_K    *)
(*   beal_jets_fontaine_ev k p f s g     ev s g: the evaluation at the shift *)
(*                                       s and the branch g                  *)
(*   beal_jets_fontaine_basis k p f      the base change of the integral     *)
(*                                       basis, a basis of R over A_inf      *)
(*   beal_jets_fontaine_xi k p f s       xi s: incl of pbeal_xi p f s        *)
(* Theorems (prefix BEAL_JETS_FONTAINE_):                                    *)
(*   _BRANCH_ALGEBRAIC, _RESTRICTION                                         *)
(*                        typing of a branch                                 *)
(*   _BRANCH_NORM         f (g x) <= &1 for x in O_K                         *)
(*   _BRANCH_EXT          branches that agree on O_K are equal               *)
(*   _ARITH_BASIS         the existence theorem of the integral basis        *)
(*   _BRANCH_DET          the square of the determinant of the branches at   *)
(*                        the integral basis is the discriminant             *)
(*   _DISCR_NORM          the norm of an integer of C_p is f at the integer  *)
(*   _UNRAM_EXT           the unramified separation: g = h if f of the       *)
(*                        discriminant is 1 and f (g x - h x) < &1 on O_K    *)
(*   _INCL, _CONST, _PAIR, _EV, _BASIS, _XI                                  *)
(*                        typing of the definitions                          *)
(*   _PAIR_INCL, _PAIR_CONST, _PAIR_EXT                                      *)
(*                        pair fa g at incl x and at const x; homomorphisms  *)
(*                        of R that agree at these elements are equal        *)
(*   _EV_CLAUSES          the clauses of ev s g as a ring homomorphism       *)
(*   _EV_INCL, _EV_CONST  ev s g at incl x and at const x                    *)
(*   _NORM_EV_LE          the norm of ev s g x is at most 1                  *)
(*   _NORM_EV_LE_OF_DVD   if x divides y, the norm of ev s g y is at most    *)
(*                        that of ev s g x                                   *)
(*   _SPLIT               the evaluations at the shift s split R over        *)
(*                        pbeal_theta s                                      *)
(*   _NORM_PROD_EV        the norm formula: the product of the norms of      *)
(*                        ev s g x over the branches g is the norm of        *)
(*                        pbeal_theta s at the norm of x over A_inf          *)
(*   _NORM_EV_XI_SUCC     ev (s + 1) g (xi s) has the norm of p              *)
(*   _XI_DVD              xi s divides x if ev s g x = 0 for all branches g  *)
(*   _XI_REGULAR          xi s is regular                                    *)
(*   _UNIT_OF_PROD        the unit criterion: x is a unit if the product of  *)
(*                        the norms of ev s g x is at least 1                *)
(*   _KERNEL_PROD_BOUND   if ev s g x = 0 for one branch g, the product of   *)
(*                        the norms of ev (s + 1) h x is at most the norm    *)
(*                        of p                                               *)
(*   _EV_DET_BOUND        the determinant bound: the square of the norm of   *)
(*                        the determinant of ev s g (x h) is at most f of    *)
(*                        the discriminant                                   *)
(*                                                                           *)
(* Encoding (see also the header of Beal/beal_jets_prism.ml).                *)
(* - The prime p comes with f, the absolute value above p: the pair p f      *)
(*   with beal_pabs p f (Beal/beal_jets_fontaine_base.ml). A_inf (also       *)
(*   written A) is pbeal_ainf p f.                                           *)
(* - K is k:K ring with number_field k; a branch is a complex embedding g of *)
(*   k, g IN complex_embeddings k (no constant), and stands for              *)
(*   pbeal_cemb f o g: its value at x, as an element of C_p, is              *)
(*   pbeal_cemb f (g x). The norm of an expression in values of branches is  *)
(*   f of the complex expression (BEAL_JETS_FONTAINE_BRANCH_NORM:            *)
(*   f (g x) <= &1; BEAL_JETS_FONTAINE_UNRAM_EXT: f (g x - h x) < &1); the   *)
(*   norm of the discriminant in C_p is                                      *)
(*   f (Cx (real_of_int (number_field_discriminant k)))                      *)
(*   (BEAL_JETS_FONTAINE_DISCR_NORM is the bridge to the norm of the cast in *)
(*   pbeal_cp f).                                                            *)
(* - R = A tensor_Z O_K is the ring beal_jets_over k (pbeal_ainf p f) of     *)
(*   Beal/beal_jets_over.ml (defined by tensor_ring), with                   *)
(*   incl = beal_jets_over_l, const = beal_jets_over_r, pair =               *)
(*   beal_jets_over_lift; so the coordinate calculus of that file applies.   *)
(*   The target ring of pair is an argument b:B ring.                        *)
(* - Bases: a basis of O_K over the integers and a basis of R over A,        *)
(*   indexed by the branches, are families indexed by the SET                *)
(*   complex_embeddings k with beal_tensor_norm_basis                        *)
(*   (Beal/beal_lib_tensor_norm.ml). beal_jets_fontaine_arith_basis k is     *)
(*   chosen by @; BEAL_JETS_FONTAINE_ARITH_BASIS is its existence theorem.   *)
(*   Matrices indexed by branches are functions on complex_embeddings k with *)
(*   ring_det (Library/ring_det.ml).                                         *)
(* - Splitting: the predicate beal_tensor_norm_split of                      *)
(*   Beal/beal_lib_tensor_norm.ml (points = ring homomorphisms above         *)
(*   pbeal_theta s; splitting = the determinant of their values on a basis   *)
(*   is a unit). The point of the shift s and the branch g is the evaluation *)
(*   beal_jets_fontaine_ev k p f s g, with BEAL_JETS_FONTAINE_EV and         *)
(*   _EV_INCL. The norm of x over A is                                       *)
(*   algebra_norm (pbeal_ainf p f,R) incl x (Library/ring_det.ml).           *)
(* - Finite products of reals over the branches are product                  *)
(*   (complex_embeddings k).                                                 *)
(* - The statements about pair, incl, const have no hypothesis on k; those   *)
(*   about ev keep number_field k (the values of a branch on O_k must be     *)
(*   algebraic numbers for pbeal_cemb f).                                    *)
(* - BEAL_JETS_FONTAINE_BRANCH_EXT and _UNRAM_EXT conclude g = h for         *)
(*   elements of complex_embeddings k (functions that are ARB outside the    *)
(*   carrier).                                                               *)
(* - Typing hypotheses are explicit (x IN ring_carrier ...).                 *)
(* Inputs: Beal/beal_jets_fontaine_base.ml (it loads                         *)
(* Beal/beal_lib_fontaine.ml, the theorems BEAL_FONT_...);                   *)
(* Beal/beal_lib_tensor_norm.ml (it loads Beal/beal_jets_over.ml).           *)
(* Proofs. BEAL_JETS_FONTAINE_BRANCH_NORM goes through the absolute value    *)
(* x |-> f (g x) of k (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS);      *)
(* BEAL_JETS_FONTAINE_BRANCH_EXT through a denominator                       *)
(* (RING_OF_INTEGERS_DENOMINATOR); BEAL_JETS_FONTAINE_UNRAM_EXT by           *)
(* BEAL_TENSOR_NORM_DET_CONGRUENT_ROWS in O_C modulo its maximal ideal;      *)
(* BEAL_JETS_FONTAINE_NORM_EV_LE by the basis of R over A and the            *)
(* ultrametric bound of a sum.                                               *)
(* Lemmas (prefix BEAL_JETS_PRISM_TENSOR_): _BRANCH (a branch is an          *)
(* injective homomorphism k -> C, a homomorphism k -> algebraic_numbers and  *)
(* O_k -> algebraic_numbers), _BRANCH_ABV, _BRANCH_VALUE, _ARITH_BASIS_IN,   *)
(* _DET_CEMB (determinants of algebraic matrices and the embedding into C_p, *)
(* any index set), _OC_IDEAL (the open unit ball is an ideal of O_C),        *)
(* _INCL_IN, _BASIS_EXPLICIT, _CONST_BASIS_IN, _REPR_EXPLICIT, _EV_EXPAND    *)
(* (the evaluation of a combination of the basis), _BASIS_IN, _REPR,         *)
(* _EV_BASIS_DET, _NORM_PRODUCT (the norm of a finite product in C_p).       *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 54 of the 58 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_fontaine_base.ml";;
needs "Beal/beal_lib_tensor_norm.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic embeddings.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The values of a branch are algebraic numbers *)
let BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC = prove
 (`!(k:K ring) (g:K->complex) x.
        number_field k /\ g IN complex_embeddings k /\ x IN ring_carrier k
        ==> g x IN ring_carrier algebraic_numbers`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_monomorphism (k:K ring,complex_ring) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (subfield_generated (k:K ring) {},
                      subfield_generated complex_ring {}) g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:K->complex`; `subfield_generated (k:K ring) {}`;
                   `complex_ring`] RING_ISOMORPHISM_ONTO_IMAGE) THEN
    MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `g:K->complex`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[ring_image] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ALGEBRAIC_NUMBERS] THEN
  MP_TAC(ISPECL
   [`g:K->complex`; `I:complex->complex`; `subfield_generated (k:K ring) {}`;
    `subfield_generated complex_ring {}`; `complex_ring`;
    `(g:K->complex) x`] ALGEBRAIC_OVER_ISOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`I:K->K`; `g:K->complex`; `subfield_generated (k:K ring) {}`;
    `k:K ring`; `complex_ring`; `x:K`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC NUMBER_FIELD_ALGEBRAIC THEN
  ASM_REWRITE_TAC[]);;

(* What a branch is as a map: an injective ring homomorphism k -> C with     *)
(* algebraic values                                                          *)
let BEAL_JETS_PRISM_TENSOR_BRANCH = prove
 (`!(k:K ring) (g:K->complex).
        number_field k /\ g IN complex_embeddings k
        ==> ring_homomorphism (k,complex_ring) g /\
            ring_monomorphism (k,complex_ring) g /\
            ring_homomorphism (k,algebraic_numbers) g /\
            ring_homomorphism (ring_of_integers k,algebraic_numbers) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,complex_ring) g` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING];
    REWRITE_TAC[algebraic_numbers] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM IN_ALGEBRAIC_NUMBERS] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_of_integers] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]]);;

(* A branch composed with the absolute value above p is a nonarchimedean     *)
(* absolute value of k                                                       *)
let BEAL_JETS_PRISM_TENSOR_BRANCH_ABV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> nonarchimedean_absolute_value k (\x. f (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `g:K->complex`] BEAL_JETS_PRISM_TENSOR_BRANCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier k ==> g x IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pabs]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[CONJUNCT2 ALGEBRAIC_NUMBERS] o
    GEN_REWRITE_RULE I [NONARCHIMEDEAN_ABSOLUTE_VALUE]) THEN
  MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `g:K->complex`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `g:K->complex`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `g:K->complex`; `x:K`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let BEAL_JETS_FONTAINE_BRANCH_NORM = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> f (g x) <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `\x:K. (f:complex->real) (g x)`; `x:K`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_TENSOR_BRANCH_ABV THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]);;

(* The restriction: the branch as a map on O_K with values in C_p *)
let beal_jets_fontaine_restriction = new_definition
 `beal_jets_fontaine_restriction (f:complex->real) (g:K->complex) =
    \x. pbeal_cemb f (g x)`;;

(* The restriction is a ring homomorphism O_K -> C_p *)
let BEAL_JETS_FONTAINE_RESTRICTION = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ring_homomorphism (ring_of_integers k,pbeal_cp f)
                              (beal_jets_fontaine_restriction f g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_fontaine_restriction f (g:K->complex) = pbeal_cemb f o g`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_jets_fontaine_restriction; FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `algebraic_numbers` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_TENSOR_BRANCH];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
    ASM_MESON_TAC[PBEAL_M4_CP]]);;

let BEAL_JETS_FONTAINE_BRANCH_EXT = prove
 (`!(k:K ring) (g:K->complex) (h:K->complex).
        number_field k /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        (!x. x IN ring_carrier (ring_of_integers k) ==> g x = h x)
        ==> g = h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `g:K->complex`] BEAL_JETS_PRISM_TENSOR_BRANCH) THEN
  MP_TAC(ISPECL [`k:K ring`; `h:K->complex`] BEAL_JETS_PRISM_TENSOR_BRANCH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
  ASM_CASES_TAC `(x:K) IN ring_carrier k` THENL
   [ALL_TAC;
    UNDISCH_TAC `(g:K->complex) IN complex_embeddings k` THEN
    UNDISCH_TAC `(h:K->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    ASM_MESON_TAC[]] THEN
  (* x has a denominator in O_k *)
  MP_TAC(ISPECL [`k:K ring`; `x:K`] RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(CONJ (SPEC `b:K` th) (SPEC `ring_mul k (b:K) x` th))) THEN
  MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `h:K->complex`; `b:K`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[ISPECL [`k:K ring`; `complex_ring`] RING_HOMOMORPHISM_MUL;
               COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_FIELD);;

(* An integral basis indexed by the branches *)
let beal_jets_fontaine_arith_basis = new_definition
 `beal_jets_fontaine_arith_basis (k:K ring) =
    @w. beal_tensor_norm_basis (integer_ring,ring_of_integers k)
          (ring_of_int k) (complex_embeddings k) w`;;

(* The existence theorem of the choice *)
let BEAL_JETS_FONTAINE_ARITH_BASIS = prove
 (`!(k:K ring).
        number_field k
        ==> beal_tensor_norm_basis (integer_ring,ring_of_integers k)
              (ring_of_int k) (complex_embeddings k)
              (beal_jets_fontaine_arith_basis k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_fontaine_arith_basis] THEN
  CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC BEAL_TENSOR_NORM_INTEGRAL_BASIS THEN ASM_REWRITE_TAC[]);;

(* The elements of the integral basis are integers of k *)
let BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN = prove
 (`!(k:K ring) (h:K->complex).
        number_field k /\ h IN complex_embeddings k
        ==> beal_jets_fontaine_arith_basis k h IN
            ring_carrier (ring_of_integers k) /\
            beal_jets_fontaine_arith_basis k h IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_FONTAINE_ARITH_BASIS) THEN
    REWRITE_TAC[beal_tensor_norm_basis] THEN ASM_SMT_TAC[];
    MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]]);;

(* The determinant of a matrix of algebraic numbers and the embedding into   *)
(* C_p (for any index set)                                                   *)
let BEAL_JETS_PRISM_TENSOR_DET_CEMB = prove
 (`!(p:num) (f:complex->real) (s:X->bool) (U:X->X->complex).
        prime p /\ pbeal_pabs p f /\ FINITE s /\
        (!i l. i IN s /\ l IN s ==> U i l IN ring_carrier algebraic_numbers)
        ==> ring_det complex_ring s U IN ring_carrier algebraic_numbers /\
            ring_det (pbeal_cp f) s (\i l. pbeal_cemb f (U i l)) =
            pbeal_cemb f (ring_det complex_ring s U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_det complex_ring s (U:X->X->complex) =
    ring_det algebraic_numbers s U`
  SUBST1_TAC THENL
   [REWRITE_TAC[algebraic_numbers] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_DET_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_SUBFIELD_OF; SUBFIELD_IMP_SUBRING_OF] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM IN_ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  REWRITE_TAC[RING_DET] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_DET_HOMOMORPHISM THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[PBEAL_M4_CP]);;

let BEAL_JETS_FONTAINE_BRANCH_DET = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k /\ beal_pabs p f
        ==> ring_pow (pbeal_cp f)
              (ring_det (pbeal_cp f) (complex_embeddings k)
                 (\g h. pbeal_cemb f
                          (g (beal_jets_fontaine_arith_basis k h))))
              2 =
            ring_of_int (pbeal_cp f) (number_field_discriminant k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL
   [`p:num`; `f:complex->real`; `complex_embeddings (k:K ring)`;
    `\(g:K->complex) (h:K->complex).
        g (beal_jets_fontaine_arith_basis k h)`]
   BEAL_JETS_PRISM_TENSOR_DET_CEMB) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC THEN
    EXISTS_TAC `k:K ring` THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`;
    `ring_det complex_ring (complex_embeddings (k:K ring))
       (\g h. g (beal_jets_fontaine_arith_basis k h))`; `2`]
   PBEAL_M4_CP_CEMB_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_jets_fontaine_arith_basis (k:K ring)`]
    BEAL_TENSOR_NORM_DISCR) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ARITH_BASIS] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC PBEAL_M4_CP_CEMB_INT THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[]);;

(* The norm of an integer of C_p is f at the integer (the norm of the        *)
(* discriminant in C_p in the statements of this file)                       *)
let BEAL_JETS_FONTAINE_DISCR_NORM = prove
 (`!(p:num) (f:complex->real) (n:int).
        beal_pabs p f
        ==> pbeal_cnorm f (ring_of_int (pbeal_cp f) n) =
            f (Cx (real_of_int n))`,
  REWRITE_TAC[BEAL_PABS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `n:int`] PBEAL_M4_CP_CEMB_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(el 9 (CONJUNCTS th))) THEN
  REWRITE_TAC[PBEAL_M3_ALG_INT]);;

(* The open unit ball is an ideal of O_C (its maximal ideal) *)
let BEAL_JETS_PRISM_TENSOR_OC_IDEAL = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f
        ==> ring_ideal (beal_font_oc f)
              {x | x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x < &1}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_FONT_OC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; REAL_LT_01; REAL_LT_IMP_LE] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND_LT THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `a * b <= &1 * b /\ b < &1 ==> a * b < &1`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

(* The value of a branch at an integer of k, in C_p *)
let BEAL_JETS_PRISM_TENSOR_BRANCH_VALUE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> g x IN ring_carrier algebraic_numbers /\
            pbeal_cemb f (g x) IN ring_carrier (pbeal_cp f) /\
            pbeal_cnorm f (pbeal_cemb f (g x)) = f (g x) /\
            pbeal_cnorm f (pbeal_cemb f (g x)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  SUBGOAL_THEN `(g:K->complex) x IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `(g:K->complex) x`]
    PBEAL_M4_CP_CEMB_NORM) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `(g:K->complex) x`]
    PBEAL_M4_CP_CEMB_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_NORM THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`] THEN ASM_REWRITE_TAC[]);;

let BEAL_JETS_FONTAINE_UNRAM_EXT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) (h:K->complex).
        number_field k /\ beal_pabs p f /\
        f (Cx (real_of_int (number_field_discriminant k))) = &1 /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        (!x. x IN ring_carrier (ring_of_integers k) ==> f (g x - h x) < &1)
        ==> g = h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_CASES_TAC `(g:K->complex) = h` THEN ASM_REWRITE_TAC[] THEN
  (* the matrix of the branches at the integral basis, in O_C *)
  ABBREV_TAC
   `M = \(g:K->complex) (h:K->complex).
           pbeal_cemb f (g (beal_jets_fontaine_arith_basis (k:K ring) h))` THEN
  SUBGOAL_THEN
   `!(i:K->complex) (j:K->complex).
        i IN complex_embeddings k /\ j IN complex_embeddings k
        ==> (M i j:cp) IN ring_carrier (beal_font_oc f)`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_FONT_OC th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `i:K->complex`;
                   `beal_jets_fontaine_arith_basis (k:K ring) j`]
      BEAL_JETS_PRISM_TENSOR_BRANCH_VALUE) THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN];
    ALL_TAC] THEN
  (* two rows congruent modulo the maximal ideal: the determinant is in it *)
  SUBGOAL_THEN
   `ring_det (beal_font_oc f) (complex_embeddings (k:K ring))
             (M:(K->complex)->(K->complex)->cp) IN
    {x | x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x < &1}`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_TENSOR_NORM_DET_CONGRUENT_ROWS THEN
    MAP_EVERY EXISTS_TAC [`g:K->complex`; `h:K->complex`] THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; BEAL_JETS_PRISM_TENSOR_OC_IDEAL] THEN
    X_GEN_TAC `j:K->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[ring_sub; MATCH_MP BEAL_FONT_OC th]) THEN
    REWRITE_TAC[GSYM ring_sub] THEN EXPAND_TAC "M" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                   `beal_jets_fontaine_arith_basis (k:K ring) j`]
        BEAL_JETS_PRISM_TENSOR_BRANCH_VALUE) THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `h:K->complex`;
                   `beal_jets_fontaine_arith_basis (k:K ring) j`]
        BEAL_JETS_PRISM_TENSOR_BRANCH_VALUE) THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    ASM_SIMP_TAC[GSYM PBEAL_M4_CP_CEMB_SUB; PBEAL_M4_CP_CEMB_NORM;
                 PBEAL_M4_CP_CEMB_IN; ALGEBRAIC_NUMBERS_CLOSED;
                 BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN];
    ALL_TAC] THEN
  (* but its square has the norm of the discriminant, which is 1 *)
  MP_TAC(ISPECL
   [`beal_font_oc f`; `pbeal_cp f`; `\x:cp. x`;
    `complex_embeddings (k:K ring)`; `M:(K->complex)->(K->complex)->cp`]
   RING_DET_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; ETA_AX] THEN ANTS_TAC THENL
   [REWRITE_TAC[beal_font_oc; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`]
    BEAL_JETS_FONTAINE_BRANCH_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `pbeal_cnorm f`) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DISCR_NORM; PBEAL_M4_CP_NORM_POW; RING_DET] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`2`; `pbeal_cnorm f (ring_det (pbeal_cp f) (complex_embeddings (k:K ring))
                           (M:(K->complex)->(K->complex)->cp))`]
   REAL_POW_1_LT) THEN
  ASM_REWRITE_TAC[ARITH_EQ; REAL_LT_REFL] THEN
  MATCH_MP_TAC PBEAL_M4_CP_NORM_POS THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[RING_DET]);;

(* ------------------------------------------------------------------------- *)
(* Tensor extension.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The ring R = A tensor_Z O_K *)
let beal_jets_fontaine_r = new_definition
 `beal_jets_fontaine_r (k:K ring) (p:num) (f:complex->real) =
    beal_jets_over k (pbeal_ainf p f)`;;

(* incl: the homomorphism A -> R *)
let beal_jets_fontaine_incl = new_definition
 `beal_jets_fontaine_incl (k:K ring) (p:num) (f:complex->real) =
    beal_jets_over_l k (pbeal_ainf p f)`;;

(* const: the homomorphism O_K -> R *)
let beal_jets_fontaine_const = new_definition
 `beal_jets_fontaine_const (k:K ring) (p:num) (f:complex->real) =
    beal_jets_over_r k (pbeal_ainf p f)`;;

(* pair fa g: the homomorphism R -> b (the target ring b is an argument) *)
let beal_jets_fontaine_pair = new_definition
 `beal_jets_fontaine_pair (k:K ring) (p:num) (f:complex->real) (b:B ring)
                          (fa:(int->cp)->B) (g:K->B) =
    beal_jets_over_lift k (pbeal_ainf p f) b fa g`;;

(* incl is a ring homomorphism *)
let BEAL_JETS_FONTAINE_INCL = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        ring_homomorphism (pbeal_ainf p f,beal_jets_fontaine_r k p f)
                          (beal_jets_fontaine_incl k p f)`,
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_incl;
              BEAL_JETS_OVER_L]);;

(* const is a ring homomorphism *)
let BEAL_JETS_FONTAINE_CONST = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        ring_homomorphism (ring_of_integers k,beal_jets_fontaine_r k p f)
                          (beal_jets_fontaine_const k p f)`,
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_const;
              BEAL_JETS_OVER_R]);;

(* pair fa g is a ring homomorphism *)
let BEAL_JETS_FONTAINE_PAIR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (b:B ring) (fa:(int->cp)->B)
    (g:K->B).
        ring_homomorphism (pbeal_ainf p f,b) fa /\
        ring_homomorphism (ring_of_integers k,b) g
        ==> ring_homomorphism (beal_jets_fontaine_r k p f,b)
                              (beal_jets_fontaine_pair k p f b fa g)`,
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_pair;
              BEAL_JETS_OVER_LIFT]);;

let BEAL_JETS_FONTAINE_PAIR_INCL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (b:B ring) (fa:(int->cp)->B)
    (g:K->B) x.
        ring_homomorphism (pbeal_ainf p f,b) fa /\
        ring_homomorphism (ring_of_integers k,b) g /\
        x IN ring_carrier (pbeal_ainf p f)
        ==> beal_jets_fontaine_pair k p f b fa g
              (beal_jets_fontaine_incl k p f x) = fa x`,
  REWRITE_TAC[beal_jets_fontaine_incl; beal_jets_fontaine_pair;
              BEAL_JETS_OVER_LIFT_L]);;

let BEAL_JETS_FONTAINE_PAIR_CONST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (b:B ring) (fa:(int->cp)->B)
    (g:K->B) x.
        ring_homomorphism (pbeal_ainf p f,b) fa /\
        ring_homomorphism (ring_of_integers k,b) g /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_pair k p f b fa g
              (beal_jets_fontaine_const k p f x) = g x`,
  REWRITE_TAC[beal_jets_fontaine_const; beal_jets_fontaine_pair;
              BEAL_JETS_OVER_LIFT_R]);;

let BEAL_JETS_FONTAINE_PAIR_EXT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (b:B ring) h1 h2.
        ring_homomorphism (beal_jets_fontaine_r k p f,b) h1 /\
        ring_homomorphism (beal_jets_fontaine_r k p f,b) h2 /\
        (!x. x IN ring_carrier (pbeal_ainf p f)
             ==> h1 (beal_jets_fontaine_incl k p f x) =
                 h2 (beal_jets_fontaine_incl k p f x)) /\
        (!x. x IN ring_carrier (ring_of_integers k)
             ==> h1 (beal_jets_fontaine_const k p f x) =
                 h2 (beal_jets_fontaine_const k p f x))
        ==> !y. y IN ring_carrier (beal_jets_fontaine_r k p f)
                ==> h1 y = h2 y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_incl;
              beal_jets_fontaine_const] THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_OVER_LINEAR_EQ THEN
  EXISTS_TAC `b:B ring` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`x:int->cp`; `z:K`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_jets_over (k:K ring) (pbeal_ainf p f)`; `b:B ring`;
                 `h1:(((int->cp)#K->int)->bool)->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`beal_jets_over (k:K ring) (pbeal_ainf p f)`; `b:B ring`;
                 `h2:(((int->cp)#K->int)->bool)->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[BEAL_JETS_OVER_L_IN_CARRIER; BEAL_JETS_OVER_R_IN_CARRIER]);;

(* ev s g: the evaluation at the shift s and the branch g *)
let beal_jets_fontaine_ev = new_definition
 `beal_jets_fontaine_ev (k:K ring) (p:num) (f:complex->real) (s:num)
                        (g:K->complex) =
    beal_jets_fontaine_pair k p f (pbeal_cp f) (pbeal_theta s)
                            (beal_jets_fontaine_restriction f g)`;;

(* ev s g is a ring homomorphism R -> C_p *)
let BEAL_JETS_FONTAINE_EV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ring_homomorphism (beal_jets_fontaine_r k p f,pbeal_cp f)
                              (beal_jets_fontaine_ev k p f s g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_ev] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR THEN
  ASM_MESON_TAC[BEAL_FONT_THETA; BEAL_JETS_FONTAINE_RESTRICTION]);;

(* The clauses of the evaluation as a ring homomorphism, in rewrite form *)
let BEAL_JETS_FONTAINE_EV_CLAUSES = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_ev k p f s g
              (ring_0 (beal_jets_fontaine_r k p f)) = ring_0 (pbeal_cp f) /\
            beal_jets_fontaine_ev k p f s g
              (ring_1 (beal_jets_fontaine_r k p f)) = ring_1 (pbeal_cp f) /\
            (!x. x IN ring_carrier (beal_jets_fontaine_r k p f)
                 ==> beal_jets_fontaine_ev k p f s g x IN
                     ring_carrier (pbeal_cp f)) /\
            (!x y. x IN ring_carrier (beal_jets_fontaine_r k p f) /\
                   y IN ring_carrier (beal_jets_fontaine_r k p f)
                   ==> beal_jets_fontaine_ev k p f s g
                         (ring_mul (beal_jets_fontaine_r k p f) x y) =
                       ring_mul (pbeal_cp f)
                         (beal_jets_fontaine_ev k p f s g x)
                         (beal_jets_fontaine_ev k p f s g y) /\
                       beal_jets_fontaine_ev k p f s g
                         (ring_sub (beal_jets_fontaine_r k p f) x y) =
                       ring_sub (pbeal_cp f)
                         (beal_jets_fontaine_ev k p f s g x)
                         (beal_jets_fontaine_ev k p f s g y)) /\
            (!x (n:num). x IN ring_carrier (beal_jets_fontaine_r k p f)
                   ==> beal_jets_fontaine_ev k p f s g
                         (ring_pow (beal_jets_fontaine_r k p f) x n) =
                       ring_pow (pbeal_cp f)
                         (beal_jets_fontaine_ev k p f s g x) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_EV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
               RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
               RING_HOMOMORPHISM_POW] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let BEAL_JETS_FONTAINE_EV_INCL = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (pbeal_ainf p f)
        ==> beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_incl k p f x) = pbeal_theta s x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_ev] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR_INCL THEN
  ASM_MESON_TAC[BEAL_FONT_THETA; BEAL_JETS_FONTAINE_RESTRICTION]);;

let BEAL_JETS_FONTAINE_EV_CONST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_const k p f x) = pbeal_cemb f (g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_ev] THEN
  SUBGOAL_THEN
   `pbeal_cemb f ((g:K->complex) x) = beal_jets_fontaine_restriction f g x`
  SUBST1_TAC THENL [REWRITE_TAC[beal_jets_fontaine_restriction]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_PAIR_CONST THEN
  ASM_MESON_TAC[BEAL_FONT_THETA; BEAL_JETS_FONTAINE_RESTRICTION]);;

(* incl x is an element of R *)
let BEAL_JETS_PRISM_TENSOR_INCL_IN = prove
 (`!(k:K ring) (p:num) (f:complex->real) x.
        x IN ring_carrier (pbeal_ainf p f)
        ==> beal_jets_fontaine_incl k p f x IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_incl; beal_jets_fontaine_r] THEN
  MATCH_MP_TAC BEAL_JETS_OVER_L_IN_CARRIER THEN ASM_REWRITE_TAC[]);;

(* The base change of the integral basis is a basis of R over A              *)
(* (BEAL_JETS_FONTAINE_BASIS below, stated here before the constant of the   *)
(* basis is defined: the proof of BEAL_JETS_FONTAINE_NORM_EV_LE uses the     *)
(* basis)                                                                    *)
let BEAL_JETS_PRISM_TENSOR_BASIS_EXPLICIT = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k
        ==> beal_tensor_norm_basis (pbeal_ainf p f,beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_incl k p f) (complex_embeddings k)
              (\g. beal_jets_fontaine_const k p f
                     (beal_jets_fontaine_arith_basis k g))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_incl;
              beal_jets_fontaine_const] THEN
  MATCH_MP_TAC BEAL_TENSOR_NORM_BASIS_OVER THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ARITH_BASIS]);;

(* The elements of that basis are elements of R *)
let BEAL_JETS_PRISM_TENSOR_CONST_BASIS_IN = prove
 (`!(k:K ring) (p:num) (f:complex->real) (h:K->complex).
        number_field k /\ h IN complex_embeddings k
        ==> beal_jets_fontaine_const k p f
              (beal_jets_fontaine_arith_basis k h) IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `ring_of_integers (k:K ring)` THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_CONST;
               BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN]);;

(* Every element of R is a combination of the basis *)
let BEAL_JETS_PRISM_TENSOR_REPR_EXPLICIT = prove
 (`!(k:K ring) (p:num) (f:complex->real) x.
        number_field k /\ x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> ?c. (!i. i IN complex_embeddings k
                     ==> c i IN ring_carrier (pbeal_ainf p f)) /\
                x = ring_sum (beal_jets_fontaine_r k p f)
                      (complex_embeddings k)
                      (\i. ring_mul (beal_jets_fontaine_r k p f)
                             (beal_jets_fontaine_incl k p f (c i))
                             (beal_jets_fontaine_const k p f
                                (beal_jets_fontaine_arith_basis k i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `complex_embeddings (k:K ring)`;
    `\g. beal_jets_fontaine_const (k:K ring) p f
           (beal_jets_fontaine_arith_basis k g)`;
    `x:((int->cp)#K->int)->bool`] BEAL_TENSOR_NORM_COORD) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_BASIS_EXPLICIT] THEN STRIP_TAC THEN
  EXISTS_TAC
   `beal_tensor_norm_coord (pbeal_ainf p f,beal_jets_fontaine_r (k:K ring) p f)
      (beal_jets_fontaine_incl k p f) (complex_embeddings k)
      (\g. beal_jets_fontaine_const k p f
             (beal_jets_fontaine_arith_basis k g)) x` THEN
  ASM_REWRITE_TAC[]);;

(* The evaluation of an element given by its coordinates in the basis *)
let BEAL_JETS_PRISM_TENSOR_EV_EXPAND = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (c:(K->complex)->int->cp).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        (!i. i IN complex_embeddings k
             ==> c i IN ring_carrier (pbeal_ainf p f))
        ==> beal_jets_fontaine_ev k p f s g
              (ring_sum (beal_jets_fontaine_r k p f) (complex_embeddings k)
                 (\i. ring_mul (beal_jets_fontaine_r k p f)
                        (beal_jets_fontaine_incl k p f (c i))
                        (beal_jets_fontaine_const k p f
                           (beal_jets_fontaine_arith_basis k i)))) =
            ring_sum (pbeal_cp f) (complex_embeddings k)
              (\i. ring_mul (pbeal_cp f) (pbeal_theta s (c i))
                     (pbeal_cemb f
                        (g (beal_jets_fontaine_arith_basis k i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_jets_fontaine_r (k:K ring) p f`; `pbeal_cp f`;
    `beal_jets_fontaine_ev (k:K ring) p f s g`]
   (INST_TYPE [`:K->complex`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. ring_mul (beal_jets_fontaine_r (k:K ring) p f)
           (beal_jets_fontaine_incl k p f (c i))
           (beal_jets_fontaine_const k p f
              (beal_jets_fontaine_arith_basis k i))`;
    `complex_embeddings (k:K ring)`]) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; RING_MUL;
               BEAL_JETS_PRISM_TENSOR_INCL_IN;
               BEAL_JETS_PRISM_TENSOR_CONST_BASIS_IN] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:K->complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; BEAL_JETS_PRISM_TENSOR_INCL_IN;
               BEAL_JETS_PRISM_TENSOR_CONST_BASIS_IN;
               BEAL_JETS_FONTAINE_EV_INCL; BEAL_JETS_FONTAINE_EV_CONST;
               BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN]);;

let BEAL_JETS_FONTAINE_NORM_EV_LE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f s g x) <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_TENSOR_REPR_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(K->complex)->int->cp`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_EV_EXPAND] THEN
  MATCH_MP_TAC PBEAL_M4_CP_SUM_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; REAL_POS] THEN
  X_GEN_TAC `i:K->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                 `beal_jets_fontaine_arith_basis (k:K ring) i`]
    BEAL_JETS_PRISM_TENSOR_BRANCH_VALUE) THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `pbeal_theta s ((c:(K->complex)->int->cp) i) IN ring_carrier (pbeal_cp f) /\
    pbeal_cnorm f (pbeal_theta s (c i)) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `pbeal_ainf p f` THEN ASM_SIMP_TAC[BEAL_FONT_THETA];
      MATCH_MP_TAC BEAL_FONT_NORM_LE THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; PBEAL_M4_CP_MUL_LE]);;

let BEAL_JETS_FONTAINE_NORM_EV_LE_OF_DVD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x y.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        ring_divides (beal_jets_fontaine_r k p f) x y
        ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f s g y) <=
            pbeal_cnorm f (beal_jets_fontaine_ev k p f s g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:((int->cp)#K->int)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `beal_jets_fontaine_ev (k:K ring) p f s g x`;
                `beal_jets_fontaine_ev (k:K ring) p f s g z`;
                `pbeal_cnorm f (beal_jets_fontaine_ev (k:K ring) p f s g x)`]
    PBEAL_M4_CP_MUL_LE) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; REAL_LE_REFL;
               BEAL_JETS_FONTAINE_NORM_EV_LE]);;

(* The basis of R over A: the base change of the integral basis *)
let beal_jets_fontaine_basis = new_definition
 `beal_jets_fontaine_basis (k:K ring) (p:num) (f:complex->real) =
    \g. beal_jets_fontaine_const k p f (beal_jets_fontaine_arith_basis k g)`;;

(* It is a basis of R over A indexed by the branches *)
let BEAL_JETS_FONTAINE_BASIS = prove
 (`!(k:K ring) (p:num) (f:complex->real).
        number_field k
        ==> beal_tensor_norm_basis (pbeal_ainf p f,beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_incl k p f) (complex_embeddings k)
              (beal_jets_fontaine_basis k p f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_r; beal_jets_fontaine_incl;
              beal_jets_fontaine_basis; beal_jets_fontaine_const] THEN
  MATCH_MP_TAC BEAL_TENSOR_NORM_BASIS_OVER THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_ARITH_BASIS]);;

(* The elements of the basis of R over A are elements of R *)
let BEAL_JETS_PRISM_TENSOR_BASIS_IN = prove
 (`!(k:K ring) (p:num) (f:complex->real) (h:K->complex).
        number_field k /\ h IN complex_embeddings k
        ==> beal_jets_fontaine_basis k p f h IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  REWRITE_TAC[beal_jets_fontaine_basis;
              BEAL_JETS_PRISM_TENSOR_CONST_BASIS_IN]);;

(* Every element of R is the combination of the basis with its               *)
(* coordinates, the coordinates named                                        *)
let BEAL_JETS_PRISM_TENSOR_REPR = prove
 (`!(k:K ring) (p:num) (f:complex->real) x.
        number_field k /\ x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> ?c. (!i. i IN complex_embeddings k
                     ==> c i IN ring_carrier (pbeal_ainf p f)) /\
                c = beal_tensor_norm_coord
                      (pbeal_ainf p f,beal_jets_fontaine_r k p f)
                      (beal_jets_fontaine_incl k p f) (complex_embeddings k)
                      (beal_jets_fontaine_basis k p f) x /\
                x = ring_sum (beal_jets_fontaine_r k p f)
                      (complex_embeddings k)
                      (\i. ring_mul (beal_jets_fontaine_r k p f)
                             (beal_jets_fontaine_incl k p f (c i))
                             (beal_jets_fontaine_basis k p f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `complex_embeddings (k:K ring)`;
    `beal_jets_fontaine_basis (k:K ring) p f`;
    `x:((int->cp)#K->int)->bool`] BEAL_TENSOR_NORM_COORD) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_BASIS] THEN STRIP_TAC THEN
  EXISTS_TAC
   `beal_tensor_norm_coord (pbeal_ainf p f,beal_jets_fontaine_r (k:K ring) p f)
      (beal_jets_fontaine_incl k p f) (complex_embeddings k)
      (beal_jets_fontaine_basis k p f) x` THEN
  ASM_REWRITE_TAC[]);;

(* The determinant of the evaluations at the basis of R is the determinant   *)
(* of the branches at the integral basis; its square is the discriminant     *)
let BEAL_JETS_PRISM_TENSOR_EV_BASIS_DET = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\ beal_pabs p f
        ==> ring_det (pbeal_cp f) (complex_embeddings k)
              (\i j. beal_jets_fontaine_ev k p f s i
                       (beal_jets_fontaine_basis k p f j)) =
            ring_det (pbeal_cp f) (complex_embeddings k)
              (\g h. pbeal_cemb f (g (beal_jets_fontaine_arith_basis k h))) /\
            ring_pow (pbeal_cp f)
              (ring_det (pbeal_cp f) (complex_embeddings k)
                 (\i j. beal_jets_fontaine_ev k p f s i
                          (beal_jets_fontaine_basis k p f j))) 2 =
            ring_of_int (pbeal_cp f) (number_field_discriminant k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN
    MAP_EVERY X_GEN_TAC [`i:K->complex`; `j:K->complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[beal_jets_fontaine_basis] THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_EV_CONST THEN
    ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_ARITH_BASIS_IN];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC BEAL_JETS_FONTAINE_BRANCH_DET THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* The evaluations at the shift s split R over pbeal_theta s *)
let BEAL_JETS_FONTAINE_SPLIT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\ beal_pabs p f
        ==> beal_tensor_norm_split
              (pbeal_ainf p f,beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_incl k p f) (pbeal_cp f) (pbeal_theta s)
              (complex_embeddings k) (beal_jets_fontaine_basis k p f)
              (\g. beal_jets_fontaine_ev k p f s g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_tensor_norm_split] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_INCL; BEAL_FONT_THETA;
               BEAL_JETS_FONTAINE_BASIS; BEAL_JETS_FONTAINE_EV;
               BEAL_JETS_FONTAINE_EV_INCL] THEN
  (* the determinant is a unit: its square is the discriminant, not 0 *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_DET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`]
    BEAL_JETS_PRISM_TENSOR_EV_BASIS_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NUM_EQ_0) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO]);;

(* The norm of a finite product in C_p *)
let BEAL_JETS_PRISM_TENSOR_NORM_PRODUCT = prove
 (`!(p:num) (f:complex->real) (s:X->bool) (g:X->cp).
        prime p /\ pbeal_pabs p f /\ FINITE s /\
        (!i. i IN s ==> g i IN ring_carrier (pbeal_cp f))
        ==> pbeal_cnorm f (ring_product (pbeal_cp f) s g) =
            product s (\i. pbeal_cnorm f (g i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_RING_PRODUCT THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PBEAL_M4_CP_FACTS]);;

let BEAL_JETS_FONTAINE_NORM_PROD_EV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) x.
        number_field k /\ beal_pabs p f /\
        x IN ring_carrier (beal_jets_fontaine_r k p f)
        ==> product (complex_embeddings k)
              (\g. pbeal_cnorm f (beal_jets_fontaine_ev k p f s g x)) =
            pbeal_cnorm f
              (pbeal_theta s
                 (algebra_norm (pbeal_ainf p f,beal_jets_fontaine_r k p f)
                               (beal_jets_fontaine_incl k p f) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `pbeal_cp f`; `pbeal_theta s`;
    `complex_embeddings (k:K ring)`; `beal_jets_fontaine_basis (k:K ring) p f`;
    `\g. beal_jets_fontaine_ev (k:K ring) p f s g`;
    `x:((int->cp)#K->int)->bool`] BEAL_TENSOR_NORM_SPLIT_NORM) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_SPLIT] THEN DISCH_THEN(K ALL_TAC) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`p:num`; `f:complex->real`; `complex_embeddings (k:K ring)`;
    `\g. beal_jets_fontaine_ev (k:K ring) p f s g
           (x:((int->cp)#K->int)->bool)`]
   BEAL_JETS_PRISM_TENSOR_NORM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; BEAL_JETS_FONTAINE_EV_CLAUSES]);;

(* xi s: incl of pbeal_xi p f s *)
let beal_jets_fontaine_xi = new_definition
 `beal_jets_fontaine_xi (k:K ring) (p:num) (f:complex->real) (s:num) =
    beal_jets_fontaine_incl k p f (pbeal_xi p f s)`;;

(* xi s is an element of R *)
let BEAL_JETS_FONTAINE_XI = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> beal_jets_fontaine_xi k p f s IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_xi; beal_jets_fontaine_incl;
              beal_jets_fontaine_r] THEN
  MATCH_MP_TAC BEAL_JETS_OVER_L_IN_CARRIER THEN
  ASM_MESON_TAC[BEAL_FONT_XI]);;

let BEAL_JETS_FONTAINE_NORM_EV_XI_SUCC = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> pbeal_cnorm f
              (beal_jets_fontaine_ev k p f (s + 1) g
                 (beal_jets_fontaine_xi k p f s)) =
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_xi] THEN
  ASM_SMT_TAC[BEAL_JETS_FONTAINE_EV_INCL; BEAL_FONT_XI;
                BEAL_FONT_NORM_SUCC_XI]);;

let BEAL_JETS_FONTAINE_XI_DVD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) x.
        number_field k /\ beal_pabs p f /\
        x IN ring_carrier (beal_jets_fontaine_r k p f) /\
        (!g. g IN complex_embeddings k
             ==> beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f))
        ==> ring_divides (beal_jets_fontaine_r k p f)
                         (beal_jets_fontaine_xi k p f s) x`,
  REPEAT STRIP_TAC THEN
  (* the coordinates of x are in the kernel *)
  MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `pbeal_cp f`; `pbeal_theta s`;
    `complex_embeddings (k:K ring)`; `beal_jets_fontaine_basis (k:K ring) p f`;
    `\g. beal_jets_fontaine_ev (k:K ring) p f s g`;
    `x:((int->cp)#K->int)->bool`] BEAL_TENSOR_NORM_SPLIT_KERNEL) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_SPLIT] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`;
                 `x:((int->cp)#K->int)->bool`] BEAL_JETS_PRISM_TENSOR_REPR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(K->complex)->int->cp`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC))) THEN
  DISCH_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_xi] THEN
  MATCH_MP_TAC RING_DIVIDES_SUM THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_PRISM_TENSOR_INCL_IN THEN
    ASM_MESON_TAC[BEAL_FONT_XI];
    ALL_TAC] THEN
  X_GEN_TAC `i:K->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_RMUL THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_TENSOR_BASIS_IN] THEN
  MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `pbeal_ainf p f` THEN
  REWRITE_TAC[BEAL_JETS_FONTAINE_INCL] THEN
  MATCH_MP_TAC BEAL_FONT_DVD_OF_AT_SHIFT THEN ASM_SIMP_TAC[]);;

let BEAL_JETS_FONTAINE_XI_REGULAR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\ beal_pabs p f
        ==> ring_regular (beal_jets_fontaine_r k p f)
                         (beal_jets_fontaine_xi k p f s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_xi] THEN
  MATCH_MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `complex_embeddings (k:K ring)`;
    `beal_jets_fontaine_basis (k:K ring) p f`] BEAL_TENSOR_NORM_REGULAR) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_INCL; BEAL_JETS_FONTAINE_BASIS;
               BEAL_FONT_DOMAIN; BEAL_FONT_XI; BEAL_FONT_XI_NE]);;

let BEAL_JETS_FONTAINE_UNIT_OF_PROD = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) x.
        number_field k /\ beal_pabs p f /\
        x IN ring_carrier (beal_jets_fontaine_r k p f) /\
        &1 <= product (complex_embeddings k)
                (\g. pbeal_cnorm f (beal_jets_fontaine_ev k p f s g x))
        ==> ring_unit (beal_jets_fontaine_r k p f) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "real_le" o concl)) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_NORM_PROD_EV] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `complex_embeddings (k:K ring)`;
    `beal_jets_fontaine_basis (k:K ring) p f`] BEAL_TENSOR_NORM_UNIT) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_INCL; BEAL_JETS_FONTAINE_BASIS] THEN
  MATCH_MP_TAC BEAL_FONT_UNIT THEN EXISTS_TAC `s:num` THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &1 <= x ==> x = &1`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_FONT_NORM_LE THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let BEAL_JETS_FONTAINE_KERNEL_PROD_BOUND = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (beal_jets_fontaine_r k p f) /\
        beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f)
        ==> product (complex_embeddings k)
              (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h x))
            <= pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s + 1`;
                 `x:((int->cp)#K->int)->bool`]
    BEAL_JETS_FONTAINE_NORM_PROD_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `N = algebra_norm (pbeal_ainf p f,beal_jets_fontaine_r (k:K ring) p f)
                     (beal_jets_fontaine_incl k p f) x` THEN
  SUBGOAL_THEN `(N:int->cp) IN ring_carrier (pbeal_ainf p f)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  (* pbeal_xi p f s divides the norm of x *)
  SUBGOAL_THEN `pbeal_theta s (N:int->cp) = ring_0 (pbeal_cp f)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    MP_TAC(ISPECL
     [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
      `beal_jets_fontaine_incl (k:K ring) p f`; `pbeal_cp f`; `pbeal_theta s`;
      `complex_embeddings (k:K ring)`;
      `beal_jets_fontaine_basis (k:K ring) p f`;
      `\g. beal_jets_fontaine_ev (k:K ring) p f s g`;
      `x:((int->cp)#K->int)->bool`] BEAL_TENSOR_NORM_SPLIT_NORM) THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_SPLIT] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_COMPLEX_EMBEDDINGS] THEN
    EXISTS_TAC `g:K->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_xi p f s IN ring_carrier (pbeal_ainf p f)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_FONT_XI]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:num`; `N:int->cp`]
    BEAL_FONT_DVD_OF_AT_SHIFT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int->cp`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (pbeal_ainf p f,pbeal_cp f) (pbeal_theta (s + 1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_FONT_THETA]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER;
               PBEAL_M4_CP_NORM_MUL; BEAL_FONT_NORM_SUCC_XI] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_NORM_POS; BEAL_FONT_NORM_LE; RING_OF_NUM]);;

(* The specialization determinant is no larger than that of the integral     *)
(* basis                                                                     *)
let BEAL_JETS_FONTAINE_EV_DET_BOUND = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num)
    (x:(K->complex)->((int->cp)#K->int)->bool).
        number_field k /\ beal_pabs p f /\
        (!h. h IN complex_embeddings k
             ==> x h IN ring_carrier (beal_jets_fontaine_r k p f))
        ==> pbeal_cnorm f
              (ring_det (pbeal_cp f) (complex_embeddings k)
                 (\g h. beal_jets_fontaine_ev k p f s g (x h))) pow 2
            <= f (Cx (real_of_int (number_field_discriminant k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  (* the matrix identity and the determinant of a product *)
  MP_TAC(ISPECL
   [`pbeal_ainf p f`; `beal_jets_fontaine_r (k:K ring) p f`;
    `beal_jets_fontaine_incl (k:K ring) p f`; `pbeal_cp f`; `pbeal_theta s`;
    `complex_embeddings (k:K ring)`; `beal_jets_fontaine_basis (k:K ring) p f`;
    `beal_jets_fontaine_ev (k:K ring) p f s`;
    `x:(K->complex)->((int->cp)#K->int)->bool`]
   BEAL_TENSOR_NORM_DET_FACTOR) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_INCL; BEAL_FONT_THETA;
               BEAL_JETS_FONTAINE_BASIS; BEAL_JETS_FONTAINE_EV;
               BEAL_JETS_FONTAINE_EV_INCL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `DA = ring_det (pbeal_ainf p f) (complex_embeddings (k:K ring))
          (\l j. beal_tensor_norm_coord
                   (pbeal_ainf p f,beal_jets_fontaine_r k p f)
                   (beal_jets_fontaine_incl k p f) (complex_embeddings k)
                   (beal_jets_fontaine_basis k p f)
                   ((x:(K->complex)->((int->cp)#K->int)->bool) j) l)` THEN
  SUBGOAL_THEN `(DA:int->cp) IN ring_carrier (pbeal_ainf p f)` ASSUME_TAC THENL
   [EXPAND_TAC "DA" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_theta s (DA:int->cp) IN ring_carrier (pbeal_cp f) /\
    pbeal_cnorm f (pbeal_theta s DA) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `pbeal_ainf p f` THEN ASM_SIMP_TAC[BEAL_FONT_THETA];
      MATCH_MP_TAC BEAL_FONT_NORM_LE THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_NORM_MUL; RING_DET; REAL_POW_MUL] THEN
  (* the square of the determinant of the basis *)
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`]
    BEAL_JETS_PRISM_TENSOR_EV_BASIS_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `pbeal_cnorm f` o CONJUNCT2) THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_DISCR_NORM; PBEAL_M4_CP_NORM_POW;
               RING_DET] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_1_LE; PBEAL_M4_CP_NORM_POS; RING_OF_INT;
               GSYM BEAL_JETS_FONTAINE_DISCR_NORM]);;

type_invention_error := false;;
