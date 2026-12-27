(* ========================================================================= *)
(* The relation beal_jets_fontaine_match between branches g, h (h is a       *)
(* Frobenius twist of g modulo the maximal ideal), the count of the matches  *)
(* by the inertia group, the test elements const x - incl (br s (g x)), the  *)
(* separation of the branches that do not match, and the factorization       *)
(* theorem: xi s is a product over the branches g of elements e g in the     *)
(* kernel of the evaluation at (s,g).                                        *)
(*                                                                           *)
(*   beal_jets_fontaine_match k p f g h   h is a Frobenius twist of g        *)
(*                                        modulo the maximal ideal           *)
(*   beal_jets_fontaine_radius k f g      the radius of a branch: the        *)
(*                                        absolute value of a uniformizer    *)
(*   beal_jets_fontaine_test k p f s g x  the test element                   *)
(*   BEAL_JETS_FONTAINE_RESIDUE_TRANS_ALG, _MATCH_OVERLAP                    *)
(*   BEAL_JETS_FONTAINE_MATCH_PLACE       matching branches induce the same  *)
(*                                        place                              *)
(*   BEAL_JETS_FONTAINE_CARD_MATCH        at most e branches match a given   *)
(*                                        one                                *)
(*   BEAL_JETS_FONTAINE_RAD_POS, _RAD_LT, _RAD_POW, _RAD_ATTAINED            *)
(*   BEAL_JETS_FONTAINE_TEST, _EV_TEST, _EV_TEST_SELF, _EV_SUCC_TEST         *)
(*                                        the test element is in the ring;   *)
(*                                        its evaluations                    *)
(*   BEAL_JETS_FONTAINE_MISMATCH          a mismatch detector                *)
(*   BEAL_JETS_FONTAINE_SEPARATE, _CANDIDATE                                 *)
(*   BEAL_JETS_FONTAINE_EV_PRODUCT        the evaluation of a finite product *)
(*   BEAL_JETS_FONTAINE_FACTOR            the factorization theorem          *)
(* The place of a branch g is beal_galois_count_place k f g of               *)
(* Beal/beal_lib_galois_count.ml (a finite place above p:                    *)
(* BEAL_GALOIS_COUNT_PLACE).                                                 *)
(*                                                                           *)
(* Encoding (as in Beal/beal_jets_prism_tensor.ml).                          *)
(* - Branches are g, h, l IN complex_embeddings k; the norm of an            *)
(*   expression in their values is f of the complex expression:              *)
(*   beal_jets_fontaine_match is !x in O_k. f (h x - g x pow p) < &1; the    *)
(*   values h x - g x in C_p are pbeal_cemb f (h x - g x).                   *)
(* - A finite place is a prime P IN tr_arith_fin_place k                     *)
(*   (Tensor/tr_arith_place_defs.ml) with tr_arith_fin_place_e, _step;       *)
(*   its inertia group is inertia_group (subfield_generated k {},k) I        *)
(*   (ring_of_integers k) P (ANT/decomposition.ml); that k is Galois over    *)
(*   the rationals is galois_extension (subfield_generated k {},k) I. The    *)
(*   number of the branches with a property is CARD of the subset of         *)
(*   complex_embeddings k.                                                   *)
(* - A finite set of branches (BEAL_JETS_FONTAINE_SEPARATE) is tt SUBSET     *)
(*   complex_embeddings k.                                                   *)
(* - The existentials over the ring beal_jets_fontaine_r k p f say that the  *)
(*   element is in its carrier.                                              *)
(* - BEAL_JETS_FONTAINE_RESIDUE_TRANS_ALG is stated for algebraic numbers    *)
(*   and f, the form in which BEAL_JETS_FONTAINE_MATCH_OVERLAP uses it.      *)
(* Inputs: Beal/beal_jets_prism_tensor.ml; Beal/beal_lib_galois_count.ml     *)
(* (beal_galois_count_place, BEAL_GALOIS_COUNT_PLACE, _EMBEDDINGS,           *)
(* _INERTIA_MEM); Tensor/tr_arith_place_value.ml (the step).                 *)
(* Used in Beal/beal_jets_prism_construction.ml (BEAL_JETS_FONTAINE_FACTOR,  *)
(* _EV_PRODUCT, beal_jets_fontaine_test, BEAL_JETS_FONTAINE_EV_TEST,         *)
(* _EV_TEST_SELF, _EV_SUCC_TEST, beal_jets_fontaine_match,                   *)
(* BEAL_JETS_FONTAINE_MATCH_OVERLAP).                                        *)
(* Lemmas (prefix BEAL_JETS_PRISM_SEPARATION_): _BR (the typing facts of a   *)
(* value of a branch and of its Teichmuller lift), _EV_TEICH (the            *)
(* evaluation of the Teichmuller element of a point of the unit ball),       *)
(* _POW_SMALL (a common power of finitely many numbers in [0,1) is small),   *)
(* _MISMATCH_BASE (the first step of BEAL_JETS_FONTAINE_MISMATCH),           *)
(* _GLUE_RING (the element x - (x - 1) y of BEAL_JETS_FONTAINE_SEPARATE      *)
(* under a homomorphism), _SEPARATE_BASE (the empty case of                  *)
(* BEAL_JETS_FONTAINE_SEPARATE), _NORM_PRODUCT (the norm of a product in     *)
(* C_p), _PRODUCT_SWAP (exchange of two finite real products),               *)
(* _HOM_PRODUCT (a homomorphism and a product; the index type is the         *)
(* variable X, because the variable K of RING_HOMOMORPHISM_PRODUCT clashes   *)
(* with the type K of the field when the theorem is instantiated in two      *)
(* steps).                                                                   *)
(* Proofs: BEAL_JETS_FONTAINE_MATCH_PLACE is proved by the two inclusions    *)
(* (no maximality of primes); BEAL_JETS_FONTAINE_MISMATCH takes the          *)
(* exponent SUC n from BEAL_JETS_PRISM_SEPARATION_POW_SMALL (induction on    *)
(* the finite set of the branches); BEAL_JETS_FONTAINE_CARD_MATCH uses       *)
(* BEAL_GALOIS_COUNT_EMBEDDINGS and _INERTIA_MEM.                            *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_prism_tensor.ml";;
needs "Beal/beal_lib_galois_count.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Matching branches.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The branch h is a Frobenius twist of the branch g modulo the maximal      *)
(* ideal                                                                     *)
let beal_jets_fontaine_match = new_definition
 `beal_jets_fontaine_match (k:K ring) (p:num) (f:complex->real)
                           (g:K->complex) (h:K->complex) <=>
    !x. x IN ring_carrier (ring_of_integers k) ==> f (h x - g x pow p) < &1`;;

(* For algebraic numbers and the absolute value f: two numbers that are at   *)
(* a distance below 1 from a third are at a distance below 1 from each other *)
let BEAL_JETS_FONTAINE_RESIDUE_TRANS_ALG = prove
 (`!(p:num) (f:complex->real) (x:complex) (y:complex) (z:complex).
        beal_pabs p f /\
        x IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers /\
        z IN ring_carrier algebraic_numbers /\
        f (x - y) < &1 /\ f (z - y) < &1
        ==> f (x - z) < &1`,
REWRITE_TAC[BEAL_PABS] THEN REPEAT STRIP_TAC THEN
  PBEAL_M3_PABS_LABEL_TAC THEN
  PBEAL_M3_INST_TAC "sub" [`x - y:complex`; `z - y:complex`] THEN
  SUBGOAL_THEN `(x - y) - (z - y):complex = x - z` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC]);;

let BEAL_JETS_FONTAINE_MATCH_OVERLAP = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) (h:K->complex)
    (l:K->complex) x.
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        l IN complex_embeddings k /\
        beal_jets_fontaine_match k p f g h /\
        beal_jets_fontaine_match k p f g l /\
        x IN ring_carrier (ring_of_integers k)
        ==> f (h x - l x) < &1`,
REWRITE_TAC[beal_jets_fontaine_match] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_FONTAINE_RESIDUE_TRANS_ALG THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `(g:K->complex) x pow p`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC; ALGEBRAIC_NUMBERS_CLOSED]);;

(* Matching branches induce the same place *)
let BEAL_JETS_FONTAINE_MATCH_PLACE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) (h:K->complex).
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        beal_jets_fontaine_match k p f g h
        ==> beal_galois_count_place k f g = beal_galois_count_place k f h`,
REWRITE_TAC[beal_jets_fontaine_match; beal_galois_count_place] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:K` THEN
  ASM_CASES_TAC `(x:K) IN ring_carrier (ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:K->complex) x IN ring_carrier algebraic_numbers /\
    (h:K->complex) x IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BEAL_PABS]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  PBEAL_M3_PABS_LABEL_TAC THEN
  PBEAL_M3_INST_TAC "pow" [`(g:K->complex) x`; `p:num`] THEN DISCH_TAC THEN
  PBEAL_M3_INST_TAC "pos" [`(g:K->complex) x`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [PBEAL_M3_INST_TAC "add"
     [`(h:K->complex) x - g x pow p`; `(g:K->complex) x pow p`] THEN
    SUBGOAL_THEN `((h:K->complex) x - g x pow p) + g x pow p = h x`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `(f:complex->real) ((g:K->complex) x)`]
      REAL_POW_1_LT) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    PBEAL_M3_INST_TAC "sub"
     [`(h:K->complex) x`; `(h:K->complex) x - g x pow p`] THEN
    SUBGOAL_THEN `(h:K->complex) x - (h x - g x pow p) = g x pow p`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `(f:complex->real) ((g:K->complex) x)`]
      REAL_POW_LE_1) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Inertia.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* At most e branches match a given one *)
let BEAL_JETS_FONTAINE_CARD_MATCH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> CARD {h | h IN complex_embeddings k /\
                      beal_jets_fontaine_match k p f g h}
            <= tr_arith_fin_place_e k (beal_galois_count_place k f g)`,
REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `{h | h IN complex_embeddings (k:K ring) /\
         beal_jets_fontaine_match k p f g h} = {}`
  THENL [ASM_REWRITE_TAC[CARD_CLAUSES; LE_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:K->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                 `ta:K->complex`] BEAL_JETS_FONTAINE_MATCH_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `ta:K->complex`]
    BEAL_GALOIS_COUNT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_galois_count_place (k:K ring) f ta`]
    BEAL_GALOIS_COUNT_INERTIA) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (\(tb:K->K) (x:K). (ta:K->complex) (tb x))
            (group_carrier
              (inertia_group (subfield_generated (k:K ring) {},k) I
                 (ring_of_integers k) (beal_galois_count_place k f ta))))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[CARD_IMAGE_LE]] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `h:K->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `ta:K->complex`] BEAL_GALOIS_COUNT_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `h:K->complex` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `tb:K->K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `ta:K->complex`;
                 `tb:K->K`] BEAL_GALOIS_COUNT_INERTIA_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                 `h:K->complex`; `ta:K->complex`; `x:K`]
    BEAL_JETS_FONTAINE_MATCH_OVERLAP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The radius of a branch: the absolute value of a uniformizer.              *)
(* ------------------------------------------------------------------------- *)

let beal_jets_fontaine_radius = new_definition
 `beal_jets_fontaine_radius (k:K ring) (f:complex->real) (g:K->complex) =
    inv (tr_arith_fin_place_step k (beal_galois_count_place k f g))`;;

let BEAL_JETS_FONTAINE_RAD_POS = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> &0 < beal_jets_fontaine_radius k f g`,
REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_radius; REAL_LT_INV_EQ] THEN
  MATCH_MP_TAC TR_ARITH_FIN_PLACE_STEP_POS THEN
  ASM_MESON_TAC[BEAL_GALOIS_COUNT_PLACE]);;

let BEAL_JETS_FONTAINE_RAD_LT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_radius k f g < &1`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_radius] THEN
  MATCH_MP_TAC REAL_INV_LT_1 THEN
  MATCH_MP_TAC TR_ARITH_FIN_PLACE_ONE_LT_STEP THEN
  ASM_MESON_TAC[BEAL_GALOIS_COUNT_PLACE]);;

let BEAL_JETS_FONTAINE_RAD_POW = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_jets_fontaine_radius k f g pow
              (tr_arith_fin_place_e k (beal_galois_count_place k f g)) =
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`]
    BEAL_GALOIS_COUNT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_jets_fontaine_radius; REAL_POW_INV] THEN
  ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_STEP_POW_E; BEAL_FONT_NORM_P_POS]);;

let BEAL_JETS_FONTAINE_RAD_ATTAINED = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ?x. x IN ring_carrier (ring_of_integers k) /\
                f (g x) = beal_jets_fontaine_radius k f g`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`]
    BEAL_GALOIS_COUNT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `beal_galois_count_place (k:K ring) f g`]
    BEAL_GALOIS_COUNT_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:K` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_jets_fontaine_radius] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_GALOIS_COUNT_PLACE_ABV THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing test elements.                                              *)
(* ------------------------------------------------------------------------- *)

(* The test element const x - incl (br s (g x)) *)
let beal_jets_fontaine_test = new_definition
 `beal_jets_fontaine_test (k:K ring) (p:num) (f:complex->real) (s:num)
                          (g:K->complex) (x:K) =
    ring_sub (beal_jets_fontaine_r k p f)
      (beal_jets_fontaine_const k p f x)
      (beal_jets_fontaine_incl k p f
         (beal_font_br p f s (pbeal_cemb f (g x))))`;;

(* the Teichmuller lift of a value of a branch, and its place in R *)
let BEAL_JETS_PRISM_SEPARATION_BR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> x IN ring_carrier k /\
            g x IN ring_carrier algebraic_numbers /\
            f (g x) <= &1 /\
            pbeal_cemb f (g x) IN ring_carrier (pbeal_cp f) /\
            pbeal_cnorm f (pbeal_cemb f (g x)) <= &1 /\
            beal_font_br p f s (pbeal_cemb f (g x)) IN
            ring_carrier (pbeal_ainf p f) /\
            beal_jets_fontaine_const k p f x IN
            ring_carrier (beal_jets_fontaine_r k p f) /\
            beal_jets_fontaine_incl k p f
              (beal_font_br p f s (pbeal_cemb f (g x))) IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:K) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:K->complex) x IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_FONTAINE_BRANCH_ALGEBRAIC]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->real) ((g:K->complex) x) <= &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_FONTAINE_BRANCH_NORM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CEMB_IN; PBEAL_M4_CP_CEMB_NORM] THEN
  SUBGOAL_THEN
   `beal_font_br p f s (pbeal_cemb f ((g:K->complex) x)) IN
    ring_carrier (pbeal_ainf p f)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_FONT_BR_MEM; BEAL_FONT_T]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
   [EXISTS_TAC `ring_of_integers (k:K ring)`;
    EXISTS_TAC `pbeal_ainf p f`] THEN
  ASM_REWRITE_TAC[BEAL_JETS_FONTAINE_CONST; BEAL_JETS_FONTAINE_INCL]);;

(* The test element is in R *)
let BEAL_JETS_FONTAINE_TEST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_test k p f s g x IN
            ring_carrier (beal_jets_fontaine_r k p f)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_test] THEN
  MATCH_MP_TAC RING_SUB THEN
  ASM_SMT_TAC[BEAL_JETS_PRISM_SEPARATION_BR]);;

let BEAL_JETS_FONTAINE_EV_TEST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex) x.
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_ev k p f s h
              (beal_jets_fontaine_test k p f s g x) =
            pbeal_cemb f (h x - g x)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_test] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_SEPARATION_BR) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `h:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; BEAL_JETS_FONTAINE_EV_CONST;
               BEAL_JETS_FONTAINE_EV_INCL; BEAL_FONT_BR_SPEC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CEMB_SUB]);;

let BEAL_JETS_FONTAINE_EV_TEST_SELF = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_test k p f s g x) =
            ring_0 (pbeal_cp f)`,
REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_TEST; COMPLEX_SUB_REFL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_MESON_TAC[PBEAL_M4_CP_CEMB_0]);;

let BEAL_JETS_FONTAINE_EV_SUCC_TEST = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex) x.
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_fontaine_ev k p f (s + 1) h
              (beal_jets_fontaine_test k p f s g x) =
            pbeal_cemb f (h x - g x pow p)`,
REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_fontaine_test] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_SEPARATION_BR) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `h:K->complex`; `x:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; BEAL_JETS_FONTAINE_EV_CONST;
               BEAL_JETS_FONTAINE_EV_INCL; BEAL_FONT_BR_SUCC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CEMB_SUB; PBEAL_M4_CP_CEMB_POW;
               ALGEBRAIC_NUMBERS_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Separation of the branches and the factorization of xi s.                 *)
(* ------------------------------------------------------------------------- *)

(* finitely many numbers in [0,1) have a common power below any e > 0 *)
let BEAL_JETS_PRISM_SEPARATION_POW_SMALL = prove
 (`!(a:X->real) e (s:X->bool).
        FINITE s /\ &0 < e /\ (!x. x IN s ==> &0 <= a x /\ a x < &1)
        ==> ?n:num. !x. x IN s ==> a x pow (SUC n) < e`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `&0 < e` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
  MP_TAC(ISPECL [`(a:X->real) x`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
  EXISTS_TAC `n1 + n2:num` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(a:X->real) x pow n2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC;
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS `(a:X->real) y pow (SUC n1)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC]);;

(* the Teichmuller element of an element of the unit ball of C_p, in R *)
let BEAL_JETS_PRISM_SEPARATION_EV_TEICH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex) (c:cp).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        c IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f c <= &1
        ==> beal_jets_fontaine_incl k p f (beal_font_br p f s c) IN
            ring_carrier (beal_jets_fontaine_r k p f) /\
            beal_jets_fontaine_ev k p f s g
              (beal_jets_fontaine_incl k p f (beal_font_br p f s c)) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_font_br p f s c IN ring_carrier (pbeal_ainf p f)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_FONT_BR_MEM; BEAL_FONT_T]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_INCL; BEAL_FONT_BR_SPEC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `pbeal_ainf p f` THEN
  ASM_REWRITE_TAC[BEAL_JETS_FONTAINE_INCL]);;

(* the first step of the mismatch detector: an element that vanishes at     *)
(* (s,g), is 1 at (s+1,h) and is small at the branches matching g           *)
let BEAL_JETS_PRISM_SEPARATION_MISMATCH_BASE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex).
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        ~(beal_jets_fontaine_match k p f g h)
        ==> ?z. z IN ring_carrier (beal_jets_fontaine_r k p f) /\
                beal_jets_fontaine_ev k p f s g z = ring_0 (pbeal_cp f) /\
                beal_jets_fontaine_ev k p f (s + 1) h z =
                ring_1 (pbeal_cp f) /\
                !l. l IN complex_embeddings k /\
                    beal_jets_fontaine_match k p f g l
                    ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) l z)
                        < &1`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
    [beal_jets_fontaine_match]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  SUBGOAL_THEN
   `!l:K->complex. l IN complex_embeddings k
        ==> l y - (g:K->complex) y pow p IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_SEPARATION_BR; ALGEBRAIC_NUMBERS_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `y:K`] BEAL_JETS_FONTAINE_TEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `e0 = pbeal_cemb f ((h:K->complex) y - (g:K->complex) y pow p)` THEN
  SUBGOAL_THEN
   `e0 IN ring_carrier (pbeal_cp f) /\ &1 <= pbeal_cnorm f e0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CEMB_IN; PBEAL_M4_CP_CEMB_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e0 = ring_0 (pbeal_cp f))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_NORM_0) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_inv (pbeal_cp f) e0` THEN
  SUBGOAL_THEN
   `c IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f c <= &1 /\
    &0 <= pbeal_cnorm f c /\
    ring_mul (pbeal_cp f) e0 c = ring_1 (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_NORM_INV;
                 FIELD_MUL_RINV; PBEAL_M4_CP_FIELD; REAL_LE_INV_EQ;
                 PBEAL_M4_CP_NORM_POS] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_fontaine_incl (k:K ring) p f (beal_font_br p f (s + 1) c) IN
    ring_carrier (beal_jets_fontaine_r k p f) /\
    !l. l IN complex_embeddings k
        ==> beal_jets_fontaine_ev k p f (s + 1) l
              (beal_jets_fontaine_incl k p f (beal_font_br p f (s + 1) c)) = c`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_PRISM_SEPARATION_EV_TEICH]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (beal_jets_fontaine_r (k:K ring) p f)
      (beal_jets_fontaine_test k p f s g y)
      (beal_jets_fontaine_incl k p f (beal_font_br p f (s + 1) c))` THEN
  ASM_SIMP_TAC[RING_MUL; BEAL_JETS_FONTAINE_EV_CLAUSES; RING_MUL_LZERO;
               BEAL_JETS_FONTAINE_EV_TEST_SELF;
               BEAL_JETS_FONTAINE_EV_SUCC_TEST] THEN
  X_GEN_TAC `l:K->complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_NORM_MUL; PBEAL_M4_CP_CEMB_IN;
               PBEAL_M4_CP_CEMB_NORM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:K` o
    GEN_REWRITE_RULE I [beal_jets_fontaine_match]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M3_PABS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(l:K->complex) y - (g:K->complex) y pow p` o
    el 2 o CONJUNCTS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS
   `(f:complex->real) ((l:K->complex) y - (g:K->complex) y pow p) * &1` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL] THEN ASM_REWRITE_TAC[REAL_MUL_RID]);;

(* A mismatch detector *)
let BEAL_JETS_FONTAINE_MISMATCH = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (h:K->complex).
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ h IN complex_embeddings k /\
        ~(beal_jets_fontaine_match k p f g h)
        ==> ?x. x IN ring_carrier (beal_jets_fontaine_r k p f) /\
                beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f) /\
                beal_jets_fontaine_ev k p f (s + 1) h x =
                ring_1 (pbeal_cp f) /\
                !l. l IN complex_embeddings k /\
                    beal_jets_fontaine_match k p f g l
                    ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) l x)
                        < beal_jets_fontaine_radius k f g`,
REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_SEPARATION_MISMATCH_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL
   [`\l:K->complex.
       pbeal_cnorm f (beal_jets_fontaine_ev (k:K ring) p f (s + 1) l z)`;
    `beal_jets_fontaine_radius (k:K ring) f g`;
    `{l:K->complex | l IN complex_embeddings k /\
                     beal_jets_fontaine_match k p f g l}`]
   BEAL_JETS_PRISM_SEPARATION_POW_SMALL) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_COMPLEX_EMBEDDINGS;
                 PBEAL_M4_CP_NORM_POS; BEAL_JETS_FONTAINE_EV_CLAUSES] THEN
    MATCH_MP_TAC BEAL_JETS_FONTAINE_RAD_POS THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `ring_pow (beal_jets_fontaine_r (k:K ring) p f) z (SUC n)` THEN
  ASM_SIMP_TAC[RING_POW; BEAL_JETS_FONTAINE_EV_CLAUSES; RING_POW_ZERO;
               NOT_SUC; RING_POW_ONE; PBEAL_M4_CP_NORM_POW]);;

let BEAL_JETS_PRISM_SEPARATION_GLUE_RING = prove
 (`(!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_sub r x
              (ring_mul r (ring_sub r x (ring_1 r)) (ring_1 r)) = ring_1 r) /\
   (!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_sub r (ring_1 r)
              (ring_mul r (ring_sub r (ring_1 r) (ring_1 r)) x) = ring_1 r) /\
   (!(r:A ring).
        ring_sub r (ring_0 r)
          (ring_mul r (ring_sub r (ring_0 r) (ring_1 r)) (ring_0 r)) =
        ring_0 r)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* the empty case of BEAL_JETS_FONTAINE_SEPARATE: the test element of a     *)
(* uniformizer                                                              *)
let BEAL_JETS_PRISM_SEPARATION_SEPARATE_BASE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> ?x. x IN ring_carrier (beal_jets_fontaine_r k p f) /\
                beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f) /\
                !l. l IN complex_embeddings k /\
                    beal_jets_fontaine_match k p f g l
                    ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) l x)
                        = beal_jets_fontaine_radius k f g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_ATTAINED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_jets_fontaine_test (k:K ring) p f s g y` THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_TEST; BEAL_JETS_FONTAINE_EV_TEST_SELF;
               BEAL_JETS_FONTAINE_EV_SUCC_TEST] THEN
  X_GEN_TAC `l:K->complex` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`; `y:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `l:K->complex`; `y:K`] BEAL_JETS_PRISM_SEPARATION_BR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->real) ((l:K->complex) y) = f ((g:K->complex) y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                   `y:K`] BEAL_GALOIS_COUNT_PLACE_ABV) THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `l:K->complex`;
                   `y:K`] BEAL_GALOIS_COUNT_PLACE_ABV) THEN
    MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `g:K->complex`;
                   `l:K->complex`] BEAL_JETS_FONTAINE_MATCH_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:K->complex) y pow p IN ring_carrier algebraic_numbers /\
    (l:K->complex) y - (g:K->complex) y pow p IN
    ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CEMB_NORM] THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `(l:K->complex) y`;
                 `(g:K->complex) y pow p`] PBEAL_M3_PABS_STRICT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M3_PABS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:K->complex) y`; `p:num`] o
    el 8 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_POS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`beal_jets_fontaine_radius (k:K ring) f g`,`r:real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `2 <= p ==> p = SUC (p - 1) /\ ~(p - 1 = 0)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[real_pow] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* Separation of g from a set tt of branches that do not match it *)
let BEAL_JETS_FONTAINE_SEPARATE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (tt:(K->complex)->bool).
        number_field k /\ beal_pabs p f /\
        g IN complex_embeddings k /\ tt SUBSET complex_embeddings k /\
        (!h. h IN tt ==> ~(beal_jets_fontaine_match k p f g h))
        ==> ?x. x IN ring_carrier (beal_jets_fontaine_r k p f) /\
                beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f) /\
                (!h. h IN tt
                     ==> beal_jets_fontaine_ev k p f (s + 1) h x =
                         ring_1 (pbeal_cp f)) /\
                !l. l IN complex_embeddings k /\
                    beal_jets_fontaine_match k p f g l
                    ==> pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) l x)
                        = beal_jets_fontaine_radius k f g`,
REPEAT GEN_TAC THEN
  ASM_CASES_TAC `number_field (k:K ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `beal_pabs p f` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(g:K->complex) IN complex_embeddings k` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FINITE (tt:(K->complex)->bool)` THENL
   [ALL_TAC; ASM_MESON_TAC[FINITE_SUBSET; FINITE_COMPLEX_EMBEDDINGS]] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`tt:(K->complex)->bool`,`tt:(K->complex)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_PRISM_SEPARATION_SEPARATE_BASE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:K->complex`; `tt:(K->complex)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_MISMATCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  EXISTS_TAC
   `ring_sub (beal_jets_fontaine_r (k:K ring) p f) x
      (ring_mul (beal_jets_fontaine_r k p f)
         (ring_sub (beal_jets_fontaine_r k p f) x
                   (ring_1 (beal_jets_fontaine_r k p f))) y)` THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1; BEAL_JETS_FONTAINE_EV_CLAUSES;
               BEAL_JETS_PRISM_SEPARATION_GLUE_RING] THEN
  X_GEN_TAC `l:K->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_jets_fontaine_ev (k:K ring) p f (s + 1) l x IN
    ring_carrier (pbeal_cp f) /\
    beal_jets_fontaine_ev (k:K ring) p f (s + 1) l y IN
    ring_carrier (pbeal_cp f) /\
    pbeal_cnorm f (beal_jets_fontaine_ev (k:K ring) p f (s + 1) l x) =
    beal_jets_fontaine_radius k f g /\
    pbeal_cnorm f (beal_jets_fontaine_ev (k:K ring) p f (s + 1) l y) <
    beal_jets_fontaine_radius k f g`
  MP_TAC THENL [ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES]; ALL_TAC] THEN
  SPEC_TAC(`beal_jets_fontaine_ev (k:K ring) p f (s + 1) l y`,`Y:cp`) THEN
  SPEC_TAC(`beal_jets_fontaine_ev (k:K ring) p f (s + 1) l x`,`X:cp`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `X:cp`;
                 `ring_mul (pbeal_cp f)
                    (ring_sub (pbeal_cp f) X (ring_1 (pbeal_cp f))) Y`]
    PBEAL_M4_CP_SUB_STRICT) THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  TRANS_TAC REAL_LET_TRANS `pbeal_cnorm f Y` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PBEAL_M4_CP_LMUL_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; REAL_LE_REFL] THEN
  MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_NORM_1; REAL_LE_REFL] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_LT) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_JETS_FONTAINE_CANDIDATE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k
        ==> ?x. x IN ring_carrier (beal_jets_fontaine_r k p f) /\
                beal_jets_fontaine_ev k p f s g x = ring_0 (pbeal_cp f) /\
                product (complex_embeddings k)
                  (\h. pbeal_cnorm f
                         (beal_jets_fontaine_ev k p f (s + 1) h x)) =
                pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
                 `g:K->complex`;
                 `{h:K->complex | h IN complex_embeddings k /\
                                  ~(beal_jets_fontaine_match k p f g h)}`]
    BEAL_JETS_FONTAINE_SEPARATE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET_RESTRICT] THEN
  ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `x:((int->cp)#K->int)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FONTAINE_KERNEL_PROD_BOUND THEN
    EXISTS_TAC `g:K->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings (k:K ring))
      (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h x)) =
    beal_jets_fontaine_radius k f g pow
    CARD {h | h IN complex_embeddings k /\
              beal_jets_fontaine_match k p f g h}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM PRODUCT_CONST; FINITE_RESTRICT;
                 FINITE_COMPLEX_EMBEDDINGS] THEN
    REWRITE_TAC[PRODUCT_RESTRICT_SET] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `h:K->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_NORM_1];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_POW_MONO_INV THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_POS) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_RAD_LT) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FONTAINE_CARD_MATCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* the norm of a finite product in C_p *)
let BEAL_JETS_PRISM_SEPARATION_NORM_PRODUCT = prove
 (`!(p:num) (f:complex->real) (s:X->bool) (a:X->cp).
        beal_pabs p f /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier (pbeal_cp f))
        ==> pbeal_cnorm f (ring_product (pbeal_cp f) s a) =
            product s (\i. pbeal_cnorm f (a i))`,
  REWRITE_TAC[BEAL_PABS] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_RING_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[PBEAL_M4_CP_FACTS]);;

(* exchange of two finite real products *)
let BEAL_JETS_PRISM_SEPARATION_PRODUCT_SWAP = prove
 (`!(a:X->Y->real) s t.
        FINITE s /\ FINITE t
        ==> product s (\i. product t (a i)) =
            product t (\j. product s (\i. a i j))`,
  REWRITE_TAC[product] THEN
  MATCH_ACCEPT_TAC(MATCH_MP ITERATE_SWAP MONOIDAL_REAL_MUL));;

(* RING_HOMOMORPHISM_PRODUCT with an index type that cannot clash with the  *)
(* type variable K of the field, and without the composition                *)
let BEAL_JETS_PRISM_SEPARATION_HOM_PRODUCT = prove
 (`!(r:A ring) (r':B ring) (ph:A->B) (s:X->bool) (a:X->A).
        ring_homomorphism (r,r') ph /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier r)
        ==> ph (ring_product r s a) = ring_product r' s (\i. ph (a i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `ph:A->B`]
    (INST_TYPE [`:X`,`:K`] RING_HOMOMORPHISM_PRODUCT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:X->A`; `s:X->bool`]) THEN
  ASM_REWRITE_TAC[o_DEF]);;

(* the evaluation at (s,g) of a finite product *)
let BEAL_JETS_FONTAINE_EV_PRODUCT = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num) (g:K->complex)
    (t:X->bool) (a:X->((int->cp)#K->int)->bool).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        FINITE t /\
        (!i. i IN t ==> a i IN ring_carrier (beal_jets_fontaine_r k p f))
        ==> beal_jets_fontaine_ev k p f s g
              (ring_product (beal_jets_fontaine_r k p f) t a) =
            ring_product (pbeal_cp f) t
              (\i. beal_jets_fontaine_ev k p f s g (a i))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_SEPARATION_HOM_PRODUCT THEN
  ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV]);;

(* The factorization theorem *)
let BEAL_JETS_FONTAINE_FACTOR = prove
 (`!(k:K ring) (p:num) (f:complex->real) (s:num).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f
        ==> ?e. (!g. g IN complex_embeddings k
                     ==> e g IN ring_carrier (beal_jets_fontaine_r k p f)) /\
                beal_jets_fontaine_xi k p f s =
                ring_product (beal_jets_fontaine_r k p f)
                             (complex_embeddings k) e /\
                (!g. g IN complex_embeddings k
                     ==> beal_jets_fontaine_ev k p f s g (e g) =
                         ring_0 (pbeal_cp f))`,
REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`]
    BEAL_JETS_FONTAINE_CANDIDATE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `e0:(K->complex)->((int->cp)#K->int)->bool`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  (* the norms of the product of the candidates at the shift s + 1 *)
  SUBGOAL_THEN
   `product (complex_embeddings (k:K ring))
      (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h
         (ring_product (beal_jets_fontaine_r k p f)
                       (complex_embeddings k) e0))) =
    pbeal_cnorm f (ring_of_num (pbeal_cp f) p) pow
    CARD (complex_embeddings k)`
  (LABEL_TAC "c1") THENL
   [ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_PRODUCT;
                 BEAL_JETS_PRISM_SEPARATION_NORM_PRODUCT;
                 BEAL_JETS_FONTAINE_EV_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      BEAL_JETS_PRISM_SEPARATION_PRODUCT_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* xi s divides the product: the quotient u *)
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s:num`;
     `ring_product (beal_jets_fontaine_r (k:K ring) p f)
                   (complex_embeddings k) e0`] BEAL_JETS_FONTAINE_XI_DVD) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `g:K->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_PRODUCT] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `g:K->complex` THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  (* u is a unit: the forward-shift test *)
  SUBGOAL_THEN
   `product (complex_embeddings (k:K ring))
      (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h u)) = &1`
  ASSUME_TAC THENL
   [REMOVE_THEN "c1" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `product (complex_embeddings (k:K ring))
        (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h
           (ring_mul (beal_jets_fontaine_r k p f)
              (beal_jets_fontaine_xi k p f s) u))) =
      pbeal_cnorm f (ring_of_num (pbeal_cp f) p) pow
      CARD (complex_embeddings k) *
      product (complex_embeddings (k:K ring))
        (\h. pbeal_cnorm f (beal_jets_fontaine_ev k p f (s + 1) h u))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM PRODUCT_CONST; GSYM PRODUCT_MUL] THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `h:K->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; PBEAL_M4_CP_NORM_MUL;
                   BEAL_JETS_FONTAINE_NORM_EV_XI_SUCC];
      MP_TAC(SPECL [`p:num`; `f:complex->real`] BEAL_FONT_NORM_P_POS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_FIELD `&0 < c ==> c * b = c ==> b = &1`) THEN
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `f:complex->real`; `s + 1`;
                 `u:((int->cp)#K->int)->bool`]
    BEAL_JETS_FONTAINE_UNIT_OF_PROD) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((int->cp)#K->int)->bool` STRIP_ASSUME_TAC) THEN
  (* absorb the unit in one branch *)
  MP_TAC(ISPEC `k:K ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `ta:K->complex`) THEN
  EXISTS_TAC
   `\g:K->complex.
      ring_mul (beal_jets_fontaine_r (k:K ring) p f) (e0 g)
        (if g = ta then z else ring_1 (beal_jets_fontaine_r k p f))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:K->complex` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
    MP_TAC(ISPECL
     [`beal_jets_fontaine_r (k:K ring) p f`;
      `e0:(K->complex)->((int->cp)#K->int)->bool`;
      `\g:K->complex. if g = ta then z
                      else ring_1 (beal_jets_fontaine_r (k:K ring) p f)`;
      `complex_embeddings (k:K ring)`] RING_PRODUCT_MUL) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[RING_PRODUCT_DELTA] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
    X_GEN_TAC `g:K->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(if (g:K->complex) = ta then z
       else ring_1 (beal_jets_fontaine_r (k:K ring) p f)) IN
      ring_carrier (beal_jets_fontaine_r k p f)`
    ASSUME_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_JETS_FONTAINE_EV_CLAUSES; RING_MUL_LZERO]]);;

type_invention_error := false;;
