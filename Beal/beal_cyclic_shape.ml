(* ========================================================================= *)
(* Beal's conjecture, the bridge: basic identities for the roots of the two  *)
(* shapes (fourth and sixth roots of unity: w^2 + 1 = 0 and                  *)
(* w^2 + w + 1 = 0).                                                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - All fields lie in the complex numbers (Beal/beal_cyclic_cover.ml). A    *)
(*   homomorphism is a map g that is a ring homomorphism from the algebraic  *)
(*   numbers to the complex numbers (this covers the embeddings of the       *)
(*   algebraic numbers into C and their endomorphisms).                      *)
(* - BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC: a root is an algebraic number.        *)
(*   BEAL_QBAR_HOM_ALGEBRAIC: homomorphisms of the algebraic numbers into    *)
(*   the complex numbers have algebraic values. The calculus of such         *)
(*   homomorphisms in complex notation is BEAL_QBAR_HOM_CLAUSES and          *)
(*   BEAL_QBAR_ENDO_HOM in Beal/beal_cyclic_jets.ml.                         *)
(* - BEAL_CYCLIC_SHAPE_EXISTS_ROOT is stated for the algebraic numbers.      *)
(* - BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2: the set of the square roots of  *)
(*   a complex number, finite with at most two elements.                     *)
(*                                                                           *)
(* Proofs.                                                                   *)
(* - BEAL_CYCLIC_SHAPE_EXISTS_ROOT: explicit witnesses, ii for the square    *)
(*   and pbeal_zeta for the hexagon;                                         *)
(* - BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC: w^2 = -1 or w^3 = 1, and a root of an *)
(*   algebraic number is algebraic (PBEAL_M3_ALG_OF_POW);                    *)
(* - BEAL_QBAR_HOM_ALGEBRAIC: a homomorphism g of the field of algebraic     *)
(*   numbers into the complex numbers is injective and is the identity on    *)
(*   the prime subfield (RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED), so  *)
(*   it maps an element algebraic over the prime subfield to one             *)
(*   (ALGEBRAIC_OVER_MONOMORPHIC_IMAGE, ALGEBRAIC_OVER_EQ).                  *)
(* The file needs Beal/pbeal_m3_coeff_a.ml (PBEAL_M3_ALG_OF_POW,             *)
(* PBEAL_M3_ALG_CONSTS, PBEAL_M3_ALG_TAC), as the jet files do.              *)
(*                                                                           *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_CYCLIC_SHAPE_N_PRIME = prove
 (`!s. prime(beal_cyclic_shape_n s)`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_n; PRIME_2] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[]);;

let BEAL_CYCLIC_SHAPE_N_POS = prove
 (`!s. 0 < beal_cyclic_shape_n s`,
  ASM_SMT_TAC[beal_cyclic_shape_INDUCT; beal_cyclic_shape_n]);;

let BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC = prove
 (`!s w. beal_cyclic_shape_root s w
         ==> w IN ring_carrier algebraic_numbers`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
  CONJ_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THENL
   [EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(w:complex) pow 2 = --Cx(&1)` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; PBEAL_M3_ALG_TAC];
    EXISTS_TAC `3` THEN REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(w:complex) pow 3 = Cx(&1)` SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; PBEAL_M3_ALG_TAC]]);;

(* A ring homomorphism from the algebraic numbers to the complex numbers     *)
(* maps them into themselves (the image of x is a root of the same rational  *)
(* polynomial).                                                              *)

let BEAL_QBAR_HOM_ALGEBRAIC = prove
 (`!g x. ring_homomorphism(algebraic_numbers,complex_ring) g /\
         x IN ring_carrier algebraic_numbers
         ==> g x IN ring_carrier algebraic_numbers`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ALGEBRAIC_NUMBERS] THEN
  SUBGOAL_THEN
   `ring_monomorphism(algebraic_numbers,complex_ring) (g:complex->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`algebraic_numbers`; `complex_ring`;
                   `g:complex->complex`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS] THEN
    MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP BEAL_QBAR_HOM_CLAUSES th]) THEN
    REWRITE_TAC[ALGEBRAIC_NUMBERS_CLOSED; COMPLEX_RING_CLAUSES] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1 ALGEBRAIC_NUMBERS_CLOSURE) THEN
  REWRITE_TAC[algebraic_extension; field_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `g:complex->complex`;
    `subfield_generated complex_ring {}`; `algebraic_numbers`;
    `complex_ring`; `x:complex`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; I_O_ID] THEN DISCH_TAC THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN EXISTS_TAC `g:complex->complex` THEN
  ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[I_O_ID; RING_HOMOMORPHISM_COMPOSE;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `g:complex->complex`; `algebraic_numbers`;
    `complex_ring`; `{}:complex->bool`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SMT_TAC[ALGEBRAIC_NUMBERS_PRIME_SUBFIELD; I_THM;
    ring_homomorphism; ALGEBRAIC_NUMBERS; COMPLEX_RING_CLAUSES]);;

let BEAL_CYCLIC_SHAPE_EXISTS_ROOT = prove
 (`!s. ?w. w IN ring_carrier algebraic_numbers /\
           beal_cyclic_shape_root s w`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ii` THEN
    REWRITE_TAC[PBEAL_M3_ALG_CONSTS; COMPLEX_POW_II_2] THEN
    CONV_TAC COMPLEX_RING;
    EXISTS_TAC `pbeal_zeta` THEN REWRITE_TAC[PBEAL_M3_ALG_CONSTS] THEN
    MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING]);;

let BEAL_CYCLIC_SHAPE_NO_REAL_ROOT = prove
 (`!s x. ~(beal_cyclic_shape_root s (Cx x))`,
  MATCH_MP_TAC beal_cyclic_shape_INDUCT THEN
  REWRITE_TAC[beal_cyclic_shape_root; beal_cyclic_shape_e; GSYM CX_POW;
    GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let BEAL_CYCLIC_SHAPE_ROOT_MAP = prove
 (`!s g w.
        ring_homomorphism(algebraic_numbers,complex_ring) g /\
        beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_root s (g w)`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC; beal_cyclic_shape_root;
    BEAL_QBAR_HOM_CLAUSES; ALGEBRAIC_NUMBERS_CLOSED]);;

let BEAL_CYCLIC_SHAPE_ROOT_CASES = prove
 (`!s w z.
        beal_cyclic_shape_root s w /\ beal_cyclic_shape_root s z
        ==> z = w \/ z = --w - Cx(&(beal_cyclic_shape_e s))`,
  REWRITE_TAC[beal_cyclic_shape_root] THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_ROOT_MUL = prove
 (`!s w. beal_cyclic_shape_root s w
         ==> w * (--w - Cx(&(beal_cyclic_shape_e s))) = Cx(&1)`,
  REWRITE_TAC[beal_cyclic_shape_root] THEN CONV_TAC COMPLEX_RING);;

let BEAL_CYCLIC_SHAPE_ROOT_CONJ_NE = prove
 (`!s w. beal_cyclic_shape_root s w ==> ~(cnj w = w)`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_NO_REAL_ROOT; REAL; REAL_CNJ]);;

let BEAL_CYCLIC_SHAPE_ROOT_CONJ = prove
 (`!s w. beal_cyclic_shape_root s w
         ==> cnj w = --w - Cx(&(beal_cyclic_shape_e s))`,
  ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_ROOT_CASES; BEAL_CYCLIC_SHAPE_ROOT_CONJ_NE;
    beal_cyclic_shape_root; CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX]);;

let BEAL_CYCLIC_SHAPE_ROOT_NORM = prove
 (`!s w. beal_cyclic_shape_root s w ==> norm w = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_MUL) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP BEAL_CYCLIC_SHAPE_ROOT_CONJ) THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
  MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN
  SPEC_TAC(`norm(w:complex)`,`n:real`) THEN GEN_TAC THEN
  REWRITE_TAC[REAL_RING `n pow 2 = &1 <=> n = &1 \/ n = -- &1`] THEN
  REAL_ARITH_TAC);;

(* The square roots of a complex number form a finite set of at most two     *)
(* elements (for the roots of the ratios in Beal/beal_cyclic_fiber_global.ml *)
(* and Beal/beal_cyclic_degree_twelve_bound.ml)                              *)
let BEAL_CYCLIC_DEGREE_TWELVE_BOUND_ROOTS2 = prove
 (`!c:complex. FINITE {z | z pow 2 = c} /\ CARD {z | z pow 2 = c} <= 2`,
  GEN_TAC THEN
  SUBGOAL_THEN `{z | z pow 2 = c} = {csqrt c, --(csqrt c)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `z:complex` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM CSQRT] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]]);;
