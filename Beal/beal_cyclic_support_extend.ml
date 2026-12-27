(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: support. Two facts about the  *)
(* algebraic numbers in the form the bridge uses: n-th roots exist in the    *)
(* algebraic numbers, and a ring homomorphism of a number field inside the   *)
(* algebraic numbers into C extends to the algebraic numbers.                *)
(*                                                                           *)
(*   BEAL_CYCLIC_SUPPORT_EXISTS_ROOT   n-th roots of algebraic numbers       *)
(*   BEAL_CYCLIC_SUPPORT_EXTEND_HOM    the extension, a homomorphism of the  *)
(*                                     algebraic numbers into C              *)
(*   BEAL_CYCLIC_SUPPORT_EXTEND_ENDO   the extension, a homomorphism of the  *)
(*                                     algebraic numbers into themselves     *)
(*                                                                           *)
(* Encoding. The field of algebraic numbers is algebraic_numbers             *)
(* (ANT/algebraic_numbers.ml); a number field is a field k inside the        *)
(* complex numbers with beal_spectral_field k (Beal/beal_spectral.ml). A     *)
(* homomorphism of the algebraic numbers into C is em with                   *)
(* ring_homomorphism (algebraic_numbers,complex_ring) em, one into the       *)
(* algebraic numbers is g with                                               *)
(* ring_homomorphism (algebraic_numbers,algebraic_numbers) g, as in          *)
(* Beal/beal_cyclic_global.ml.                                               *)
(* At the finite places nothing has to be extended: the hypotheses of the    *)
(* bridge quantify over the absolute values f on the algebraic numbers       *)
(* (beal_pabs p f), and the one at a place v is the given emb v              *)
(* (BEAL_SPECTRAL_PLACE_EMB_EXISTS).                                         *)
(*                                                                           *)
(* Proofs. BEAL_CYCLIC_SUPPORT_EXTEND_EXISTS_COMP_EQ is the general          *)
(* statement (the text of BEAL_GAUSS_SUPPORT_EXISTS_COMP_EQ of               *)
(* Beal/beal_gauss_support_descent.ml, a file that is not loaded here; both  *)
(* are proved, each in its own file), from                                   *)
(* ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM of Library/fieldtheory.ml (an       *)
(* element algebraic over the prime field of f is algebraic over the image   *)
(* of e: ALGEBRAIC_OVER_RANGE, PRIME_SUBFIELD_MONOMORPHIC_IMAGE,             *)
(* ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE), and                               *)
(* BEAL_CYCLIC_SUPPORT_EXTEND_HOM is its instance e = k, f =                 *)
(* algebraic_numbers, a = complex_ring, i = I                                *)
(* (NUMBER_FIELD_GALOIS_EXTENSION_ALGEBRAIC_NUMBERS for the inclusion).      *)
(*                                                                           *)
(* Inputs: Beal/beal_spectral_support_field.ml, Beal/beal_cyclic_shape.ml    *)
(* (BEAL_QBAR_HOM_ALGEBRAIC), Beal/pbeal_m3_coeff_a.ml                       *)
(* (PBEAL_M3_ALG_OF_POW).                                                    *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_shape.ml";;
needs "Beal/beal_spectral_support_field.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* n-th roots exist in the algebraic numbers *)
let BEAL_CYCLIC_SUPPORT_EXISTS_ROOT = prove
 (`!(x:complex) (n:num).
        x IN ring_carrier algebraic_numbers /\ 0 < n
        ==> ?z:complex. z IN ring_carrier algebraic_numbers /\ z pow n = x`,
  ASM_SMT_TAC[EXISTS_COMPLEX_ROOT; PBEAL_M3_ALG_OF_POW]);;

(* The extension in general (the statement of                                *)
(* BEAL_GAUSS_SUPPORT_EXISTS_COMP_EQ in Beal/beal_gauss_support_descent.ml): *)
(* an embedding into an algebraically closed field extends across an         *)
(* extension that is algebraic over its prime field. The hypotheses on the   *)
(* characteristic are not used.                                              *)
let BEAL_CYCLIC_SUPPORT_EXTEND_EXISTS_COMP_EQ = prove
 (`!(e:E ring) (f:F ring) (a:A ring) (i:E->F) (sg:E->A).
        field e /\ ring_char e = 0 /\ field f /\ ring_char f = 0 /\
        (!x. x IN ring_carrier f
             ==> algebraic_over (subfield_generated f {},f) I x) /\
        algebraically_closed_field a /\
        ring_homomorphism (e,f) i /\ ring_homomorphism (e,a) sg
        ==> ?ta. ring_homomorphism (f,a) ta /\
                 !x. x IN ring_carrier e ==> ta (i x) = sg x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  MP_TAC(ISPECL [`e:E ring`; `f:F ring`; `i:E->F`]
    FIELD_HOMOMORPHISM_IMP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  X_GEN_TAC `x:F` THEN DISCH_TAC THEN
  (* the prime field of e, with its inclusion, and its image in f *)
  MP_TAC(ISPECL [`e:E ring`; `{}:E->bool`]
    FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC(ISPECL
   [`I:E->E`; `i:E->F`; `subfield_generated (e:E ring) {}`; `e:E ring`;
    `f:F ring`; `x:F`] ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[I_O_ID; RING_MONOMORPHISM_COMPOSE; ALGEBRAIC_OVER_RANGE;
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE;
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* The extension for a number field inside the algebraic numbers and the     *)
(* target C                                                                  *)
let BEAL_CYCLIC_SUPPORT_EXTEND_HOM = prove
 (`!(k:complex ring) (sg:complex->complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg
        ==> ?em:complex->complex.
                ring_homomorphism (algebraic_numbers,complex_ring) em /\
                !x. x IN ring_carrier k ==> em x = sg x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `algebraic_numbers`; `complex_ring`;
    `I:complex->complex`; `sg:complex->complex`]
   BEAL_CYCLIC_SUPPORT_EXTEND_EXISTS_COMP_EQ) THEN
  ASM_SMT_TAC[I_THM; RING_CHAR_ALGEBRAIC_NUMBERS;
    ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; beal_spectral_field; number_field;
      ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS;
    algebraic_extension; NUMBER_FIELD_GALOIS_EXTENSION_ALGEBRAIC_NUMBERS;
    field_extension; ring_monomorphism]);;

(* The same with the algebraic numbers as the target (the values of a        *)
(* homomorphism of the algebraic numbers into C are algebraic:               *)
(* BEAL_QBAR_HOM_ALGEBRAIC)                                                  *)
let BEAL_CYCLIC_SUPPORT_EXTEND_ENDO = prove
 (`!(k:complex ring) (sg:complex->complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg
        ==> ?g:complex->complex.
                ring_homomorphism (algebraic_numbers,algebraic_numbers) g /\
                !x. x IN ring_carrier k ==> g x = sg x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_CYCLIC_SUPPORT_EXTEND_HOM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[BEAL_QBAR_HOM_ALGEBRAIC;
    ring_homomorphism; ALGEBRAIC_NUMBERS; COMPLEX_RING_CLAUSES; SUBSET;
    FORALL_IN_IMAGE]);;

type_invention_error := false;;
