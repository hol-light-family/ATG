(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: from the spectral inequality  *)
(* to the global cyclic inequality.                                          *)
(*                                                                           *)
(*   BEAL_CYCLIC_BRIDGE : |- the global cyclic inequality                    *)
(*                                                                           *)
(* The notions of the statement are those of Beal/beal_cyclic_global.ml; no  *)
(* constant names it. The first half of the bridge derives the seven bounds  *)
(* from it (in the files that Beal/beal_cyclic_h1.ml loads), citing this     *)
(* theorem. It is proved from the spectral inequality, the theorem           *)
(* BEAL_SPECTRAL_INEQUALITY of the analytic part                             *)
(* (Beal/beal_spectral_bound_inequality.ml), which is cited in the proof of  *)
(* BEAL_CYCLIC_BRIDGE_PADDED_LE (Beal/beal_cyclic_bridge_frame.ml). With     *)
(* Beal/beal_main.ml: Beal's conjecture (Beal/beal_main_spectral.ml).        *)
(*                                                                           *)
(*   BEAL_CYCLIC_BRIDGE_EXISTS_FIELD     a finite set of algebraic numbers   *)
(*                                       lies in a Galois number field       *)
(*   BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX  a number field with a root of a     *)
(*                                       shape has no real embedding         *)
(*   BEAL_CYCLIC_BRIDGE                  the second half of the bridge       *)
(*                                                                           *)
(* BEAL_CYCLIC_BRIDGE is proved here from the statements of the files of the *)
(* second half: the n-th roots of the ratios, a Galois number field          *)
(* containing them (BEAL_CYCLIC_BRIDGE_EXISTS_FIELD), which is totally       *)
(* complex (BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX), the frames                  *)
(* (BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED), the bound over the field              *)
(* (BEAL_CYCLIC_BRIDGE_FIELD_BOUND; in its file the local bridge             *)
(* BEAL_CYCLIC_LOCAL_BRIDGE is cited, in the proof of                        *)
(* BEAL_CYCLIC_BRIDGE_CHOOSE_FLAGS), and the extension of the complex        *)
(* embeddings of the field to the algebraic numbers                          *)
(* (BEAL_CYCLIC_SUPPORT_EXTEND_HOM).                                         *)
(*                                                                           *)
(* Encoding: as in Beal/beal_cyclic_bridge_frame.ml.                         *)
(* - A number field is a field k inside the complex numbers                  *)
(*   (beal_spectral_field k); BEAL_CYCLIC_BRIDGE_EXISTS_FIELD gives a Galois *)
(*   number field inside C that contains the finite set.                     *)
(* - That k is totally complex is real_embeddings k = {}                     *)
(*   (Beal/beal_spectral.ml).                                                *)
(*                                                                           *)
(* The proofs of the two lemmas.                                             *)
(* - BEAL_CYCLIC_BRIDGE_EXISTS_FIELD: FINITE_GALOIS_SUBFIELDS_FINITE         *)
(*   (Library/galois.ml) at the Galois extension of the algebraic numbers    *)
(*   over their prime field (GALOIS_EXTENSION_ALGEBRAIC_NUMBERS) gives a     *)
(*   finite Galois subfield e containing the set; the field is               *)
(*   subfield_generated complex_ring e, which is subfield_generated          *)
(*   algebraic_numbers e (SUBFIELD_GENERATED_SUBFIELD_GENERATED).            *)
(* - BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX: a real embedding would send the     *)
(*   root w to a real root (BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP,              *)
(*   BEAL_CYCLIC_SHAPE_NO_REAL_ROOT).                                        *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_bridge_bounds.ml                                 *)
(* (BEAL_CYCLIC_BRIDGE_FIELD_BOUND), Beal/beal_cyclic_bridge_cyclic_frame.ml *)
(* (BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED), Beal/beal_cyclic_support_extend.ml,   *)
(* Beal/beal_cyclic_global.ml. Beal/beal_cyclic_local_estimate.ml (the local *)
(* bridge) is loaded here; its theorem is cited in                           *)
(* Beal/beal_cyclic_bridge_bounds.ml.                                        *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_local_estimate.ml";;
needs "Beal/beal_cyclic_bridge_bounds.ml";;
needs "Beal/beal_cyclic_bridge_cyclic_frame.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* A finite set of algebraic numbers lies in a Galois number field *)
let BEAL_CYCLIC_BRIDGE_EXISTS_FIELD = prove
 (`!t:complex->bool.
        FINITE t /\ t SUBSET ring_carrier algebraic_numbers
        ==> ?k:complex ring.
                beal_spectral_field k /\
                galois_extension (subfield_generated k {},k) I /\
                t SUBSET ring_carrier k`,
  REPEAT STRIP_TAC THEN
  (* a finite Galois subfield e of the algebraic numbers that contains t *)
  MP_TAC(ISPECL
   [`I:complex->complex`; `subfield_generated algebraic_numbers {}`;
    `algebraic_numbers`; `t:complex->bool`]
   FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[GALOIS_EXTENSION_ALGEBRAIC_NUMBERS;
                  IN_FINITE_GALOIS_SUBFIELDS] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->bool` STRIP_ASSUME_TAC) THEN
  (* as a field inside the complex numbers *)
  SUBGOAL_THEN
   `algebraic_numbers =
    subfield_generated complex_ring (ring_carrier algebraic_numbers)`
  (LABEL_TAC "alg") THENL
   [REWRITE_TAC[ALGEBRAIC_NUMBERS; algebraic_numbers] THEN
    MATCH_MP_TAC SUBRING_SUBFIELD_ALGEBRAIC_OVER THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  ASM_SMT_TAC[ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_SUBFIELD_OF;
    SUBFIELD_OF_SUBFIELD_GENERATED_REV; SUBFIELD_GENERATED_SUBFIELD_GENERATED;
    beal_spectral_field; number_field; RING_CHAR_SUBFIELD_GENERATED;
    RING_CHAR_COMPLEX_RING; PRIME_SUBFIELD_SUBFIELD_GENERATED;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

(* A number field with a root of a shape has no real embedding *)
let BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex).
        beal_spectral_field k /\ w IN ring_carrier k /\
        beal_cyclic_shape_root s w
        ==> real_embeddings k = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; real_embeddings; IN_ELIM_THM] THEN
  X_GEN_TAC `sg:complex->complex` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP; REAL_EXISTS;
    BEAL_CYCLIC_SHAPE_NO_REAL_ROOT]);;

(* The second half of the bridge: the global cyclic inequality *)
let BEAL_CYCLIC_BRIDGE = prove
 (`!s w (r:complex->bool) (k:num->bool) (a:num->complex) (b:num->complex)
     (q:real) (h:real) (g:num->real) (cap:num->real).
        beal_cyclic_shape_root s w /\
        FINITE r /\ r SUBSET ring_carrier algebraic_numbers /\
        beal_cyclic_inverse_stable w r /\
        (!t. t IN r
             ==> ~(t = Cx(&0)) /\ ~(t = Cx(&1)) /\ ~(t = --Cx(&1))) /\
        FINITE k /\ ~(k = {}) /\
        (!i. i IN k
             ==> a i IN ring_carrier algebraic_numbers /\
                 b i IN ring_carrier algebraic_numbers /\
                 a i / b i IN r) /\
        &1 < q /\
        FINITE {p | prime p /\ ~(g p = &0)} /\
        FINITE {p | prime p /\ ~(cap p = &0)} /\
        (!i em. i IN k /\
                ring_homomorphism(algebraic_numbers,complex_ring) em
                ==> log(norm(em(a i)) rpow (&2 / &(beal_cyclic_shape_n s)) +
                        norm(em(b i)) rpow (&2 / &(beal_cyclic_shape_n s)))
                    <= h) /\
        (!p f. beal_pabs p f
               ==> ?d:num->real.
                      (!i. i IN k
                           ==> beal_cyclic_shape_local s p f q
                                 (a i / b i) (d i) /\
                               beal_cyclic_shape_pad_min s p f (a i) (b i)
                               <= cap p) /\
                      &(CARD k) * g p <=
                      sum k (\i. d i +
                                 beal_cyclic_shape_pad_min s p f
                                   (a i) (b i))) /\
        &9 + beal_cyclic_prime_sum cap <= h
        ==> beal_cyclic_prime_sum g <=
            h + beal_cyclic_shape_delta s +
            max (&0) (log(&(beal_cyclic_shape_n s) * &(CARD r) / &2) +
                      beal_cyclic_budget q)`,
  MAP_EVERY X_GEN_TAC
   [`s:beal_cyclic_shape`; `w:complex`; `r:complex->bool`; `ix:num->bool`;
    `a:num->complex`; `b:num->complex`; `q:real`; `h:real`; `g:num->real`;
    `cap:num->real`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* the n-th roots of the ratios *)
  SUBGOAL_THEN
   `?z:num->complex.
        !i. i IN ix
            ==> z i IN ring_carrier algebraic_numbers /\
                z i pow (beal_cyclic_shape_n s) = a i / b i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_SUPPORT_EXISTS_ROOT; BEAL_CYCLIC_SHAPE_N_POS];
    ALL_TAC] THEN
  (* a Galois number field containing w, a, b, z *)
  MP_TAC(SPEC
   `(w:complex) INSERT
    (IMAGE (a:num->complex) ix UNION IMAGE (b:num->complex) ix UNION
     IMAGE (z:num->complex) ix)`
   BEAL_CYCLIC_BRIDGE_EXISTS_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; INSERT_SUBSET;
      UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; BEAL_CYCLIC_SHAPE_ROOT_ALGEBRAIC];
    ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex ring` STRIP_ASSUME_TAC) THEN
  (* it is totally complex, and the rows are framed *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_TOTALLY_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_CYCLIC_FRAMED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> beal_cyclic_bridge_framed k s
              (beal_cyclic_shape_row s w ((z:num->complex) i)) L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the bound over the field; the complex embeddings of the field extend   *)
  (* to the algebraic numbers                                               *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_FIELD_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_SUPPORT_EXTEND_HOM];
    DISCH_TAC] THEN
  (* log L <= log (n * CARD r / 2) *)
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_FRAMED_IN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:real`;
                `&(beal_cyclic_shape_n s) * &(CARD(r:complex->bool)) / &2`]
     LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
