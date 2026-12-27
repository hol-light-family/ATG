(* ========================================================================= *)
(* Support file: number fields inside the complex numbers, the vocabulary of *)
(* Beal/beal_spectral.ml (beal_spectral_field k: number_field k and k =      *)
(* subfield_generated complex_ring t). The laws of k, of its integers, of    *)
(* its Galois group and of the ring homomorphisms from k to the complex      *)
(* numbers, in the notation of the complex numbers, for the proofs of        *)
(* Beal/beal_spectral_basic.ml, for the bridge and for the analytic part.    *)
(*                                                                           *)
(* Contents.                                                                 *)
(* (1) Operations. The operations of k and of its integers are those of the  *)
(*     complex numbers (BEAL_SPECTRAL_FIELD_CLAUSES, _INT_CLAUSES, _INV), k  *)
(*     is a field (BEAL_SPECTRAL_FIELD_FIELD), its carrier and the carrier   *)
(*     of its integers are closed under them (_CLOSED, _INT_CLOSED), its     *)
(*     elements are algebraic numbers (_ALGEBRAIC). A ring homomorphism from *)
(*     k to the complex numbers (a complex embedding, an element of the      *)
(*     Galois group) commutes with the complex operations and is injective   *)
(*     (_HOM_CLAUSES). The absolute value of a finite place has its laws in  *)
(*     complex notation (BEAL_SPECTRAL_ABV_CLAUSES).                         *)
(* (2) The Galois group. An element ta of galois_group (subfield_generated k *)
(*     {},k) I is a ring homomorphism into the complex numbers and a         *)
(*     bijection of k that maps the integers of k to integers                *)
(*     (BEAL_SPECTRAL_GAL_HOM).                                              *)
(* (3) The Galois hypothesis of the spectral inequality in elementary form:  *)
(*     BEAL_SPECTRAL_GALOIS_IFF (Galois iff every complex embedding maps k   *)
(*     into itself), BEAL_SPECTRAL_GAL_OF_EMBEDDING (for a Galois field      *)
(*     every complex embedding is the restriction of a group element); with  *)
(*     the lemmas BEAL_SPECTRAL_EMB_FIXES, _EMB_AUTOMORPHISM,                *)
(*     _PERMUTES_EXTEND.                                                     *)
(* (4) BEAL_SPECTRAL_PLACE_EMB_EXISTS, the existence of the embeddings at    *)
(*     the finite places: every finite place of a number field inside C is   *)
(*     induced by an absolute value on the algebraic numbers above its       *)
(*     residue prime (the bridge applies it to its field; the inequality     *)
(*     would be vacuous without it).                                         *)
(*                                                                           *)
(* Proofs. (1) to (3) use RING_AUTOMORPHISM_OF_ALGEBRAIC_EXTENSION,          *)
(* NORMAL_EXTENSION_EQ_EMBEDDINGS, BRIDGE_NF_HOM_CLAUSES. (4) is             *)
(* BEAL_PLACE_ABS_EMB_EXTEND of Beal/beal_lib_place_abs.ml at the identity   *)
(* embedding.                                                                *)
(* Inputs: Beal/beal_spectral.ml, Beal/beal_lib_place_abs.ml.                *)
(* Used in Beal/beal_spectral_basic.ml, and in the bridge and the analytic   *)
(* part wherever an element of k, of its integers or of its Galois group is  *)
(* used.                                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_lib_place_abs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* (1) The operations of k and of its integers are the complex ones.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FIELD_FIELD = prove
 (`!k. beal_spectral_field k ==> field k`,
  ASM_SMT_TAC[beal_spectral_field; FIELD_SUBFIELD_GENERATED;
    FIELD_COMPLEX_RING]);;

let BEAL_SPECTRAL_FIELD_CLAUSES = prove
 (`!k. beal_spectral_field k
       ==> ring_0 k = Cx(&0) /\
           ring_1 k = Cx(&1) /\
           ring_neg k = (--) /\
           ring_add k = (+) /\
           ring_mul k = ( * ) /\
           ring_sub k = (-) /\
           ring_pow k = (pow) /\
           ring_of_num k = (\n. Cx(&n)) /\
           ring_of_int k = (\n. Cx(real_of_int n))`,
  ASM_SMT_TAC[beal_spectral_field; SUBFIELD_GENERATED;
    RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
    RING_OF_NUM_SUBFIELD_GENERATED; RING_OF_INT_SUBFIELD_GENERATED;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB; COMPLEX_RING_POW;
    COMPLEX_RING_OF_NUM; COMPLEX_RING_OF_INT]);;

let BEAL_SPECTRAL_FIELD_INV = prove
 (`!k z w.
        beal_spectral_field k /\ z IN ring_carrier k /\ w IN ring_carrier k
        ==> ring_inv k z = inv z /\ ring_div k w z = w / z`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_CLAUSES; BEAL_SPECTRAL_FIELD_FIELD;
    RING_INV_0; beal_spectral_field; COMPLEX_RING_INV;
    RING_INV_SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES; ring_div; complex_div]);;

let BEAL_SPECTRAL_FIELD_CLOSED = prove
 (`!k. beal_spectral_field k
       ==> (!n. Cx(&n) IN ring_carrier k) /\
           (!n. Cx(real_of_int n) IN ring_carrier k) /\
           (!x. x IN ring_carrier k ==> --x IN ring_carrier k) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> x + y IN ring_carrier k) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> x - y IN ring_carrier k) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> x * y IN ring_carrier k) /\
           (!x n. x IN ring_carrier k ==> x pow n IN ring_carrier k) /\
           (!x. x IN ring_carrier k ==> inv x IN ring_carrier k) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> x / y IN ring_carrier k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  MP_TAC(ISPEC `k:complex ring` RING_OF_NUM) THEN
  MP_TAC(ISPEC `k:complex ring` RING_OF_INT) THEN
  MP_TAC(ISPEC `k:complex ring` RING_NEG) THEN
  MP_TAC(ISPEC `k:complex ring` RING_ADD) THEN
  MP_TAC(ISPEC `k:complex ring` RING_SUB) THEN
  MP_TAC(ISPEC `k:complex ring` RING_MUL) THEN
  MP_TAC(ISPEC `k:complex ring` RING_POW) THEN
  MP_TAC(ISPEC `k:complex ring` RING_INV) THEN
  MP_TAC(ISPEC `k:complex ring` RING_DIV) THEN
  ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_INV]);;

(* The elements of k are algebraic numbers (so emb v measures them) *)
let BEAL_SPECTRAL_FIELD_ALGEBRAIC = prove
 (`!k x. beal_spectral_field k /\ x IN ring_carrier k
         ==> x IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[beal_spectral_field; NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS]);;

let BEAL_SPECTRAL_FIELD_INT_CLAUSES = prove
 (`!k. beal_spectral_field k
       ==> ring_0 (ring_of_integers k) = Cx(&0) /\
           ring_1 (ring_of_integers k) = Cx(&1) /\
           ring_neg (ring_of_integers k) = (--) /\
           ring_add (ring_of_integers k) = (+) /\
           ring_mul (ring_of_integers k) = ( * ) /\
           ring_sub (ring_of_integers k) = (-) /\
           ring_pow (ring_of_integers k) = (pow) /\
           ring_of_num (ring_of_integers k) = (\n. Cx(&n)) /\
           ring_of_int (ring_of_integers k) = (\n. Cx(real_of_int n))`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_CLAUSES; RING_OF_INTEGERS]);;

(* The integers of k are a subring of k that contains the rational integers *)
let BEAL_SPECTRAL_FIELD_INT_CLOSED = prove
 (`!k. beal_spectral_field k
       ==> ring_carrier(ring_of_integers k) SUBSET ring_carrier k /\
           (!n. Cx(&n) IN ring_carrier(ring_of_integers k)) /\
           (!n. Cx(real_of_int n) IN ring_carrier(ring_of_integers k)) /\
           (!x. x IN ring_carrier(ring_of_integers k)
                ==> --x IN ring_carrier(ring_of_integers k)) /\
           (!x y. x IN ring_carrier(ring_of_integers k) /\
                  y IN ring_carrier(ring_of_integers k)
                  ==> x + y IN ring_carrier(ring_of_integers k)) /\
           (!x y. x IN ring_carrier(ring_of_integers k) /\
                  y IN ring_carrier(ring_of_integers k)
                  ==> x - y IN ring_carrier(ring_of_integers k)) /\
           (!x y. x IN ring_carrier(ring_of_integers k) /\
                  y IN ring_carrier(ring_of_integers k)
                  ==> x * y IN ring_carrier(ring_of_integers k)) /\
           (!x n. x IN ring_carrier(ring_of_integers k)
                  ==> x pow n IN ring_carrier(ring_of_integers k))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLAUSES) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_OF_NUM) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_OF_INT) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_NEG) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_ADD) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_SUB) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_MUL) THEN
  MP_TAC(ISPEC `ring_of_integers(k:complex ring)` RING_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* A ring homomorphism from k to C (a complex embedding, an element of the   *)
(* Galois group) respects 0, 1, the natural numbers and the integers,        *)
(* negation, sum, difference, product, powers, inverse and quotient, and     *)
(* vanishes only at 0                                                        *)
let BEAL_SPECTRAL_FIELD_HOM_CLAUSES = prove
 (`!k g. beal_spectral_field k /\ ring_homomorphism (k,complex_ring) g
         ==> g(Cx(&0)) = Cx(&0) /\
             g(Cx(&1)) = Cx(&1) /\
             (!n. g(Cx(&n)) = Cx(&n)) /\
             (!n. g(Cx(real_of_int n)) = Cx(real_of_int n)) /\
             (!x. x IN ring_carrier k ==> g(--x) = --(g x)) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> g(x + y) = g x + g y) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> g(x - y) = g x - g y) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> g(x * y) = g x * g y) /\
             (!x n. x IN ring_carrier k ==> g(x pow n) = g x pow n) /\
             (!x. x IN ring_carrier k ==> g(inv x) = inv(g x)) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> g(x / y) = g x / g y) /\
             (!x. x IN ring_carrier k ==> (g x = Cx(&0) <=> x = Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  SUBGOAL_THEN
   `(g:complex->complex)(Cx(&0)) = Cx(&0) /\
    g(Cx(&1)) = Cx(&1) /\
    (!n. g(Cx(&n)) = Cx(&n)) /\
    (!n. g(Cx(real_of_int n)) = Cx(real_of_int n)) /\
    (!x. x IN ring_carrier k ==> g(--x) = --(g x)) /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> g(x + y) = g x + g y) /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> g(x * y) = g x * g y) /\
    (!x n. x IN ring_carrier k ==> g(x pow n) = g x pow n) /\
    (!x. x IN ring_carrier k ==> g(inv x) = inv(g x))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`k:complex ring`; `complex_ring`; `g:complex->complex`]
      FIELD_HOMOMORPHISM_INV) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_SIMP_TAC[COMPLEX_RING_OF_INT; COMPLEX_RING_OF_NUM; COMPLEX_RING_POW;
      COMPLEX_RING_INV; COMPLEX_RING_CLAUSES; BEAL_SPECTRAL_FIELD_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[complex_sub; complex_div] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN EQ_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:complex->complex) x * g(inv x) = Cx(&1)` MP_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_RINV];
    CONV_TAC COMPLEX_RING]);;

(* The absolute value of a finite place in the notation of the complex       *)
(* numbers: it is not negative, vanishes only at 0, is 1 at 1, is invariant  *)
(* under negation, multiplicative (products, inverses, quotients, powers),   *)
(* nonarchimedean, and at most 1 on the integers of k and on the rational    *)
(* integers                                                                  *)
let BEAL_SPECTRAL_ABV_CLAUSES = prove
 (`!k v. beal_spectral_field k /\ v IN tr_arith_fin_place k
         ==> (!x. x IN ring_carrier k ==> &0 <= tr_arith_fin_place_abv k v x) /\
             (!x. x IN ring_carrier k
                  ==> (tr_arith_fin_place_abv k v x = &0 <=> x = Cx(&0))) /\
             tr_arith_fin_place_abv k v (Cx(&1)) = &1 /\
             (!x. x IN ring_carrier k
                  ==> tr_arith_fin_place_abv k v (--x) =
                      tr_arith_fin_place_abv k v x) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> tr_arith_fin_place_abv k v (x * y) =
                        tr_arith_fin_place_abv k v x *
                        tr_arith_fin_place_abv k v y) /\
             (!x. x IN ring_carrier k
                  ==> tr_arith_fin_place_abv k v (inv x) =
                      inv(tr_arith_fin_place_abv k v x)) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> tr_arith_fin_place_abv k v (x / y) =
                        tr_arith_fin_place_abv k v x /
                        tr_arith_fin_place_abv k v y) /\
             (!x n. x IN ring_carrier k
                    ==> tr_arith_fin_place_abv k v (x pow n) =
                        tr_arith_fin_place_abv k v x pow n) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> tr_arith_fin_place_abv k v (x + y) <=
                        max (tr_arith_fin_place_abv k v x)
                            (tr_arith_fin_place_abv k v y)) /\
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                    ==> tr_arith_fin_place_abv k v (x - y) <=
                        max (tr_arith_fin_place_abv k v x)
                            (tr_arith_fin_place_abv k v y)) /\
             (!x. x IN ring_carrier(ring_of_integers k)
                  ==> tr_arith_fin_place_abv k v x <= &1) /\
             (!n. tr_arith_fin_place_abv k v (Cx(real_of_int n)) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_INT_CLOSED) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC `f = tr_arith_fin_place_abv (k:complex ring) v` THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL [`k:complex ring`; `f:complex->real`] th))
   [ABSOLUTE_VALUE_POS; ABSOLUTE_VALUE_EQ_0; ABSOLUTE_VALUE_1;
    ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV;
    ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers k) ==> (f:complex->real) x <= &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LE_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_SPECTRAL_FIELD_INV];
    ASM_MESON_TAC[BEAL_SPECTRAL_FIELD_INV];
    ASM_SMT_TAC[complex_sub]]);;

(* ------------------------------------------------------------------------- *)
(* (2) The Galois group against the complex embeddings.                      *)
(* ------------------------------------------------------------------------- *)

(* An element of the Galois group is a ring homomorphism and a bijection of  *)
(* k, and maps the integers of k to integers                                 *)
let BEAL_SPECTRAL_GAL_HOM = prove
 (`!k ta.
        beal_spectral_field k /\
        ta IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism (k,complex_ring) ta /\
            (!x. x IN ring_carrier k ==> ta x IN ring_carrier k) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> ta x IN ring_carrier(ring_of_integers k)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\ ta x = ta y
                   ==> x = y) /\
            (!y. y IN ring_carrier k ==> ?x. x IN ring_carrier k /\ ta x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES];
    ASM SET_TAC[];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (3) The Galois hypothesis of the inequality in elementary form: an        *)
(* embedding that maps k into itself is an automorphism; Galois iff every    *)
(* embedding does; then the embeddings are the restrictions of the group     *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* A ring homomorphism from k to C fixes the prime subfield *)
let BEAL_SPECTRAL_EMB_FIXES = prove
 (`!k sg. beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg
          ==> !x. x IN ring_carrier(subfield_generated k {}) ==> sg x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_spectral_field] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[BRIDGE_NF_PRIME_SUBFIELD; COMPLEX_PRIME_SUBFIELD;
              FORALL_IN_GSPEC] THEN
  ASM_SMT_TAC[BRIDGE_NF_HOM_CLAUSES]);;

(* A complex embedding that maps k into itself is an automorphism of k *)
let BEAL_SPECTRAL_EMB_AUTOMORPHISM = prove
 (`!k sg. beal_spectral_field k /\ sg IN complex_embeddings k /\
          (!z. z IN ring_carrier k ==> sg z IN ring_carrier k)
          ==> ring_automorphism k sg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_spectral_field] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`I:complex->complex`;
    `subfield_generated (subfield_generated complex_ring t) {}`;
    `subfield_generated complex_ring t`]
    RING_AUTOMORPHISM_OF_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring t`; `sg:complex->complex`]
    COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; number_field];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[ring_monomorphism;
      RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[BRIDGE_NF_PRIME_SUBFIELD; COMPLEX_PRIME_SUBFIELD;
                FORALL_IN_GSPEC; I_THM] THEN
    ASM_SMT_TAC[BRIDGE_NF_HOM_CLAUSES]]);;

(* Galois, for a field inside C: every embedding maps k to k *)
let BEAL_SPECTRAL_GALOIS_IFF = prove
 (`!k. beal_spectral_field k
       ==> (galois_extension (subfield_generated k {},k) I <=>
            !sg z. sg IN complex_embeddings k /\ z IN ring_carrier k
                   ==> sg z IN ring_carrier k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (I:complex->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_spectral_field; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  REWRITE_TAC[galois_extension] THEN
  MP_TAC(ISPECL
   [`I:complex->complex`; `I:complex->complex`;
    `subfield_generated (k:complex ring) {}`; `k:complex ring`;
    `complex_ring`]
   NORMAL_EXTENSION_EQ_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[I_THM; IMAGE_I; SEPARABLE_EXTENSION_CHAR0;
    RING_CHAR_SUBFIELD_GENERATED] THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg:complex->complex`) THEN
    SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (sg:complex->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `sg IN complex_embeddings (k:complex ring)` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC BEAL_SPECTRAL_EMB_FIXES THEN ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_RESTRICTION) THEN
    DISCH_THEN(X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`k:complex ring`; `g':complex->complex`]
      BEAL_SPECTRAL_EMB_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM SET_TAC[]]);;

(* A bijection of a set, continued by the identity, permutes the set *)
let BEAL_SPECTRAL_PERMUTES_EXTEND = prove
 (`!(g:complex->complex) c.
        IMAGE g c = c /\
        (!x y. x IN c /\ y IN c /\ g x = g y ==> x = y)
        ==> (\z. if z IN c then g z else z) permutes c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:complex. x IN c ==> g x IN c) /\
    (!y:complex. y IN c ==> ?x. x IN c /\ g x = y)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[permutes; EXISTS_UNIQUE_THM] THEN
  ASM_SMT_TAC[]);;

(* For a Galois field every complex embedding is the restriction of an       *)
(* element of the Galois group                                               *)
let BEAL_SPECTRAL_GAL_OF_EMBEDDING = prove
 (`!k sg.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        sg IN complex_embeddings k
        ==> ?ta. ta IN group_carrier
                        (galois_group (subfield_generated k {},k) I) /\
                 !x. x IN ring_carrier k ==> ta x = sg x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_GALOIS_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `\z:complex. if z IN ring_carrier k then sg z else z` THEN
  SIMP_TAC[IN_GALOIS_GROUP; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_PERMUTES_EXTEND; ring_automorphism;
     RING_ISOMORPHISM; BEAL_SPECTRAL_EMB_AUTOMORPHISM];
    ASM_SMT_TAC[RING_AUTOMORPHISM_EQ; BEAL_SPECTRAL_EMB_AUTOMORPHISM];
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_SPECTRAL_EMB_FIXES) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `sg IN complex_embeddings (k:complex ring)` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* (4) The existence of the embeddings at the finite places.                 *)
(* ------------------------------------------------------------------------- *)

(* The absolute value of a finite place extends to the algebraic numbers.    *)
(* No Galois hypothesis: it is BEAL_PLACE_ABS_EMB_EXTEND of                  *)
(* Beal/beal_lib_place_abs.ml at the identity embedding.                     *)
let BEAL_SPECTRAL_PLACE_EMB_EXISTS = prove
 (`!k. beal_spectral_field k ==> ?emb. beal_spectral_place_emb k emb`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (k,algebraic_numbers) (\x:complex. x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_homomorphism; BEAL_SPECTRAL_FIELD_CLAUSES; SUBSET;
      FORALL_IN_IMAGE; ALGEBRAIC_NUMBERS; BEAL_SPECTRAL_FIELD_ALGEBRAIC];
    ALL_TAC] THEN
  REWRITE_TAC[beal_spectral_place_emb] THEN
  SUBGOAL_THEN
   `!v. ?f. v IN tr_arith_fin_place k
            ==> beal_pabs (tr_arith_fin_place_res_prime k v) f /\
                (!x. x IN ring_carrier k
                     ==> f x = tr_arith_fin_place_abv k v x)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_EXTEND; beal_place_abs_emb];
    REWRITE_TAC[SKOLEM_THM]]);;

type_invention_error := false;;
