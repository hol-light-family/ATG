(* ========================================================================= *)
(* Library file of the measurement calculus: an embedding of a number field  *)
(* at a finite place is an embedding into the algebraic numbers together     *)
(* with an ABSOLUTE VALUE on the algebraic numbers that extends the absolute *)
(* value of the place: a pair (e,f) with beal_place_abs_emb k v e f.         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The target is the field algebraic_numbers (ANT/algebraic_numbers.ml)    *)
(*   measured by an absolute value f with beal_pabs p f                      *)
(*   (Beal/beal_cyclic_jets.ml: p prime, f a nonarchimedean absolute value   *)
(*   on the algebraic numbers, f(p) = 1/p). The number field is k:K ring     *)
(*   with number_field k, over a type variable K as everywhere in the        *)
(*   calculus, so the ring homomorphism e:K->complex of k into the algebraic *)
(*   numbers is part of the datum: the image of x is e x, measured by f, and *)
(*   f (e x) = tr_arith_fin_place_abv k v x (BEAL_PLACE_ABS_EMB_NORM).       *)
(* - The pair (e,f) is DATA: the statements that use an embedding at v hold  *)
(*   for every pair with beal_place_abs_emb k v e f (as the spectral         *)
(*   inequality is stated for every family emb with                          *)
(*   beal_spectral_place_emb k emb, Beal/beal_spectral.ml). For a number     *)
(*   field inside the complex numbers e is the identity:                     *)
(*   BEAL_PLACE_ABS_EMB_ID, whose hypotheses are beal_spectral_field k and   *)
(*   the conjunct of beal_spectral_place_emb k emb at v, with f = emb v.     *)
(* - The predicate contains the typing of its parameters (number_field k,    *)
(*   v IN tr_arith_fin_place k), as beal_sm_scaled_model does.               *)
(*                                                                           *)
(* The three main statements, with their proofs.                             *)
(* BEAL_PLACE_ABS_EMB_EXTEND. For every ring homomorphism e of k into the    *)
(*   algebraic numbers and every finite place v there is f. (Extension of    *)
(*   the absolute value of a place to the algebraic closure.) Proof: the     *)
(*   Chevalley extension theorem (VALUATION_SUBRING_DOMINATES,               *)
(*   ANT/valuation_ring.ml) gives a valuation subring of the algebraic       *)
(*   numbers that contains the image of the integers of k and whose maximal  *)
(*   ideal meets that image in the image of v. It lies over the residue      *)
(*   prime, so it is the closed unit ball of an absolute value f above that  *)
(*   prime (ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE,                      *)
(*   ANT/valuation_rank_one.ml). f o e is the absolute value of a place of   *)
(*   k (TR_ARITH_P_PLACE_EXISTS_ABV_EQ, Tensor/tr_arith_place_value.ml), and *)
(*   its prime, the set of the integers z of k with f (e z) < 1, is v,       *)
(*   because the maximal ideal of the valuation ring is the open unit ball   *)
(*   (BEAL_PLACE_ABS_MAXIMAL_IDEAL).                                         *)
(* BEAL_PLACE_ABS_EMB_EXISTS. Every finite place has an embedding. From      *)
(*   BEAL_PLACE_ABS_EMB_EXTEND and an embedding of k into the algebraic      *)
(*   numbers: a homomorphism of the prime subfield                           *)
(*   (PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) extended to k                      *)
(*   (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM, Library/fieldtheory.ml).        *)
(* BEAL_PLACE_ABS_EMB_CONJUGATE. Two embeddings (e,f), (e',f') at the same   *)
(*   place differ by a ring homomorphism s of the algebraic numbers into     *)
(*   themselves: s o e = e' on k and f' o s = f. (The group of the algebraic *)
(*   numbers over e(k) is transitive on the absolute values above a place of *)
(*   e(k).) Proof: e' o e^-1 extends to a homomorphism s0 of the algebraic   *)
(*   numbers into themselves (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM); f and  *)
(*   f' o s0 are absolute values that induce the absolute value of v         *)
(*   through e; BEAL_PLACE_ABS_TRANSITIVE gives g in the group of the        *)
(*   algebraic numbers over e(k) with f' o s0 o g = f; s = s0 o g.           *)
(*   The transitivity (Neukirch II.9.1, over the base k instead of Q): the   *)
(*   algebraic numbers are Galois over e(k)                                  *)
(*   (BEAL_PLACE_ABS_GALOIS_EXTENSION). In a finite Galois level l two       *)
(*   absolute values above v are the absolute values of two primes of l      *)
(*   above v (TR_ARITH_P_PLACE_EXISTS_ABV_EQ), these are conjugate           *)
(*   (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE, ANT/nf_decomposition.ml) and     *)
(*   the absolute value follows the prime (TR_ARITH_FIN_PLACE_ABV_COMAP):    *)
(*   BEAL_PLACE_ABS_FINITE_LEVEL. The sets of these group elements at the    *)
(*   finite levels are compatible under restriction, so they have a common   *)
(*   lift by the compactness of the Krull topology                           *)
(*   (GALOIS_GROUP_COMPATIBLE_RESTRICTIONS of the file                       *)
(*   Multivariate/infinite_galois.ml).                                       *)
(*   The statement holds for every number field, every pair of embeddings    *)
(*   (no Galois hypothesis) and every finite place, ramified or not.         *)
(*   Neither the valuation subrings of the algebraic numbers over Q nor      *)
(*   their decomposition groups are used.                                    *)
(*                                                                           *)
(* Lemmas of the proofs (of general use):                                    *)
(*   BEAL_PLACE_ABS_ALGEBRAIC_EXTENSION, _GALOIS_EXTENSION (the algebraic    *)
(*   numbers over an embedded number field), _COMPOSE (a nonarchimedean      *)
(*   absolute value pulled back along a monomorphism), _FINITE_LEVEL,        *)
(*   _TRANSITIVE, _MAXIMAL_IDEAL.                                            *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_jets.ml (beal_pabs); of the prelude:             *)
(* Tensor/tr_arith_place_defs.ml, Tensor/tr_arith_place_value.ml,            *)
(* ANT/algebraic_numbers.ml, ANT/valuation_ring.ml, ANT/nf_decomposition.ml, *)
(* Library/galois.ml, Library/fieldtheory.ml; and two library files that the *)
(* prelude does not load: Multivariate/infinite_galois.ml and                *)
(* ANT/valuation_rank_one.ml.                                                *)
(* Used in Beal/beal_scaled_model_padic.ml (BEAL_PLACE_ABS_EMB_CONJUGATE;    *)
(* BEAL_PLACE_ABS_EMB_OF_ABV for the absolute value that a laboratory        *)
(* induces on the algebraic numbers) and in                                  *)
(* Beal/beal_spectral_support_field.ml (BEAL_PLACE_ABS_EMB_EXTEND at the     *)
(* identity embedding gives BEAL_SPECTRAL_PLACE_EMB_EXISTS).                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_jets.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An embedding at a finite place: an embedding into the algebraic numbers   *)
(* and an absolute value on them above the place.                            *)
(* ------------------------------------------------------------------------- *)

(* The predicate on the pair (e,f) *)
let beal_place_abs_emb = new_definition
 `beal_place_abs_emb (k:K ring) (v:K->bool) (e:K->complex)
                     (f:complex->real) <=>
    number_field k /\
    v IN tr_arith_fin_place k /\
    ring_homomorphism (k,algebraic_numbers) e /\
    beal_pabs (tr_arith_fin_place_res_prime k v) f /\
    (!x. x IN ring_carrier k ==> f (e x) = tr_arith_fin_place_abv k v x)`;;

(* The components (projections of the definition) *)
let BEAL_PLACE_ABS_EMB_NUMBER_FIELD = prove
 (`!(k:K ring) v e f. beal_place_abs_emb k v e f ==> number_field k`,
  SIMP_TAC[beal_place_abs_emb]);;

let BEAL_PLACE_ABS_EMB_FIN_PLACE = prove
 (`!(k:K ring) v e f.
        beal_place_abs_emb k v e f ==> v IN tr_arith_fin_place k`,
  SIMP_TAC[beal_place_abs_emb]);;

(* The embedding is a ring homomorphism *)
let BEAL_PLACE_ABS_EMB_HOM = prove
 (`!(k:K ring) v e f.
        beal_place_abs_emb k v e f
        ==> ring_homomorphism (k,algebraic_numbers) e`,
  SIMP_TAC[beal_place_abs_emb]);;

(* The image of an element of k is an algebraic number *)
let BEAL_PLACE_ABS_EMB_ALGEBRAIC = prove
 (`!(k:K ring) v e f x.
        beal_place_abs_emb k v e f /\ x IN ring_carrier k
        ==> e x IN ring_carrier algebraic_numbers`,
  REWRITE_TAC[beal_place_abs_emb; ring_homomorphism] THEN SET_TAC[]);;

(* The absolute value is above the residue prime of the place *)
let BEAL_PLACE_ABS_EMB_PABS = prove
 (`!(k:K ring) v e f.
        beal_place_abs_emb k v e f
        ==> beal_pabs (tr_arith_fin_place_res_prime k v) f`,
  SIMP_TAC[beal_place_abs_emb]);;

let BEAL_PLACE_ABS_EMB_NORM = prove
 (`!(k:K ring) v e f x.
        beal_place_abs_emb k v e f /\ x IN ring_carrier k
        ==> f (e x) = tr_arith_fin_place_abv k v x`,
  SIMP_TAC[beal_place_abs_emb]);;

(* A nonarchimedean absolute value on the algebraic numbers that induces the *)
(* absolute value of v through e is an embedding at v: the value at the      *)
(* residue prime is automatic (for the builders)                             *)
let BEAL_PLACE_ABS_EMB_OF_ABV = prove
 (`!(k:K ring) v e f.
        number_field k /\ v IN tr_arith_fin_place k /\
        ring_homomorphism (k,algebraic_numbers) e /\
        nonarchimedean_absolute_value algebraic_numbers f /\
        (!x. x IN ring_carrier k ==> f (e x) = tr_arith_fin_place_abv k v x)
        ==> beal_place_abs_emb k v e f`,
  ASM_SMT_TAC[beal_place_abs_emb; beal_pabs; TR_ARITH_FIN_PLACE_RES_PRIME;
    RING_HOMOMORPHISM_RING_OF_NUM; ALGEBRAIC_NUMBERS_ARITH; RING_OF_NUM;
    TR_ARITH_FIN_PLACE_ABV_RES_PRIME]);;

(* For a number field inside the complex numbers the embedding is the        *)
(* identity (the hypotheses: beal_spectral_field k, and the conjunct at v of *)
(* beal_spectral_place_emb k emb for f = emb v; Beal/beal_spectral.ml)       *)
let BEAL_PLACE_ABS_EMB_ID = prove
 (`!k v f.
        number_field k /\ (?t. k = subfield_generated complex_ring t) /\
        v IN tr_arith_fin_place k /\
        beal_pabs (tr_arith_fin_place_res_prime k v) f /\
        (!x. x IN ring_carrier k ==> f x = tr_arith_fin_place_abv k v x)
        ==> beal_place_abs_emb k v (\x. x) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,algebraic_numbers) (\x:complex. x)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP NUMBER_FIELD_SUBFIELD_OF_ALGEBRAIC_NUMBERS) THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED; SUBSET;
      FORALL_IN_IMAGE; GSYM SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ASM_SMT_TAC[beal_place_abs_emb]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs (prefix BEAL_PLACE_ABS_).                            *)
(* The algebraic numbers over an embedded number field.                      *)
(* ------------------------------------------------------------------------- *)

(* The algebraic numbers are algebraic over every embedded number field *)
let BEAL_PLACE_ABS_ALGEBRAIC_EXTENSION = prove
 (`!(k:K ring) e.
        number_field k /\ ring_homomorphism (k,algebraic_numbers) e
        ==> algebraic_extension (k,algebraic_numbers) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_monomorphism (k:K ring,algebraic_numbers) e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension;
                  FIELD_ALGEBRAIC_NUMBERS] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphism (subfield_generated (k:K ring) {},
                      subfield_generated algebraic_numbers {}) e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:K->complex`; `subfield_generated (k:K ring) {}`;
                   `algebraic_numbers`] RING_ISOMORPHISM_ONTO_IMAGE) THEN
    ASM_SMT_TAC[PRIME_SUBFIELD_MONOMORPHIC_IMAGE; ring_image;
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
      RING_MONOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`I:K->K`; `e:K->complex`; `subfield_generated (k:K ring) {}`;
    `k:K ring`; `algebraic_numbers`; `x:complex`]
   ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[I_O_ID; ring_monomorphism; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
    I_THM; ALGEBRAIC_OVER_ISOMORPHIC_IMAGE;
    ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS; algebraic_extension]);;

(* ... and Galois over it *)
let BEAL_PLACE_ABS_GALOIS_EXTENSION = prove
 (`!(k:K ring) e.
        number_field k /\ ring_homomorphism (k,algebraic_numbers) e
        ==> galois_extension (k,algebraic_numbers) e`,
  ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION;
    BEAL_PLACE_ABS_ALGEBRAIC_EXTENSION;
    ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS; number_field]);;

(* A nonarchimedean absolute value pulls back along a monomorphism *)
let BEAL_PLACE_ABS_COMPOSE = prove
 (`!(k:A ring) (l:B ring) h f.
        ring_monomorphism (k,l) h /\ nonarchimedean_absolute_value l f
        ==> nonarchimedean_absolute_value k (\x. f (h x))`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MONOMORPHISM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The finite level: in a finite Galois extension l of the number field k    *)
(* two absolute values that induce the absolute value of the place v on k    *)
(* differ by an element of the Galois group.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PLACE_ABS_FINITE_LEVEL = prove
 (`!(k:K ring) (l:B ring) h v w w'.
        number_field k /\ v IN tr_arith_fin_place k /\
        number_field l /\ galois_extension (k,l) h /\
        nonarchimedean_absolute_value l w /\
        nonarchimedean_absolute_value l w' /\
        (!x. x IN ring_carrier k ==> w (h x) = tr_arith_fin_place_abv k v x) /\
        (!x. x IN ring_carrier k ==> w' (h x) = tr_arith_fin_place_abv k v x)
        ==> ?t. t IN group_carrier (galois_group (k,l) h) /\
                !x. x IN ring_carrier l ==> w' (t x) = w x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:B->real) (ring_of_num l p) = inv(&p) /\
    (w':B->real) (ring_of_num l p) = inv(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_OF_NUM;
     TR_ARITH_FIN_PLACE_ABV_RES_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `w':B->real`]
    TR_ARITH_P_PLACE_EXISTS_ABV_EQ) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `w:B->real`]
    TR_ARITH_P_PLACE_EXISTS_ABV_EQ) THEN
  ASM_REWRITE_TAC[tr_arith_p_place; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `P':B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) (v:K->bool) /\ ~(v = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) (P:B->bool) /\
    prime_ideal (ring_of_integers l) (P':B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(v:K->bool) IN tr_arith_fin_place k`;
      `(P:B->bool) IN tr_arith_fin_place l`;
      `(P':B->bool) IN tr_arith_fin_place l`] THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:K->B) v SUBSET P /\ IMAGE (h:K->B) v SUBSET P'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
   ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; RING_OF_INTEGERS_SUBSET;
     PRIME_IDEAL_IMP_SUBSET; RING_HOMOMORPHISM_RING_OF_INTEGERS;
     RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:K->B`; `k:K ring`; `l:B ring`; `v:K->bool`;
                 `P:B->bool`; `P':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [CONJUNCT1 GALOIS_GROUP]) THEN
  REWRITE_TAC[IN_ELIM_THM; ring_automorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `t:B->B`; `P':B->bool`; `x:B`]
    TR_ARITH_FIN_PLACE_ABV_COMAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `tr_arith_fin_place_comap l (t:B->B) P' = P`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[tr_arith_fin_place_comap] THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `P:B->bool`]
    PRIME_IDEAL_IMP_SUBSET) THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_SUBSET) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `IMAGE (t:B->B) P = P'` THEN
  UNDISCH_TAC
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ (t:B->B) x = t y
          ==> x = y` THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The group of the algebraic numbers over an embedded number field is       *)
(* transitive on the absolute values that induce the absolute value of a     *)
(* finite place (Neukirch II.9.1 relative to k): the elements of the finite  *)
(* levels (BEAL_PLACE_ABS_FINITE_LEVEL) are compatible under restriction and *)
(* lift by the compactness of the Krull topology                             *)
(* (GALOIS_GROUP_COMPATIBLE_RESTRICTIONS).                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_PLACE_ABS_TRANSITIVE = prove
 (`!(k:K ring) v e f f'.
        number_field k /\ v IN tr_arith_fin_place k /\
        ring_homomorphism (k,algebraic_numbers) e /\
        nonarchimedean_absolute_value algebraic_numbers f /\
        nonarchimedean_absolute_value algebraic_numbers f' /\
        (!x. x IN ring_carrier k ==> f (e x) = tr_arith_fin_place_abv k v x) /\
        (!x. x IN ring_carrier k ==> f' (e x) = tr_arith_fin_place_abv k v x)
        ==> ?g. g IN group_carrier (galois_group (k,algebraic_numbers) e) /\
                !x. x IN ring_carrier algebraic_numbers ==> f' (g x) = f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PLACE_ABS_GALOIS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`e:K->complex`; `k:K ring`; `algebraic_numbers`;
    `\E. {t | t IN group_carrier
                 (galois_group
                   (k:K ring,subfield_generated algebraic_numbers E) e) /\
              !x. x IN E ==> (f':complex->real) (t x) = f x}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN CONJ_TAC THENL
     [X_GEN_TAC `E:complex->bool` THEN
      REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
        BEAL_PLACE_ABS_FINITE_LEVEL;
        NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED;
        NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; NUMBER_FIELD_FINITE_EXTENSION];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`E:complex->bool`; `E':complex->bool`] THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `t:complex->complex` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[]] THEN
    MP_TAC(ISPECL
     [`e:K->complex`; `k:K ring`; `subfield_generated algebraic_numbers E'`;
      `E:complex->bool`] GALOIS_GROUP_RESTRICTION_NORMAL) THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN;
      CARRIER_SUBFIELD_GENERATED_SUBFIELD; GALOIS_IMP_NORMAL_EXTENSION;
      FINITE_IMP_FIELD_EXTENSION; SUBFIELD_OF_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The maximal ideal of a valuation ring that is the closed unit ball of an  *)
(* absolute value is the open unit ball.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PLACE_ABS_MAXIMAL_IDEAL = prove
 (`!(k:A ring) V m f.
        valuation_subring k V /\ maximal_ideal (subring_generated k V) m /\
        absolute_value k f /\
        (!x. x IN ring_carrier k ==> (x IN V <=> f x <= &1))
        ==> !x. x IN ring_carrier k ==> (x IN m <=> f x < &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[valuation_subring; ABSOLUTE_VALUE_0; RING_INV;
    ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_POS_LT; REAL_INV_1_LT; REAL_INV_LE_1]);;

(* ------------------------------------------------------------------------- *)
(* Existence and conjugacy of the embeddings at a place.                     *)
(* ------------------------------------------------------------------------- *)

(* The absolute value of a finite place extends to the algebraic numbers     *)
(* along every embedding of the number field                                 *)
let BEAL_PLACE_ABS_EMB_EXTEND = prove
 (`!(k:K ring) v e.
        number_field k /\ v IN tr_arith_fin_place k /\
        ring_homomorphism (k,algebraic_numbers) e
        ==> ?f. beal_place_abs_emb k v e f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_monomorphism (k:K ring,algebraic_numbers) e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) (v:K->bool) /\ ~(v = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the image of the integers of k, and the image of the prime *)
  ABBREV_TAC
   `a = IMAGE (e:K->complex) (ring_carrier (ring_of_integers k))` THEN
  SUBGOAL_THEN `(a:complex->bool) subring_of algebraic_numbers`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_HOMOMORPHIC_IMAGE; RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (ring_of_integers (k:K ring),
                      subring_generated algebraic_numbers a) e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_IMAGE; ring_image;
     RING_OF_INTEGERS_SUBRING; RING_MONOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (subring_generated algebraic_numbers a)
                (IMAGE (e:K->complex) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ; PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  (* Chevalley: a valuation subring above it *)
  MP_TAC(ISPECL [`algebraic_numbers`; `a:complex->bool`;
                 `IMAGE (e:K->complex) v`] VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[FIELD_ALGEBRAIC_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:complex->bool`
   (X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          (e:K->complex) x = e y ==> x = y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (ring_of_integers (k:K ring)) SUBSET ring_carrier k /\
    (v:K->bool) SUBSET ring_carrier (ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_SUBSET; PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (ring_of_integers (k:K ring))
        ==> ((e:K->complex) z IN m <=> z IN v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:K->complex) z IN m <=> e z IN a INTER m`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "a" THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* it lies over the residue prime: its absolute value *)
  SUBGOAL_THEN
   `!n. ring_of_int algebraic_numbers n IN m <=> &p divides n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INT; RING_OF_INTEGERS;
     TR_ARITH_FIN_PLACE_INT_CAST_MEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`algebraic_numbers`; `V:complex->bool`; `m:complex->bool`;
                 `p:num`] ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[RING_CHAR_ALGEBRAIC_NUMBERS;
                  ALGEBRAIC_EXTENSION_ALGEBRAIC_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1)))) THEN
  EXISTS_TAC `f:complex->real` THEN
  MATCH_MP_TAC BEAL_PLACE_ABS_EMB_OF_ABV THEN ASM_REWRITE_TAC[] THEN
  (* f o e is the absolute value of a place of k, and that place is v *)
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `\x:K. (f:complex->real) (e x)`]
    TR_ARITH_P_PLACE_EXISTS_ABV_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PLACE_ABS_COMPOSE];
      ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_arith_p_place; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `P1:K->bool = v` SUBST_ALL_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(P1:K->bool) SUBSET ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(P1:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM; PRIME_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; BEAL_PLACE_ABS_MAXIMAL_IDEAL;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; RING_HOMOMORPHISM_IN_CARRIER]);;

(* Every finite place has an embedding *)
let BEAL_PLACE_ABS_EMB_EXISTS = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> ?e f. beal_place_abs_emb k v e f`,
  ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_EXTEND; NUMBER_FIELD_IMP_FIELD; number_field;
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS; FIELD_ALGEBRAIC_NUMBERS;
    RING_CHAR_ALGEBRAIC_NUMBERS; ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM;
    FINITE_IMP_ALGEBRAIC_EXTENSION;
    ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS]);;

(* Two embeddings at the same place differ by a ring homomorphism of the     *)
(* algebraic numbers that carries one absolute value to the other            *)
let BEAL_PLACE_ABS_EMB_CONJUGATE = prove
 (`!(k:K ring) v e f e' f'.
        beal_place_abs_emb k v e f /\ beal_place_abs_emb k v e' f'
        ==> ?s. ring_homomorphism (algebraic_numbers,algebraic_numbers) s /\
                (!x. x IN ring_carrier k ==> s (e x) = e' x) /\
                (!x. x IN ring_carrier algebraic_numbers
                     ==> f' (s x) = f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_place_abs_emb; beal_pabs] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `algebraic_numbers`; `algebraic_numbers`; `e:K->complex`;
    `e':K->complex`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[BEAL_PLACE_ABS_ALGEBRAIC_EXTENSION;
               ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `e:K->complex`; `f:complex->real`;
    `\x:complex. (f':complex->real) (s0 x)`] BEAL_PLACE_ABS_TRANSITIVE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_COMPOSE; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
      FIELD_ALGEBRAIC_NUMBERS; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [CONJUNCT1 GALOIS_GROUP]) THEN
  REWRITE_TAC[IN_ELIM_THM; ring_automorphism] THEN STRIP_TAC THEN
  EXISTS_TAC `(s0:complex->complex) o (g:complex->complex)` THEN
  ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_COMPOSE;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

type_invention_error := false;;
