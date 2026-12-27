(* ========================================================================= *)
(* Frobenius and restriction: almost all rational primes are unramified; at  *)
(* an unramified place of a Galois number field there is exactly one         *)
(* arithmetic Frobenius; it agrees with a relative arithmetic Frobenius      *)
(* over a subfield where the place below has inertia degree one; and it      *)
(* fixes an embedded subfield iff the restricted place has absolute inertia  *)
(* degree one. There is no K = Q version of this file.                       *)
(*                                                                           *)
(* Encoding (RH/erh_primes_frob.ml and Tensor/tr_arith_place_defs.ml):       *)
(*  - The Galois field is a number field with                                *)
(*    galois_extension (subfield_generated k {},k) I, for k:A ring in the    *)
(*    one-field statements and l:B ring in the two-field statements, where   *)
(*    the other field is k:A ring with an embedding i:A->B,                  *)
(*    ring_homomorphism(k,l) i. The Galois elements g, h are elements of     *)
(*    group_carrier(galois_group (subfield_generated l {},l) I); the         *)
(*    Frobenius condition is erh_primes_is_frob.                             *)
(*  - The place below P is tr_arith_fin_place_comap k i P; its absolute      *)
(*    inertia degree is tr_arith_fin_place_f k of it.                        *)
(*  - For almost all primes: the set of primes p where the property fails    *)
(*    is FINITE.                                                             *)
(*  - ERH_PRIMES_IS_FROB_EQ_RELATIVE: the relative element is                *)
(*    x IN group_carrier(galois_group(k,l) i); that x is an arithmetic       *)
(*    Frobenius at P over k is stated explicitly: x y - y^N(P below) is in   *)
(*    P for the integers y of l, with N the ideal_norm of the place below;   *)
(*    this is the last conjunct of erh_hecke_is_frob of                      *)
(*    RH/erh_hecke_cft.ml. That l is Galois over k is not a hypothesis (it   *)
(*    follows from the Galois hypothesis over Q,                             *)
(*    ERH_PRIMES_FROB_RESTRICT_GALOIS_REL, and is not needed).               *)
(*                                                                           *)
(* Proof. The Frobenius elements of ANT/nf_decomposition.ml                  *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_Q: the unique arithmetic Frobenius at an  *)
(* unramified prime; NUMBER_FIELD_FROBENIUS_ELEMENT for the relative one),   *)
(* NUMBER_FIELD_FINITE_RAMIFIED_PRIMES (ANT/ramification.ml), the tower law  *)
(* for ramification indices NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q, and     *)
(* the fixed residue field criterion ERH_PRIMES_POW_FIXED_IFF of             *)
(* RH/erh_primes_frob_api.ml. Auxiliary lemmas:                              *)
(* ERH_PRIMES_FROB_RESTRICT_FROB_Q (the Frobenius over Q as a frobenius      *)
(* element), _MONO (embeddings of number fields are injective), _GALOIS_REL  *)
(* (l Galois over Q is Galois over any embedded k), _NORM_COMAP (the norm    *)
(* of a degree-one place below is the residue prime).                        *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/galois.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "RH/erh_primes_frob_api.ml";;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Almost all primes are unramified.                                         *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_EVENTUALLY_UNRAMIFIED = prove
 (`!k:A ring.
        number_field k
        ==> FINITE {p | prime p /\
                        ~(!P. P IN tr_arith_p_place k p
                              ==> tr_arith_fin_place_e k P = 1)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_FINITE_RAMIFIED_PRIMES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_FORALL_THM; NOT_IMP] THEN
  X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `P:A->bool` THEN
  SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k /\
                tr_arith_fin_place_res_prime k P = p`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_ARITH_MEM_P_PLACES]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME_MEM) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_E_POS) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
  UNDISCH_TAC `~(tr_arith_fin_place_e (k:A ring) P = 1)` THEN
  SIMP_TAC[tr_arith_fin_place; tr_arith_fin_place_e; IN_ELIM_THM] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Existence and uniqueness of the Frobenius.                                *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_FROB_RESTRICT_FROB_Q = prove
 (`!(k:A ring) P.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        P IN tr_arith_fin_place k /\ tr_arith_fin_place_e k P = 1
        ==> !g. g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
                erh_primes_is_frob k P g <=>
                g = frobenius_element(subfield_generated k {},k) I
                      (ring_of_integers k) P`,
  ASM_SIMP_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_Q; TR_ARITH_FIN_PLACE_RES_PRIME_MEM;
    TR_ARITH_FIN_PLACE_RES_PRIME; tr_arith_fin_place; tr_arith_fin_place_e; IN_ELIM_THM;
    erh_primes_is_frob]);;

let ERH_PRIMES_IS_FROB_UNIQUE = prove
 (`!(k:A ring) P (g:A->A) h.
        number_field k /\ galois_extension(subfield_generated k {},k) I /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        h IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        erh_primes_is_frob k P g /\ erh_primes_is_frob k P h
        ==> g = h`,
  ASM_SMT_TAC[ERH_PRIMES_FROB_RESTRICT_FROB_Q; erh_primes_is_frob]);;

(* ------------------------------------------------------------------------- *)
(* Agreement with a relative Frobenius.                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_FROB_RESTRICT_MONO = prove
 (`!(k:A ring) (l:B ring) (i:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i
        ==> ring_monomorphism(k,l) i`,
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
    RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL]);;

let ERH_PRIMES_FROB_RESTRICT_GALOIS_REL = prove
 (`!(k:A ring) (l:B ring) (i:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I
        ==> galois_extension(k,l) i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_FROB_RESTRICT_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `i:A->B`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `l:B ring`] GALOIS_EXTENSION_INTERMEDIATE) THEN
  ASM_SMT_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
    field_extension; GALOIS_EXTENSION_EQ_IMAGE; SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
      RING_MONOMORPHISM_FROM_SUBRING_GENERATED;
    IMAGE_I; PRIME_SUBFIELD_MONOMORPHIC_IMAGE; number_field]);;

let ERH_PRIMES_FROB_RESTRICT_NORM_COMAP = prove
 (`!(k:A ring) (l:B ring) (i:A->B) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        P IN tr_arith_fin_place l /\
        tr_arith_fin_place_f k (tr_arith_fin_place_comap k i P) = 1
        ==> ideal_norm (ring_of_integers k) (tr_arith_fin_place_comap k i P) =
            tr_arith_fin_place_res_prime l P`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_COMAP_IN; TR_ARITH_FIN_PLACE_ABS_NORM_EQ;
    TR_ARITH_FIN_PLACE_RES_PRIME_COMAP; EXP_1]);;

let ERH_PRIMES_IS_FROB_EQ_RELATIVE = prove
 (`!(k:A ring) (l:B ring) (i:A->B) P (g:B->B) x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        g IN group_carrier(galois_group(subfield_generated l {},l) I) /\
        erh_primes_is_frob l P g /\
        tr_arith_fin_place_f k (tr_arith_fin_place_comap k i P) = 1 /\
        x IN group_carrier(galois_group(k,l) i) /\
        (!y. y IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (x y)
                   (ring_pow l y
                      (ideal_norm (ring_of_integers k)
                         (tr_arith_fin_place_comap k i P))) IN P)
        ==> g = x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ERH_PRIMES_IS_FROB_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `P:B->bool`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `i:A->B`; `subfield_generated (l:B ring) {}`;
                   `k:A ring`; `l:B ring`] GALOIS_GROUP_ANTIMONO) THEN
    ASM_SMT_TAC[IMAGE_I; PRIME_SUBFIELD_MONOMORPHIC_IMAGE; NUMBER_FIELD_IMP_FIELD;
      ERH_PRIMES_FROB_RESTRICT_MONO; IMAGE_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[erh_primes_is_frob; ERH_PRIMES_FROB_RESTRICT_NORM_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius fixes an embedded subfield iff the place below has inertia  *)
(* degree one.                                                               *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_IS_FROB_FIXES_IFF = prove
 (`!(k:A ring) (l:B ring) (i:A->B) P (g:B->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        g IN group_carrier(galois_group(subfield_generated l {},l) I) /\
        erh_primes_is_frob l P g
        ==> ((!x. x IN ring_carrier k ==> g(i x) = i x) <=>
             tr_arith_fin_place_f k (tr_arith_fin_place_comap k i P) = 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [erh_primes_is_frob]) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`; `P:B->bool`] th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [TR_ARITH_FIN_PLACE_COMAP_IN; TR_ARITH_FIN_PLACE_RES_PRIME_COMAP] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM ERH_PRIMES_POW_FIXED_IFF] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_ARITH_FIN_PLACE_MEM_COMAP_AS_IDEAL] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_POW; RING_OF_INTEGERS];
      SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                                       MATCH_MP RING_HOMOMORPHISM_POW th;
                                       RING_POW]) THEN
      SUBGOAL_THEN `(i:A->B) y IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`]
      RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]];
    DISCH_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) (tr_arith_fin_place_comap (k:A ring) (i:A->B) P) /\
    ~(tr_arith_fin_place_comap k i P = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) P /\
    IMAGE i (tr_arith_fin_place_comap k i P) SUBSET P`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `tr_arith_fin_place_comap (k:A ring) (i:A->B) P IN tr_arith_fin_place k` THEN
    UNDISCH_TAC `(P:B->bool) IN tr_arith_fin_place l` THEN
    ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE;
      TR_ARITH_FIN_PLACE_MEM_COMAP_AS_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:A->B`; `k:A ring`; `l:B ring`;
                 `tr_arith_fin_place_comap (k:A ring) (i:A->B) P`; `P:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ERH_PRIMES_FROB_RESTRICT_GALOIS_REL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`;
                   `tr_arith_fin_place_comap (k:A ring) (i:A->B) P`; `P:B->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; tr_arith_fin_place_e; MULT_EQ_1];
    ALL_TAC] THEN
  ABBREV_TAC `x0 = frobenius_element (k,l) (i:A->B) (ring_of_integers l) P` THEN
  DISCH_THEN(MP_TAC o SPEC `x0:B->B` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`; `P:B->bool`; `g:B->B`;
                 `x0:B->B`] ERH_PRIMES_IS_FROB_EQ_RELATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `(x0:B->B) IN group_carrier(galois_group(k,l) (i:A->B))` THEN
  SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]]);;
