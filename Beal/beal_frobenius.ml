(* ========================================================================= *)
(* A choice of arithmetic Frobenius at a finite place of a number field: an  *)
(* element sg of the Galois group over Q with |sg x - x^p|_v < 1 for all     *)
(* integers x (p the residue characteristic of v); it exists when the field  *)
(* is Galois over Q.                                                         *)
(*                                                                           *)
(*   beal_frob k v             the chosen Frobenius at the place v of k      *)
(*   BEAL_FROB                 it is an element of the Galois group          *)
(*   BEAL_FROB_SPEC            its property, for k Galois over Q             *)
(*                                                                           *)
(* Encoding (Tensor/tr_arith_place_defs.ml).                                 *)
(* - The field is k:K ring with number_field k; a finite place is v with     *)
(*   v IN tr_arith_fin_place k (a nonzero prime ideal of the integers); its  *)
(*   absolute value is tr_arith_fin_place_abv k v, its residue               *)
(*   characteristic is tr_arith_fin_place_res_prime k v; an integer is       *)
(*   x IN ring_carrier(ring_of_integers k).                                  *)
(* - The Galois group over Q is                                              *)
(*     galois_group (subfield_generated k {},k) I : (K->K)group              *)
(*   (Library/galois.ml: the automorphisms of k as functions K->K that are   *)
(*   the identity outside the carrier; multiplication is composition o,      *)
(*   the inverse is inverse, the unit is I). That k is Galois over Q is      *)
(*   galois_extension (subfield_generated k {},k) I, as in ANT.              *)
(* - The choice is a conditional: the chosen element if one exists, the      *)
(*   unit I of the group otherwise. So beal_frob k v is ALWAYS an element of *)
(*   the Galois group (BEAL_FROB, no hypothesis); it is multiplied and       *)
(*   inverted in the group without assuming that the field is Galois.        *)
(* - frobenius_element (ANT/decomposition.ml) is another choice function     *)
(*   with a slightly different defining property (it also asks that the      *)
(*   prime is fixed, and the exponent is the size of the residue field of    *)
(*   the base); the theory of that file serves in the proof of               *)
(*   BEAL_FROB_SPEC.                                                         *)
(* Inputs: Tensor/tr_arith_place_defs.ml (through the prelude),              *)
(* ANT/numfield.ml, Library/galois.ml.                                       *)
(* The proof of BEAL_FROB_SPEC: the existence of an arithmetic Frobenius is  *)
(* DECOMPOSITION_GROUP_FROBENIUS_EXISTS (ANT/decomposition.ml; no            *)
(* ramification hypothesis) for the prime subfield inside k and the ring of  *)
(* integers (GALOIS_GROUP_RING_OF_INTEGERS), with the exponent computed as   *)
(* in NUMBER_FIELD_FROBENIUS_ELEMENT_Q of ANT/nf_decomposition.ml            *)
(* (IDEAL_NORM_RESIDUE_IMAGE, PRIME_SUBFIELD_IDEAL_NORM_INTEGER,             *)
(* RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL, NUMBER_FIELD_PRIME_IDEAL_ABOVE):   *)
(* BEAL_FROB_LEMMA_EXISTS; then TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF            *)
(* (Tensor/tr_arith_place_defs.ml: abv < 1 on integers is membership in v)   *)
(* and the choice in the definition.                                         *)
(* Used in Beal/beal_jet_bounds_jet_laws.ml,                                 *)
(* Beal/beal_jet_bounds_frobenius.ml (BEAL_FROB_SPEC),                       *)
(* Beal/beal_neutral_substitution.ml, Beal/beal_spectral_bound_markers.ml.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The choice of arithmetic Frobenius (the unit I if there is none) *)
let beal_frob = new_definition
 `beal_frob (k:K ring) (v:K->bool) =
    if ?sg. sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
            !x. x IN ring_carrier(ring_of_integers k)
                ==> tr_arith_fin_place_abv k v
                      (ring_sub k (sg x)
                         (ring_pow k x (tr_arith_fin_place_res_prime k v)))
                    < &1
    then @sg. sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
              !x. x IN ring_carrier(ring_of_integers k)
                  ==> tr_arith_fin_place_abv k v
                        (ring_sub k (sg x)
                           (ring_pow k x (tr_arith_fin_place_res_prime k v)))
                      < &1
    else I`;;

(* The choice is an element of the Galois group, for every k and v *)
let BEAL_FROB = prove
 (`!(k:K ring) v.
        beal_frob k v IN
        group_carrier(galois_group (subfield_generated k {},k) I)`,
  ASM_SMT_TAC[beal_frob; GROUP_ID; GALOIS_GROUP]);;

(* An arithmetic Frobenius exists at every finite place of a number field    *)
(* that is Galois over the rationals, ramified or not:                       *)
(* DECOMPOSITION_GROUP_FROBENIUS_EXISTS for the prime subfield, with the     *)
(* exponent computed as in NUMBER_FIELD_FROBENIUS_ELEMENT_Q.                 *)
let BEAL_FROB_LEMMA_EXISTS = prove
 (`!(k:K ring) v.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        v IN tr_arith_fin_place k
        ==> ?sg. sg IN group_carrier
                        (galois_group (subfield_generated k {},k) I) /\
                 !x. x IN ring_carrier(ring_of_integers k)
                     ==> ring_sub k (sg x)
                           (ring_pow k x (tr_arith_fin_place_res_prime k v))
                         IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN `prime (p:num)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_RES_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) p IN v` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_RES_PRIME_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:K ring)) v` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:K->bool) IN tr_arith_fin_place k` THEN
    SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`k:K ring`; `&p:int`]
    PRIME_SUBFIELD_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[RING_OF_INT_OF_NUM; INT_OF_NUM_EQ; PRIME_IMP_NZ; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (k:K ring) {}))
           {ring_of_num k p}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:K->K`; `subfield_generated k {}:K ring`; `k:K ring`;
                 `P0:K->bool`; `v:K->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FIELD_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I;
      SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`I:K->K`; `subfield_generated k {}:K ring`; `k:K ring`;
                 `P0:K->bool`; `v:K->bool`] IDEAL_NORM_RESIDUE_IMAGE) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; FIELD_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I;
      SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`I:K->K`; `subfield_generated k {}:K ring`; `k:K ring`;
                 `ring_of_integers k:K ring`; `v:K->bool`]
    DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN MESON_TAC[]);;

let BEAL_FROB_SPEC = prove
 (`!(k:K ring) v.
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        v IN tr_arith_fin_place k
        ==> !x. x IN ring_carrier(ring_of_integers k)
                ==> tr_arith_fin_place_abv k v
                      (ring_sub k (beal_frob k v x)
                         (ring_pow k x (tr_arith_fin_place_res_prime k v)))
                    < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?sg. sg IN group_carrier
                 (galois_group (subfield_generated (k:K ring) {},k) I) /\
         !x. x IN ring_carrier(ring_of_integers k)
             ==> tr_arith_fin_place_abv k v
                   (ring_sub k (sg x)
                      (ring_pow k x (tr_arith_fin_place_res_prime k v)))
                 < &1`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_FROB_LEMMA_EXISTS; TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF;
     RING_OF_INTEGERS; RING_SUB; RING_POW;
     GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE];
    ASM_SMT_TAC[beal_frob]]);;

type_invention_error := false;;
