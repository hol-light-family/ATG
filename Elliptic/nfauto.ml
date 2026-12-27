(* ========================================================================= *)
(* Number fields: the prime under a prime ideal, valuations of rational      *)
(* numbers, and the action of field automorphisms on primes and valuations.  *)
(*                                                                           *)
(* For a number field k, a nonzero prime ideal P of its ring of integers     *)
(* and the valuation v_P = dedekind_valuation (ring_of_integers k,k) I P:    *)
(*                                                                           *)
(* - P contains the prime number p if and only if P is not zero and p is     *)
(*   the characteristic of the residue field (NF_PRIME_OVER);                *)
(* - for a ring homomorphism h from the rationals to k, the valuation at P   *)
(*   of h(x) is e times the p-adic valuation of x, where e is the            *)
(*   ramification index of P over p (NF_VALUATION_RATIONAL);                 *)
(* - an automorphism f of k maps P to a nonzero prime ideal f(P) containing  *)
(*   the same rational integers, and v_f(P)(f x) = v_P(x)                    *)
(*   (NF_AUTOMORPHISM_PRIME); hence a condition "x is zero or has valuation  *)
(*   at least n at every prime containing p" is inherited by f(x)            *)
(*   (NF_AUTOMORPHISM_PMULT), with no assumption that k is normal or that    *)
(*   the automorphisms act transitively.                                     *)
(*                                                                           *)
(* The second statement is NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX         *)
(* (ANT/relative_split.ml) for the base field Q in the form rational_field   *)
(* with the prime rat_prime p; the third is the conjugation theorem          *)
(* NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE (ANT/nf_decomposition.ml),      *)
(* freed from the convention that an element of a Galois group is the        *)
(* identity outside the carrier of the field.                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nagell.ml";;
needs "Elliptic/nfreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfauto_iface = !the_interface;;
let ellport_nfauto_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A prime ideal contains p exactly when p is its residue characteristic.    *)
(* ------------------------------------------------------------------------- *)

let NF_PRIME_OVER = prove
 (`!(k:A ring) P p.
        number_field k /\ prime p /\ prime_ideal (ring_of_integers k) P
        ==> (ring_of_num k p IN P <=>
             ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = p)`,
  ASM_SMT_TAC[RING_OF_NUM_IN_PRIME_IDEAL; RING_OF_INTEGERS; nf_residue_field;
    NUMBER_FIELD_RING_OF_NUM_EQ_0; PRIME_0]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a rational number at a prime of a number field.          *)
(* ------------------------------------------------------------------------- *)

let NF_VALUATION_RATIONAL = prove
 (`!(l:B ring) h P p x.
        number_field l /\ ring_homomorphism(rational_field,l) h /\
        prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
        ring_char(nf_residue_field l P) = p /\
        rational x /\ ~(x = &0)
        ==> dedekind_valuation (ring_of_integers l,l) I P (h x) =
            &(ramification_index (integer_ring,ring_of_integers l)
                (ring_of_int l) P) *
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] NF_RESIDUE_CHAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (h:real->B)(real_of_int m) = ring_of_int l m`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_of_int l m IN (P:B->bool) <=> &p divides m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT_IN_PRIME_IDEAL; RING_OF_INTEGERS; NF_PRIME_OVER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `P:B->bool`;
                 `x:real`] NUMBER_FIELD_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[ramification_index] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; INTEGER_RING; IN_UNIV;
                RING_OF_INTEGERS_RATIONAL_FIELD] THEN
    ASM_MESON_TAC[INTEGER_AS_REAL_OF_INT];
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[INTEGER_AS_REAL_OF_INT; RING_OF_INTEGERS_RATIONAL_FIELD;
      PRIME_IDEAL_IMP_SUBSET; RAT_PRIME_FACTS]]);;

(* ------------------------------------------------------------------------- *)
(* Automorphisms act on the primes and preserve valuations.                  *)
(* ------------------------------------------------------------------------- *)

let NF_AUTOMORPHISM_PRIME = prove
 (`!(l:B ring) f P.
        number_field l /\ ring_automorphism l f /\
        prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
        ==> prime_ideal (ring_of_integers l) (IMAGE f P) /\
            ~(IMAGE f P = {ring_0 l}) /\
            (!p. ring_of_num l p IN P ==> ring_of_num l p IN IMAGE f P) /\
            (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
                 ==> dedekind_valuation (ring_of_integers l,l) I
                       (IMAGE f P) (f x) =
                     dedekind_valuation (ring_of_integers l,l) I P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM] o
    GEN_REWRITE_RULE I [ring_automorphism]) THEN
  ABBREV_TAC `g = \x:B. if x IN ring_carrier l then (f:B->B) x else x` THEN
  SUBGOAL_THEN `!x:B. ~(x IN ring_carrier l) ==> (g:B->B) x = x`
  ASSUME_TAC THENL [EXPAND_TAC "g" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism l (g:B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:B->B) IN group_carrier(galois_group(l,l) (\x:B. ring_0 l))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP; PERMUTES] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM_MESON_TAC[];
      ASM SET_TAC[];
      ASM_MESON_TAC[RING_0; RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET;
                  SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (g:B->B) P = IMAGE f P` ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_IDEAL; PRIME_IMP_RING_IDEAL;
    IN_IMAGE; RING_HOMOMORPHISM_RING_OF_NUM;
    NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE]);;

let NF_AUTOMORPHISM_PMULT = prove
 (`!(l:B ring) f p n x.
        number_field l /\ ring_automorphism l f /\ prime p /\
        (!P. prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
             ==> nf_pmult l P n x)
        ==> !P. prime_ideal (ring_of_integers l) P /\ ring_of_num l p IN P
                ==> nf_pmult l P n (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  REWRITE_TAC[ring_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f':B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_automorphism l (f':B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; ring_isomorphism; RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MP_TAC(ISPECL [`l:B ring`; `f':B->B`; `P:B->bool`]
    NF_AUTOMORPHISM_PRIME) THEN
  ASM_SMT_TAC[nf_pmult; RING_HOMOMORPHISM_IN_CARRIER;
    RING_HOMOMORPHISM_0; NF_PRIME_OVER]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfauto_iface;;
type_invention_error := ellport_nfauto_tie;;
