(* ========================================================================= *)
(* Class field theory input in finite form. For a finite abelian Galois      *)
(* extension l/k of number fields, every character of the Galois group has   *)
(* a matching finite-order Hecke character of k whose Euler values are the   *)
(* character values at the Frobenius elements (ERH_HECKE_ARTIN_MATCH).       *)
(*                                                                           *)
(* The proof rests on the library theorem ARTIN_HECKE_CHARACTER_PAIR         *)
(* (FLT/artinidele.ml: global abelian reciprocity for any number field       *)
(* k), whose Euler values are artin_local_value (FLT/artinabelian.ml),       *)
(* psi of the arithmetic Frobenius frobenius_element (ANT/decomposition.ml)  *)
(* at the chosen prime above P where psi is trivial on inertia, else 0.      *)
(*                                                                           *)
(* Encodings.                                                                *)
(*  - The extension: k:A ring, l:B ring number fields, h:A->B with           *)
(*    ring_homomorphism(k,l) h, galois_extension(k,l) h and                  *)
(*    abelian_group(galois_group(k,l) h). For a subfield L of a number field *)
(*    K on the same type (the use in RH/erh_primes_frob_expansion.ml: L the  *)
(*    fixed field of a cyclic subgroup of Gal(K/Q)) take B = A and h = I.    *)
(*  - A character of the Galois group (the Galois group of a finite          *)
(*    extension, Library/galois.ml) is psi:(B->B)->complex with              *)
(*    group_homomorphism(galois_group(k,l) h, unit_group complex_ring) psi.  *)
(*  - erh_hecke_is_frob (k,l) h Q g: Q a finite place of l, g in             *)
(*    Gal(l/k), and g x - x^N(P) in Q for the integers x of l, where P is    *)
(*    the place of k below Q (tr_arith_fin_place_comap k h Q). This is the   *)
(*    arithmetic Frobenius condition over O_k, without the decomposition     *)
(*    group condition (implied) and without unramifiedness. For h = I, K     *)
(*    Galois over Q and a degree-one place below, it is the relative form of *)
(*    erh_primes_is_frob of RH/erh_primes_frob.ml                            *)
(*    (ERH_PRIMES_IS_FROB_EQ_RELATIVE of RH/erh_primes_frob_restrict.ml).    *)
(*                                                                           *)
(* ERH_HECKE_ARTIN_MATCH is stated for finite abelian extensions, with the   *)
(* triviality clause and the Euler values (RH/erh_primes_frob_expansion.ml   *)
(* uses it through Frobenius values for the cyclic extensions K/L);          *)
(* uniqueness, other local compatibilities and parity at real places are     *)
(* not stated.                                                               *)
(*                                                                           *)
(* Proof of ERH_HECKE_ARTIN_LOCAL_VALUE_FROB. Let P be the place of k below  *)
(* Q, q = N(P), and Q0 the prime of O_l above P chosen in artin_local_value  *)
(* and artin_unramified_at. G = Gal(l/k) is transitive on the primes above P *)
(* (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE), so Q0 = f(Q) for some f in G; G   *)
(* being abelian, f g f^-1 = g, so the congruence of g at Q also holds at Q0 *)
(* (ERH_HECKE_CFT_FROB_TRANSPORT). The exponent of frobenius_element, the    *)
(* number of elements of the image of O_k in O_l / Q0, is q                  *)
(* (IDEAL_NORM_RESIDUE_IMAGE), so frobenius_element at Q0 has the same       *)
(* congruence (FROBENIUS_ELEMENT_IN_DECOMPOSITION_GROUP); an element of G    *)
(* with this congruence maps Q0 into Q0, so onto it (Q0 is maximal), and g   *)
(* lies in the coset of frobenius_element modulo the inertia group at Q0     *)
(* (ERH_HECKE_CFT_FROB_COSET_INERTIA), on which psi is trivial               *)
(* (ERH_HECKE_CFT_FROB_VALUE).                                               *)
(*                                                                           *)
(* Internal lemmas: ERH_HECKE_CFT_FROB_COSET_INERTIA and                     *)
(* ERH_HECKE_CFT_FROB_TRANSPORT (for any G-stable subring b of l, as in      *)
(* ANT/decomposition.ml) and ERH_HECKE_CFT_FROB_VALUE (any prime Q0 above    *)
(* P). The needs line ANT/nf_decomposition.ml names the library file of the  *)
(* decomposition lemmas (it is in the closure of FLT/artinidele.ml).         *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/artinidele.ml";;
needs "ANT/nf_decomposition.ml";;
needs "RH/erh_hecke_defs.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Relative arithmetic Frobenius at a place (over O_k).                      *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_is_frob = new_definition
 `erh_hecke_is_frob (k:A ring,l:B ring) (h:A->B) (Q:B->bool) (g:B->B) <=>
        Q IN tr_arith_fin_place l /\
        g IN group_carrier(galois_group(k,l) h) /\
        !x. x IN ring_carrier(ring_of_integers l)
            ==> ring_sub l (g x)
                  (ring_pow l x
                     (ideal_norm (ring_of_integers k)
                        (tr_arith_fin_place_comap k h Q))) IN Q`;;

(* ------------------------------------------------------------------------- *)
(* Artin local values at Frobenius elements (decomposition groups of an      *)
(* abelian extension; the character is trivial on inertia).                  *)
(* ------------------------------------------------------------------------- *)

(* An element f of G with the Frobenius congruence f(x) == x^q (mod Q) on b  *)
(* lies in the coset f0 I_Q of any f0 in D_Q with the same congruence.       *)

let ERH_HECKE_CFT_FROB_COSET_INERTIA = prove
 (`!(h:A->B) k l b Q f0 f q.
        subring_generated l (ring_carrier b) = b /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
        maximal_ideal b Q /\ ~(q = 0) /\
        f0 IN group_carrier(decomposition_group(k,l) h Q) /\
        (!x. x IN ring_carrier b
             ==> ring_sub l (f0 x) (ring_pow l x q) IN Q) /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier b
             ==> ring_sub l (f x) (ring_pow l x q) IN Q)
        ==> inverse f0 o f IN group_carrier(inertia_group(k,l) h b Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_carrier b SUBSET ring_carrier l /\
    ring_add b = ring_add l /\ ring_sub b = ring_sub l /\
    ring_pow b = ring_pow (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBRING_GENERATED;
     RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[DECOMPOSITION_GROUP;
    IN_ELIM_THM] (ASSUME `f0 IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`))
    THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
  ASM_SIMP_TAC[PRIME_IDEAL_IMP_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:B->B) Q = Q` ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE (f:B->B) Q SUBSET Q` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(f:B->B) y = ring_add l (ring_sub l (f y) (ring_pow l y q))
                                (ring_pow l y q)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN W(MATCH_MP_TAC o RING_RULE o snd) THEN
        ASM_SMT_TAC[RING_POW; GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE;
          PRIME_IDEAL_IMP_SUBSET];
        ALL_TAC] THEN
      ASM_SMT_TAC[RING_POW_IN_PRIME_IDEAL; IN_RING_IDEAL_ADD; PRIME_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    ASM_SMT_TAC[maximal_ideal; PSUBSET];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
    `f0 IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `Q:B->bool`]
    (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE; IMAGE_o] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_IMAGE_INVERSE];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(y:B) IN ring_carrier l /\ (f:B->B) y IN ring_carrier l /\
    (f0:B->B) y IN ring_carrier l /\ ring_pow l y q IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW; GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l ((f:B->B) y) (f0 y) IN Q` MP_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l ((f:B->B) y) (f0 y) =
      ring_sub l (ring_sub l (f y) (ring_pow l y q))
                 (ring_sub l (f0 y) (ring_pow l y q))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN W(MATCH_MP_TAC o RING_RULE o snd)
      THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[IN_RING_IDEAL_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (inverse(f0:B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_INVERSE;
                  ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPEC `inverse(f0:B->B)` o MATCH_MP FUN_IN_IMAGE) THEN
  ASM_SMT_TAC[GALOIS_GROUP_IMAGE_INVERSE; RING_HOMOMORPHISM_SUB]);;

(* In an abelian Galois group the Frobenius congruence of g at Q transports  *)
(* to every conjugate f(Q): f g f^-1 = g.                                    *)

let ERH_HECKE_CFT_FROB_TRANSPORT = prove
 (`!(h:A->B) k l b Q f g q.
        subring_generated l (ring_carrier b) = b /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
        abelian_group(galois_group(k,l) h) /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier b
             ==> ring_sub l (g x) (ring_pow l x q) IN Q)
        ==> !y. y IN ring_carrier b
                ==> ring_sub l (g y) (ring_pow l y q) IN IMAGE f Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
    `f IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ABBREV_TAC `x = inverse (f:B->B) y` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier b` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inverse(f:B->B)`) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) ((g:B->B) x) = g y` ASSUME_TAC THENL
   [ASM_SMT_TAC[o_THM; abelian_group; GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; FUN_IN_IMAGE;
    GALOIS_GROUP_IN_CARRIER; RING_POW; GALOIS_GROUP_RING_HOMOMORPHISM;
      RING_CARRIER_SUBRING_GENERATED_SUBSET; abelian_group; GALOIS_GROUP]);;

(* The value of psi at the Frobenius element of any prime Q0 above P, the    *)
(* place below Q, when psi is trivial on the inertia group at Q0: it is psi  *)
(* of any relative Frobenius g at Q (G transitive on the primes above P, the *)
(* congruence of g transported to Q0 as G is abelian, g in the coset         *)
(* Frob_Q0 I_Q0, the exponent CARD of the residue image of O_k being N(P)).  *)

let ERH_HECKE_CFT_FROB_VALUE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) Q Q0 g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        prime_ideal (ring_of_integers l) Q0 /\
        IMAGE h (tr_arith_fin_place_comap k h Q) SUBSET Q0 /\
        (!s. s IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q0)
             ==> psi s = Cx(&1)) /\
        erh_hecke_is_frob (k,l) h Q g
        ==> psi(frobenius_element (k,l) h (ring_of_integers l) Q0) = psi g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inert") MP_TAC))))))))) THEN
  REWRITE_TAC[erh_hecke_is_frob] THEN
  ABBREV_TAC `P = tr_arith_fin_place_comap (k:A ring) (h:A->B) Q` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[TR_ARITH_FIN_PLACE_COMAP_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers k) (P:A->bool) = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_IDEAL_NORM_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) P SUBSET Q` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_arith_fin_place_comap;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_arith_fin_place; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `Q0:B->bool`]
    FROBENIUS_ELEMENT_IN_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[IDEAL_NORM_RESIDUE_IMAGE; RING_OF_INTEGERS_SUBRING;
    GALOIS_GROUP_RING_OF_INTEGERS; NUMBER_FIELD_PRIME_IDEAL_ABOVE] THEN
  ABBREV_TAC `F0 = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q0` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`;
                 `Q0:B->bool`] NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `Q:B->bool`; `f:B->B`;
                 `g:B->B`; `ideal_norm (ring_of_integers k) (P:A->bool)`]
    ERH_HECKE_CFT_FROB_TRANSPORT) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `Q0:B->bool`; `F0:B->B`;
                 `g:B->B`; `ideal_norm (ring_of_integers k) (P:A->bool)`]
    ERH_HECKE_CFT_FROB_COSET_INERTIA) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
    NUMBER_FIELD_PRIME_IDEAL_ABOVE] THEN
  DISCH_TAC THEN
  REMOVE_THEN "inert" (MP_TAC o SPEC `inverse(F0:B->B) o (g:B->B)`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(F0:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(F0:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q0)` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
    `F0 IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN `(g:B->B) = (F0:B->B) o (inverse F0 o g)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `unit_group complex_ring`;
                 `psi:(B->B)->complex`] GROUP_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`F0:B->B`; `inverse(F0:B->B) o (g:B->B)`]) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE; GALOIS_GROUP; UNIT_GROUP;
    COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]);;


let ERH_HECKE_ARTIN_LOCAL_VALUE_FROB = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) Q g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        artin_unramified_at (k,l) h psi (tr_arith_fin_place_comap k h Q) /\
        erh_hecke_is_frob (k,l) h Q g
        ==> artin_local_value (k,l) h psi (tr_arith_fin_place_comap k h Q) =
            psi g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[artin_local_value] THEN
  SUBGOAL_THEN
   `?Q':B->bool. prime_ideal (ring_of_integers l) Q' /\
                 IMAGE (h:A->B) (tr_arith_fin_place_comap k h Q) SUBSET Q'`
  (STRIP_ASSUME_TAC o SELECT_RULE) THENL
   [EXISTS_TAC `Q:B->bool` THEN
    UNDISCH_TAC `erh_hecke_is_frob (k,l) (h:A->B) Q g` THEN
    ASM_SIMP_TAC[erh_hecke_is_frob; tr_arith_fin_place; IN_ELIM_THM; SUBSET;
      FORALL_IN_IMAGE; tr_arith_fin_place_comap];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_HECKE_CFT_FROB_VALUE; artin_unramified_at]);;

(* ------------------------------------------------------------------------- *)
(* The matching Hecke character.                                             *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_ARTIN_MATCH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> ?om. finite_order_hecke_character k om /\
                 (erh_hecke_trivial k om <=>
                  !g. g IN group_carrier(galois_group(k,l) h)
                      ==> psi g = Cx(&1)) /\
                 (!P. P IN tr_arith_fin_place k
                      ==> (hecke_unramified_at k om P <=>
                           artin_unramified_at (k,l) h psi P) /\
                          erh_hecke_euler k om P =
                          artin_local_value (k,l) h psi P) /\
                 (!Q g. hecke_unramified_at k om
                          (tr_arith_fin_place_comap k h Q) /\
                        erh_hecke_is_frob (k,l) h Q g
                        ==> erh_hecke_euler k om
                              (tr_arith_fin_place_comap k h Q) = psi g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ARTIN_HECKE_CHARACTER_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:adele->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `om:adele->complex` THEN
  ASM_REWRITE_TAC[erh_hecke_trivial] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM; erh_hecke_euler; artin_local_value];
    ASM_SMT_TAC[TR_ARITH_FIN_PLACE_COMAP_IN; erh_hecke_is_frob;
      ERH_HECKE_ARTIN_LOCAL_VALUE_FROB]]);;
