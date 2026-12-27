(* ========================================================================= *)
(* The idele class character of an abelian Artin character, with its         *)
(* conductor at the tame primes.                                             *)
(*                                                                           *)
(* Let l / k be an extension of number fields, Galois through h with abelian *)
(* Galois group, and psi a homomorphism from galois_group(k,l) h to C^x.     *)
(* Then om = psi o art, for the Artin map art of the ideles of k onto the    *)
(* Galois group, is a Hecke character of k of finite order with              *)
(*                                                                           *)
(*   om trivial on the ideles  <=>  psi trivial on the Galois group,         *)
(*   hecke_unramified_at k om P <=> artin_unramified_at (k,l) h psi P,       *)
(*   artin_unramified_at (k,l) h psi P                                       *)
(*   ==> om(uniformizer_idele k P) = artin_local_value (k,l) h psi P,        *)
(*   local_character_conductor (ring_of_integers k) P                        *)
(*     (hecke_local_character k om P) <= 1                                   *)
(*                                                                           *)
(* at every nonzero prime P of O_k, the last line when the order of the      *)
(* inertia group at the chosen prime of O_l over P is prime to the residue   *)
(* characteristic p of P (ARTIN_HECKE_CHARACTERS, in the form                *)
(* with one map art for all psi). The Artin map sends a uniformizer          *)
(* to the Frobenius element itself (x |-> x^q modulo the prime above), so    *)
(* the character of psi has the local values of psi, and the character of    *)
(* cnj o psi is the inverse 1 / om of the character of psi                   *)
(* (ARTIN_HECKE_CHARACTER_CNJ; ARTIN_HECKE_CHARACTER_PAIR states both        *)
(* characters at once, with equal conductor exponents, and om = 1 on the     *)
(* ideles with finite part 1 that are positive at the real embeddings).      *)
(*                                                                           *)
(* Everything but the conductor bound is HCA_ARTIN_MAP_CHARACTERS of         *)
(* FLT/heckecharartin.ml. The bound: let e be the order of the inertia       *)
(* group I at P, prime to p. The character psi^e is trivial on I, so psi^e o *)
(* art is unramified at P: the local character om_P of om satisfies          *)
(* om_P(t)^e = 1 on the units of K_P                                         *)
(* (ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER). On the other hand om admits a    *)
(* modulus m, so om_P is 1 on U_P^(N), N the exponent of P in m              *)
(* (HECKE_ADMITS_MODULUS_CONDUCTOR, FLT/heckechar.ml), and the p-th power    *)
(* maps U_P^(j) into U_P^(j+1) for j >= 1 (HIGHER_UNITS_AT_PRIME_POW, from   *)
(* PRINCIPAL_UNITS_PRIME_POW_GEN of ANT/dvr_unit_levels.ml): om_P(t)^(p^N)   *)
(* = 1 on U_P^(1) (HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW). As e and   *)
(* p^N are coprime, om_P is 1 on U_P^(1)                                     *)
(* (HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR).                                   *)
(*                                                                           *)
(* General lemmas: COMPLEX_POW_COPRIME_EQ_1, GROUP_HOMOMORPHISM_COMPLEX_POW, *)
(* COMPLEX_CHARACTER_POW_SUBGROUP_ORDER,                                     *)
(* HECKE_LOCAL_CHARACTER_INV,                                                *)
(* HECKE_UNRAMIFIED_AT_INV, LOCAL_CHARACTER_CONDUCTOR_HECKE_INV,             *)
(* FINITE_ORDER_HECKE_CHARACTER_INV, UNITARY_HECKE_CHARACTER_INV_CNJ,        *)
(* HIGHER_UNITS_AT_PRIME_POW, _EXP,                                          *)
(* HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW,                             *)
(* HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR, ARTIN_UNRAMIFIED_AT_CNJ and         *)
(* ARTIN_LOCAL_VALUE_CNJ.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 20 theorems of this file are kept.  *)

let artinidele_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "ANT/dvr_unit_levels.ml";;
type_invention_error := true;;

let artinidele_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The p-th power on the higher unit groups of the completion at P, for a    *)
(* prime number p in P: U^(j) goes into U^(j+1) for j >= 1, so the p^n-th    *)
(* power maps U^(1) into U^(n+1).                                            *)
(* ------------------------------------------------------------------------- *)

let HIGHER_UNITS_AT_PRIME_POW = prove
 (`!(r:A ring) (P:A->bool) (p:num) (j:num)
    (c:adic_number).
        ring_ideal r P /\ prime p /\ ring_of_num r p IN P /\ 1 <= j /\
        c IN higher_units_at r P j
        ==> ring_pow (fraction_ring(adic_completion_ring r P)) c p IN
            higher_units_at r P (j + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num->A->bool` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `ring_pow (adic_completion_ring r P) (u:num->A->bool) p` THEN
  SUBGOAL_THEN `(u:num->A->bool) IN ring_carrier(adic_completion_ring r P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `u IN principal_units (adic_completion_ring r P)
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) (P:A->bool))) j` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[ring_unit];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[fraction_ring; RING_HOMOMORPHISM_POW;
     RING_HOMOMORPHISM_FRACTIONATE;
     RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  MATCH_MP_TAC PRINCIPAL_UNITS_PRIME_POW_GEN THEN
  MAP_EVERY EXISTS_TAC [`1`; `j:num`] THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_1; LE_REFL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
     IDEAL_GENERATED_INC_GEN; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
     FUN_IN_IMAGE];
    TRANS_TAC LE_TRANS `2 * j` THEN
    ASM_SMT_TAC[LE_MULT_RCANCEL; PRIME_GE_2]]);;

let HIGHER_UNITS_AT_PRIME_POW_EXP = prove
 (`!(r:A ring) (P:A->bool) (p:num) (n:num)
    (c:adic_number).
        ring_ideal r P /\ prime p /\ ring_of_num r p IN P /\
        c IN higher_units_at r P 1
        ==> ring_pow (fraction_ring(adic_completion_ring r P)) c (p EXP n) IN
            higher_units_at r P (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:adic_number) IN ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `1`] HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; ADD_CLAUSES; RING_POW_1]; ALL_TAC] THEN
  ASM_SMT_TAC[EXP; RING_POW_POW; HIGHER_UNITS_AT_PRIME_POW]);;

(* ------------------------------------------------------------------------- *)
(* Complex roots of unity: a number whose m-th and n-th powers are 1, m and  *)
(* n coprime, is 1; powers of a character; a character of a finite group is  *)
(* killed, on a subgroup, by the order of the subgroup.                      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_COPRIME_EQ_1 = prove
 (`!z m n. z pow m = Cx(&1) /\ z pow n = Cx(&1) /\ coprime(m,n)
           ==> z = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z IN group_carrier(unit_group complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM] THEN
   ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_INJ; COPRIME_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_ELEMENT_ORDER_EQ_1; UNIT_GROUP_COMPLEX_RING;
    GROUP_POW_EQ_ID; UNIT_GROUP_POW; COMPLEX_RING_POW; COPRIME_REFL;
    COPRIME_DIVISORS]);;

let GROUP_HOMOMORPHISM_COMPLEX_POW = prove
 (`!(G:A group) (psi:A->complex) e.
        group_homomorphism(G,unit_group complex_ring) psi
        ==> group_homomorphism(G,unit_group complex_ring)
              (\x. psi x pow e)`,
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
    UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM; COMPLEX_POW_EQ_0; COMPLEX_POW_ONE;
    COMPLEX_POW_MUL; COMPLEX_POW_INV]);;

let COMPLEX_CHARACTER_POW_SUBGROUP_ORDER = prove
 (`!(G:A group) (u:A->bool) (psi:A->complex) s.
        FINITE(group_carrier G) /\
        group_homomorphism(G,unit_group complex_ring) psi /\
        s IN group_carrier(subgroup_generated G u)
        ==> psi s pow CARD(group_carrier(subgroup_generated G u)) = Cx(&1)`,
  ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; GROUP_HOMOMORPHISM_POW;
    UNIT_GROUP_POW; COMPLEX_RING_POW;
    GROUP_POW_GROUP_ORDER; FINITE_SUBSET; GROUP_POW_SUBGROUP_GENERATED;
    SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_OF_ID; UNIT_GROUP_COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Local characters of Hecke characters on the higher units. On U_P^(1) the  *)
(* local character of a Hecke character has p-power order (p the prime       *)
(* number in P): its p^N-th power is 1 there, N the exponent of P in a       *)
(* modulus. So a local character whose e-th power is 1 on U_P^(1), e prime   *)
(* to p, is 1 on U_P^(1): its conductor exponent is at most 1.               *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW = prove
 (`!(k:A ring)
    (chi:adele->complex)
    (m:A->bool) P p t.
        number_field k /\ hecke_character k chi /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
        hecke_admits_modulus k chi m /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime p /\ ring_of_num (ring_of_integers k) p IN P /\
        t IN higher_units_at (ring_of_integers k) P 1
        ==> hecke_local_character k chi P t pow
              (p EXP (ideal_valuation (ring_of_integers k) P m)) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = ideal_valuation (ring_of_integers k) P (m:A->bool)` THEN
  MP_TAC(SPEC_ALL HECKE_LOCAL_CHARACTER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:adic_number`; `p EXP N`] o
   MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPEC_ALL HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `N:num`; `N + 1`]
    HIGHER_UNITS_AT_ANTIMONO) THEN
  ASM_SIMP_TAC[ARITH_RULE `N <= N + 1`; SUBSET; HIGHER_UNITS_AT_PRIME_POW_EXP;
    PRIME_IMP_RING_IDEAL]);;

let HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR = prove
 (`!(k:A ring)
    (chi:adele->complex)
    P p e.
        number_field k /\ hecke_character k chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime p /\ ring_of_num (ring_of_integers k) p IN P /\
        coprime(e,p) /\
        (!t. t IN higher_units_at (ring_of_integers k) P 1
             ==> hecke_local_character k chi P t pow e = Cx(&1))
        ==> local_character_conductor (ring_of_integers k) P
              (hecke_local_character k chi P) <= 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[hecke_character];
    DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[local_character_conductor] THEN
  MATCH_MP_TAC MINIMAL_UBOUND THEN REWRITE_TAC[] THEN
  X_GEN_TAC `t:adic_number` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_POW_COPRIME_EQ_1 THEN
  MAP_EVERY EXISTS_TAC
   [`e:num`; `p EXP (ideal_valuation (ring_of_integers k) P (m:A->bool))`] THEN
  ASM_SMT_TAC[COPRIME_REXP; HECKE_LOCAL_CHARACTER_HIGHER_UNITS_PRIME_POW]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a Hecke character: its local characters are the inverses,  *)
(* it is unramified at the same primes, has the same conductor exponents,    *)
(* and has finite order if the character has. On the unit ideles the inverse *)
(* of a unitary character is its complex conjugate.                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:adele->complex)
    P t.
        hecke_local_character k (\x. inv(chi x)) P t =
        inv(hecke_local_character k chi P t)`,
  REWRITE_TAC[hecke_local_character]);;

let HECKE_UNRAMIFIED_AT_INV = prove
 (`!(k:A ring)
    (chi:adele->complex)
    P.
        hecke_unramified_at k (\x. inv(chi x)) P <=>
        hecke_unramified_at k chi P`,
  REWRITE_TAC[hecke_unramified_at; HECKE_LOCAL_CHARACTER_INV;
              COMPLEX_INV_EQ_1]);;

let LOCAL_CHARACTER_CONDUCTOR_HECKE_INV = prove
 (`!(k:A ring)
    (chi:adele->complex)
    P.
        local_character_conductor (ring_of_integers k) P
          (hecke_local_character k (\x. inv(chi x)) P) =
        local_character_conductor (ring_of_integers k) P
          (hecke_local_character k chi P)`,
  REWRITE_TAC[local_character_conductor; HECKE_LOCAL_CHARACTER_INV;
              COMPLEX_INV_EQ_1]);;

let FINITE_ORDER_HECKE_CHARACTER_INV = prove
 (`!(k:A ring)
    (chi:adele->complex).
        number_field k /\ finite_order_hecke_character k chi
        ==> finite_order_hecke_character k (\x. inv(chi x))`,
  ASM_SMT_TAC[finite_order_hecke_character; HECKE_CHARACTER_INV;
    COMPLEX_POW_INV; COMPLEX_INV_1]);;

let UNITARY_HECKE_CHARACTER_INV_CNJ = prove
 (`!(k:A ring)
    (chi:adele->complex)
    x.
        unitary_hecke_character k chi /\ ring_unit (adele_ring k) x
        ==> inv(chi x) = cnj(chi x)`,
  REWRITE_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SMT_TAC[COMPLEX_INV_CNJ; COMPLEX_POW_ONE; COMPLEX_DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* Characters of the Galois group at a prime: the conjugate character, and   *)
(* the power of a character by the order of the inertia group, which is      *)
(* unramified.                                                               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_UNRAMIFIED_AT_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
      artin_unramified_at (k,l) h (cnj o psi) P <=>
      artin_unramified_at (k,l) h psi P`,
  REWRITE_TAC[artin_unramified_at; o_THM] THEN
  MESON_TAC[CNJ_CNJ; CNJ_CX]);;

let ARTIN_LOCAL_VALUE_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
      artin_local_value (k,l) h (cnj o psi) P =
      cnj(artin_local_value (k,l) h psi P)`,
  ASM_SMT_TAC[artin_local_value; ARTIN_UNRAMIFIED_AT_CNJ; o_THM; CNJ_CX]);;

let ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> artin_unramified_at (k,l) h
             (\x. psi x pow
                  CARD(group_carrier(inertia_group(k,l) h
                         (ring_of_integers l)
                         (@Q. prime_ideal (ring_of_integers l) Q /\
                              IMAGE h P SUBSET Q))))
             P`,
  ASM_SMT_TAC[artin_unramified_at; inertia_group;
    COMPLEX_CHARACTER_POW_SUBGROUP_ORDER; FINITE_GALOIS_GROUP;
    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map art of an abelian extension with the characters psi o art:  *)
(* HCA_ARTIN_MAP_CHARACTERS with the conductor exponent at the tame primes.  *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art.
        group_epimorphism
          (unit_group(adele_ring k),galois_group(k,l) h) art /\
        (!x. ring_unit (adele_ring k) x /\
             SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
             (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
             ==> art x = group_id(galois_group(k,l) h)) /\
        !psi.
          group_homomorphism
            (galois_group(k,l) h,unit_group complex_ring) psi
          ==>
              finite_order_hecke_character k (psi o art) /\
              ((!x. ring_unit (adele_ring k) x ==> (psi o art) x = Cx(&1)) <=>
               (!s. s IN group_carrier(galois_group(k,l) h)
                    ==> psi s = Cx(&1))) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> (hecke_unramified_at k (psi o art) P <=>
                        artin_unramified_at (k,l) h psi P) /\
                       (artin_unramified_at (k,l) h psi P
                        ==> (psi o art)(uniformizer_idele k P) =
                            artin_local_value (k,l) h psi P) /\
                       (!p. prime p /\
                            ring_of_num (ring_of_integers k) p IN P /\
                            coprime
                             (CARD(group_carrier(inertia_group(k,l) h
                                (ring_of_integers l)
                                (@Q. prime_ideal (ring_of_integers l) Q /\
                                     IMAGE h P SUBSET Q))),p)
                            ==> local_character_conductor
                                 (ring_of_integers k) P
                                 (hecke_local_character k (psi o art) P)
                                <= 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCA_ARTIN_MAP_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `art:adele->B->B`
   (X_CHOOSE_THEN `s0:(A->bool)->bool`
     (X_CHOOSE_THEN `m0:A->bool`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  EXISTS_TAC `art:adele->B->B` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `psi:(B->B)->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `psi:(B->B)->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "hecke_unramified_at")) (concl th))) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = CARD(group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
               (ring_of_integers l)
               (@Q. prime_ideal (ring_of_integers l) Q /\
                    IMAGE h (P:A->bool) SUBSET Q)))` THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_TAME_CONDUCTOR THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `e:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [finite_order_hecke_character]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:B->B. (psi:(B->B)->complex) x pow e`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPLEX_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `artin_unramified_at (k:A ring,l:B ring) (h:A->B)
      (\x. (psi:(B->B)->complex) x pow e) (P:A->bool)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[ARTIN_UNRAMIFIED_AT_POW_INERTIA_ORDER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
  DISCH_TAC THEN
  X_GEN_TAC `t:adic_number` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`; `1`]
    HIGHER_UNITS_AT_ANTIMONO) THEN
  REWRITE_TAC[LE_0; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If om is the character of psi, in the sense of the clauses above, then    *)
(* its inverse is the character of cnj o psi: the values of om on the unit   *)
(* ideles have absolute value 1, so 1 / om = cnj o om there                  *)
(* (UNITARY_HECKE_CHARACTER_INV_CNJ).                                        *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTER_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex)
    (om:adele->complex).
        number_field k /\
        finite_order_hecke_character k om /\
        ((!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> psi s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k om P <=>
                  artin_unramified_at (k,l) h psi P) /\
                 (artin_unramified_at (k,l) h psi P
                  ==> om(uniformizer_idele k P) =
                      artin_local_value (k,l) h psi P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k om P)
                          <= 1))
        ==>
            finite_order_hecke_character k (\x. inv(om x)) /\
            ((!x. ring_unit (adele_ring k) x ==> inv(om x) = Cx(&1)) <=>
             (!s. s IN group_carrier(galois_group(k,l) h)
                  ==> (cnj o psi) s = Cx(&1))) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> (hecke_unramified_at k (\x. inv(om x)) P <=>
                      artin_unramified_at (k,l) h (cnj o psi) P) /\
                     (artin_unramified_at (k,l) h (cnj o psi) P
                      ==> inv(om(uniformizer_idele k P)) =
                          artin_local_value (k,l) h (cnj o psi) P) /\
                     (!p. prime p /\
                          ring_of_num (ring_of_integers k) p IN P /\
                          coprime
                           (CARD(group_carrier(inertia_group(k,l) h
                              (ring_of_integers l)
                              (@Q. prime_ideal (ring_of_integers l) Q /\
                                   IMAGE h P SUBSET Q))),p)
                          ==> local_character_conductor
                               (ring_of_integers k) P
                               (hecke_local_character k (\x. inv(om x)) P)
                              <= 1))`,
  ASM_SMT_TAC[FINITE_ORDER_HECKE_CHARACTER_INV; o_THM;
    CNJ_EQ_CX; HECKE_UNRAMIFIED_AT_INV; ARTIN_UNRAMIFIED_AT_CNJ;
    ARTIN_LOCAL_VALUE_CNJ; LOCAL_CHARACTER_CONDUCTOR_HECKE_INV;
    UNITARY_HECKE_CHARACTER_INV_CNJ; FINITE_ORDER_HECKE_CHARACTER_UNITARY;
    HCA_UNIFORMIZER_IDELE_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* The character om of psi together with its inverse, the character of       *)
(* cnj o psi: both have the clauses of ARTIN_HECKE_CHARACTERS, their         *)
(* conductor exponents agree, and om is 1 on the ideles with finite part 1   *)
(* that are positive at the real embeddings.                                 *)
(* ------------------------------------------------------------------------- *)

let ARTIN_HECKE_CHARACTER_PAIR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi
        ==> ?om:adele->complex.
        finite_order_hecke_character k om /\
        ((!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> psi s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k om P <=>
                  artin_unramified_at (k,l) h psi P) /\
                 (artin_unramified_at (k,l) h psi P
                  ==> om(uniformizer_idele k P) =
                      artin_local_value (k,l) h psi P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k om P)
                          <= 1)) /\
        finite_order_hecke_character k (\x. inv(om x)) /\
        ((!x. ring_unit (adele_ring k) x ==> inv(om x) = Cx(&1)) <=>
         (!s. s IN group_carrier(galois_group(k,l) h)
              ==> (cnj o psi) s = Cx(&1))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (hecke_unramified_at k (\x. inv(om x)) P <=>
                  artin_unramified_at (k,l) h (cnj o psi) P) /\
                 (artin_unramified_at (k,l) h (cnj o psi) P
                  ==> inv(om(uniformizer_idele k P)) =
                      artin_local_value (k,l) h (cnj o psi) P) /\
                 (!p. prime p /\
                      ring_of_num (ring_of_integers k) p IN P /\
                      coprime
                       (CARD(group_carrier(inertia_group(k,l) h
                          (ring_of_integers l)
                          (@Q. prime_ideal (ring_of_integers l) Q /\
                               IMAGE h P SUBSET Q))),p)
                      ==> local_character_conductor
                           (ring_of_integers k) P
                           (hecke_local_character k (\x. inv(om x)) P)
                          <= 1)) /\
        (!P. local_character_conductor (ring_of_integers k) P
               (hecke_local_character k (\x. inv(om x)) P) =
             local_character_conductor (ring_of_integers k) P
               (hecke_local_character k om P)) /\
        (!x. ring_unit (adele_ring k) x /\
             SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
             (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
             ==> om x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ARTIN_HECKE_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `art:adele->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `psi:(B->B)->complex`)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. ring_unit (adele_ring k) x /\
        SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!f. f IN real_embeddings k ==> &0 < Re(FST x f))
        ==> ((psi:(B->B)->complex) o
             (art:adele->B->B))
            x = Cx(&1)`
  MP_TAC THENL
   [ASM_SMT_TAC[o_THM; GROUP_HOMOMORPHISM_OF_ID; UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  ABBREV_TAC `om = (psi:(B->B)->complex) o (art:adele->B->B)` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `om:adele->complex` THEN
  MP_TAC(SPEC_ALL ARTIN_HECKE_CHARACTER_CNJ) THEN
  ASM_SMT_TAC[LOCAL_CHARACTER_CONDUCTOR_HECKE_INV]);;

the_interface := artinidele_saved_interface;;
type_invention_error := artinidele_saved_tie;;
