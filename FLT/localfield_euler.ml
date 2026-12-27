(* ========================================================================= *)
(* Local fields, the class field theory local side: Galois levels and a      *)
(* Frobenius lift. The setting is that of FLT/localfield_brauer.ml: k is a   *)
(* finite extension of Q_q through h, c is a Galois extension of k through j *)
(* (an algebraic closure in the applications), G_K = galois_group(k,c) j     *)
(* carries the Krull topology, and for e in finite_galois_subfields(k,c) j   *)
(* the level is L_e = subfield_generated c e.                                *)
(*                                                                           *)
(* For levels e SUBSET e', restriction is an epimorphism from Gal(L_e'/k)    *)
(* onto Gal(L_e/k) with kernel Gal(L_e'/L_e)                                 *)
(* (GALOIS_GROUP_LEVEL_RESTRICTION), and elements lift between levels        *)
(* (GALOIS_GROUP_LEVEL_LIFT). A root of unity z of order prime to q in a     *)
(* finite extension L of Q_q satisfies z^(N - 1) = 1 for N the order of the  *)
(* residue field of the integral closure of Z_q in L                         *)
(* (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_ORDER). When c is algebraically    *)
(* closed and k has characteristic 0, the roots of unity of order dividing n *)
(* generate with j(k) a finite Galois level                                  *)
(* (ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS). When c is also algebraic over   *)
(* k, some F in G_K acts as z |-> z^Q on every root of unity of order prime  *)
(* to q, for Q the order of the residue field of the integers of k           *)
(* (PADIC_GALOIS_FROBENIUS_LIFT).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 57 theorems of this file are kept.   *)

needs "FLT/localfield_brauer.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/infgalois.ml";;
needs "ANT/ramification_groups.ml";;
needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on Galois groups. For e SUBSET e' finite                   *)
(* Galois inside c, restriction is an epimorphism from Gal(L_e'/k) onto      *)
(* Gal(L_e/k) with kernel Gal(L_e'/L_e) (GALOIS_GROUP_LEVEL_RESTRICTION,     *)
(* from GALOIS_GROUP_RESTRICTION of Library/galois.ml), and elements lift    *)
(* between levels (GALOIS_GROUP_LEVEL_LIFT).                                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_LEVEL_RESTRICTION = prove
 (`!(j:A->B) k c e e'.
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\
        e' IN finite_galois_subfields(k,c) j /\ e SUBSET e'
        ==> group_epimorphism
             (galois_group(k,subfield_generated c e') j,
              galois_group(k,subfield_generated c e) j)
             (\f x. if x IN e then f x else x) /\
            group_kernel
             (galois_group(k,subfield_generated c e') j,
              galois_group(k,subfield_generated c e) j)
             (\f x. if x IN e then f x else x) =
            group_carrier(galois_group(subfield_generated c e,
                                       subfield_generated c e') I)`,
  ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; SUBFIELD_GENERATED_IDEMPOT_GEN;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; GALOIS_GROUP_RESTRICTION; GALOIS_IMP_NORMAL_EXTENSION;
    SUBFIELD_OF_SUBFIELD_GENERATED]);;

let GALOIS_GROUP_LEVEL_LIFT = prove
 (`!(j:A->B) k c e e' t.
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\
        e' IN finite_galois_subfields(k,c) j /\ e SUBSET e' /\
        t IN group_carrier(galois_group(k,subfield_generated c e) j)
        ==> ?t0. t0 IN
                 group_carrier(galois_group(k,subfield_generated c e') j) /\
                 (\x. if x IN e then t0 x else x) = t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [group_epimorphism] o
    CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B->B`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  EXISTS_TAC `\x. if x IN e' then (f:B->B) x else x` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e':B->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity. For L finite over Q_q and O_L the integral closure of Z_q *)
(* in L, a root of unity z of L of order prime to q satisfies z^(N - 1) = 1  *)
(* for N the order of the residue field of O_L                               *)
(* (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_ORDER), by the injectivity of      *)
(* reduction on these roots (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE   *)
(* of FLT/localfield_qbarp.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_ORDER = prove
 (`!p (l:B ring) h M z n.
        prime p /\ finite_extension(padic_number_field p,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (padic_integer_ring p,l)
                 (h o padic_integer_inclusion p) x}) M /\
        z IN ring_carrier l /\ ~(p divides n) /\ ring_pow l z n = ring_1 l
        ==> ring_pow l z
             (CARD(ring_carrier
                (quotient_ring
                  (subring_generated l
                    {x | integral_element (padic_integer_ring p,l)
                          (h o padic_integer_inclusion p) x}) M)) - 1) =
            ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ol = subring_generated l
          {x | integral_element (padic_integer_ring p,l)
                ((h:padic_number->B) o
                 padic_integer_inclusion p) x}` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,l:B ring)
     ((h:padic_number->B) o
      padic_integer_inclusion p) /\
    field_extension(padic_number_field p,l:B ring) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; RING_HOMOMORPHISM_COMPOSE; padic_integer_inclusion;
      padic_number_field; RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE;
      field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ol:B ring) =
    {x | integral_element (padic_integer_ring p,l)
          ((h:padic_number->B) o
           padic_integer_inclusion p) x}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ol:B ring) = ring_sub l /\ ring_1 ol = ring_1 l /\
    ring_pow ol = ring_pow l /\ ring_mul ol = ring_mul l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (ol:B ring) M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l /\ ring_pow l y n = ring_1 l
          ==> y IN ring_carrier(ol:B ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; INTEGRAL_ELEMENT_ROOT_OF_UNITY];
    ALL_TAC] THEN
  ABBREV_TAC `N = CARD(ring_carrier(quotient_ring (ol:B ring) M)) - 1` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier(ol:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((z:B) IN M)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`ol:B ring`; `M:B->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL] THEN
    SUBGOAL_THEN
     `ring_1 (l:B ring) = ring_mul ol z (ring_pow ol z (n - 1))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[ring_pow];
      ASM_SMT_TAC[IN_RING_IDEAL_RMUL; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (ol:B ring) M (ring_pow ol z N) =
    ring_coset ol M (ring_1 ol)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`z:B`; `N:num`] (MATCH_MP RING_HOMOMORPHISM_POW
     (MATCH_MP RING_HOMOMORPHISM_RING_COSET
       (ASSUME `ring_ideal (ol:B ring) M`)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2(CONJUNCT2 QUOTIENT_RING)))
      (ASSUME `ring_ideal (ol:B ring) M`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "N" THEN
    MP_TAC(ISPECL [`quotient_ring (ol:B ring) M`;
                   `ring_coset (ol:B ring) M z`]
      FINITE_INTEGRAL_DOMAIN_POW_CARD_SUB_1) THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN EXISTS_TAC `z:B` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(z:B) IN ring_carrier(ol:B ring)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (z:B) N IN ring_carrier(ol:B ring) /\
    ring_1 (l:B ring) IN ring_carrier ol /\
    ring_pow l (ring_pow l z N) n = ring_1 (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_POW];
      ASM_SMT_TAC[RING_1];
      ASM_SMT_TAC[RING_POW_POW; RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (ring_pow l (z:B) N) (ring_1 l) IN M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COSET_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE THEN MAP_EVERY EXISTS_TAC [`p:num`;
    `l:B ring`; `h:padic_number->B`; `M:B->bool`; `n:num`] THEN
  ASM_REWRITE_TAC[RING_POW_ONE] THEN
  UNDISCH_TAC `ring_pow l (z:B) N IN ring_carrier(ol:B ring)` THEN
  UNDISCH_TAC `ring_1 (l:B ring) IN ring_carrier(ol:B ring)` THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius lifts. Let c be algebraically closed and                        *)
(* algebraic over k, and let Q = q^f be the order of the residue field of    *)
(* O_K. The roots of unity of order dividing n generate a finite Galois      *)
(* level (ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS, from                       *)
(* ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0 of FLT/localfield_cyclo.ml), and    *)
(* some F in G_K acts as z |-> z^Q on every root of unity of order prime to  *)
(* q (PADIC_GALOIS_FROBENIUS_LIFT): by GALOIS_GROUP_COMPATIBLE_RESTRICTIONS, *)
(* from the Frobenius generators of the levels K(mu_(Q^n - 1))               *)
(* (PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR of FLT/localfield_cyclo.ml)     *)
(* and PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_ORDER.                          *)
(* The arithmetic: q does not divide q^m - 1 for m nonzero                   *)
(* (PRIME_NOT_DIVIDES_EXP_SUB_1).                                            *)
(* ------------------------------------------------------------------------- *)

let PRIME_NOT_DIVIDES_EXP_SUB_1 = prove
 (`!q f. prime q /\ ~(f = 0)
         ==> ~(q divides q EXP f - 1) /\ ~(q EXP f - 1 = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q EXP f = 0) /\ ~(q EXP f = 1) /\ (q:num) divides q EXP f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; EXP_EQ_1; DIVIDES_REXP; DIVIDES_REFL] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `q EXP f`; `q EXP f - 1`] DIVIDES_SUB) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(a = 0) ==> a - (a - 1) = 1`; DIVIDES_ONE] THEN
  ASM_MESON_TAC[PRIME_1]);;

let ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS = prove
 (`!(j:A->B) k c n.
        field_extension(k,c) j /\ ring_char k = 0 /\
        algebraically_closed_field c /\ ~(n = 0)
        ==> ring_carrier
             (subfield_generated c
               (IMAGE j (ring_carrier k) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))
            IN finite_galois_subfields(k,c) j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS;
              SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_SMT_TAC[ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0; field_extension; ring_monomorphism;
    ring_homomorphism; SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET]);;

let PADIC_GALOIS_FROBENIUS_LIFT = prove
 (`!q (k:B ring) (c:C ring) h j M.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k)
                 (h o padic_integer_inclusion q) x}) M
        ==> ?f. f IN group_carrier(galois_group(k,c) j) /\
                !z n. z IN ring_carrier c /\ ~(q divides n) /\
                      ring_pow c z n = ring_1 c
                      ==> f z =
                          ring_pow c z
                           (CARD(ring_carrier
                             (quotient_ring
                               (subring_generated k
                                 {x | integral_element (padic_integer_ring q,k)
                                       (h o padic_integer_inclusion q) x})
                               M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Q = CARD(ring_carrier
          (quotient_ring
            (subring_generated k
              {x | integral_element (padic_integer_ring q,k)
                    ((h:padic_number->B) o
                     padic_integer_inclusion q) x}) M))` THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field_extension(k:B ring,c:C ring) j /\
    ring_char(k:B ring) = 0 /\ ring_homomorphism(k:B ring,c:C ring) j`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
      finite_extension; FIELD_EXTENSION_RING_CHAR; PADIC_NUMBER_FIELD_CHAR;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`j:B->C`; `k:B ring`; `c:C ring`;
    `\e. {t:C->C | t IN group_carrier
                          (galois_group
                            (k:B ring,subfield_generated (c:C ring) e)
                            (j:B->C)) /\
                   !z n. z IN e /\ ~(q divides n) /\
                         ring_pow c z n = ring_1 c
                         ==> t z = ring_pow c z Q}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e:C->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      MP_TAC(ASSUME `e IN finite_galois_subfields(k,c) (j:B->C)`) THEN
      REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `finite_extension(padic_number_field q,subfield_generated c e)
         ((j:B->C) o (h:padic_number->B))` ASSUME_TAC THENL
       [ASM_SMT_TAC[FINITE_EXTENSION_TRANS];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`;
        `(j:B->C) o (h:padic_number->B)`]
        PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:C->bool` STRIP_ASSUME_TAC o
        last o CONJUNCTS) THEN
      MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`;
        `(j:B->C) o (h:padic_number->B)`;
        `m:C->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`q:num`; `fd:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < f ==> ~(f = 0)`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!z n. z IN e /\ ~(q divides n) /\ ring_pow c z n = ring_1 c
              ==> ring_pow (c:C ring) z (q EXP fd - 1) = ring_1 c`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`;
          `(j:B->C) o (h:padic_number->B)`; `m:C->bool`; `z:C`; `n:num`]
          PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_ORDER) THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
        REWRITE_TAC[RING_POW_SUBFIELD_GENERATED; SUBFIELD_GENERATED];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
        `h:padic_number->B`; `j:B->C`; `M:B->bool`; `q EXP fd - 1`]
        PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `f0:C->C` (X_CHOOSE_THEN `a:num`
        STRIP_ASSUME_TAC)) THEN
ABBREV_TAC
   `eN = ring_carrier(subfield_generated c
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier c /\
                ring_pow c x (q EXP fd - 1) = ring_1 (c:C ring)}))` THEN
SUBGOAL_THEN
   `eN IN finite_galois_subfields(k,c) (j:B->C) /\
    subfield_generated (c:C ring) eN =
    subfield_generated c
     (IMAGE (j:B->C) (ring_carrier k) UNION
      {x | x IN ring_carrier c /\
           ring_pow c x (q EXP fd - 1) = ring_1 (c:C ring)}) /\
    {x | x IN ring_carrier c /\
         ring_pow c x (q EXP fd - 1) = ring_1 (c:C ring)} SUBSET eN`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eN" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS];
      ASM_SMT_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET; ring_homomorphism]];
    ALL_TAC] THEN
MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`; `eN:C->bool`]
    FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e'':C->bool` STRIP_ASSUME_TAC) THEN
MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `eN:C->bool`;
                 `e'':C->bool`; `f0:C->C`] GALOIS_GROUP_LEVEL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:C->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "t0r"))) THEN
REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  EXISTS_TAC `\x. if x IN e then (t0:C->C) x else x` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`;
                   `e'':C->bool`] GALOIS_GROUP_LEVEL_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t0:C->C` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IN_CARRIER) o
     MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET];
MAP_EVERY X_GEN_TAC [`e1:C->bool`; `e2:C->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `t2:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e1:C->bool`;
                   `e2:C->bool`] GALOIS_GROUP_LEVEL_RESTRICTION) THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; GROUP_EPIMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[]]];
ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_ELEMENT]]);;
