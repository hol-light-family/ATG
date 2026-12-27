(* ========================================================================= *)
(* Local fields, the class field theory local side: the Brauer group of a    *)
(* finite extension K of Q_p inside an algebraically closed field c, through *)
(* the cohomology of the units of the finite Galois extensions L of K inside *)
(* c. Section 1 is the bridge from this form to the abstract complete-DVR    *)
(* form of FLT/localfield_unitcoh.ml: the integral closure O_K of Z_p in K   *)
(* is a complete DVR with finite residue field and characteristic 0 whose    *)
(* field of fractions is K (PADIC_FINITE_EXTENSION_COMPLETE_DVR), and a      *)
(* finite Galois L/K is an extension of fraction_ring O_K with the same      *)
(* Galois group and the same integral closure                                *)
(* (PADIC_FINITE_GALOIS_COMPLETE_DVR).                                       *)
(* Section 2 has finite levels of the Brauer group: for n prime to p         *)
(* and K_n = K(mu_n) inside c, H^2(Gal(K_n/K), K_n^x) is cyclic of order     *)
(* [K_n:K] (PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2). Section 3 bounds the   *)
(* units cohomology for solvable groups, in the complete-DVR form:           *)
(* H^2(Gal(l/K), l^x) is finite of order at most [l:K] when Gal(l/K) is      *)
(* solvable (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE), from a generic  *)
(* bound for finite solvable groups (GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE).   *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

needs "FLT/localfield_unitcoh.ml";;
needs "FLT/localfield_cyclo.ml";;

(* ------------------------------------------------------------------------- *)
(* From the integers of a local field to fraction_ring. Three generic facts  *)
(* on integral elements: an element integral over r through g o f is         *)
(* integral over s through g (INTEGRAL_ELEMENT_INTERMEDIATE), integrality    *)
(* over the integral closure of r in k is integrality over r                 *)
(* (INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE), and integrality over r depends  *)
(* only on the values of the map on r (INTEGRAL_ELEMENT_EQ). If a subring r  *)
(* of a field k has k as its field of fractions through I, a field extension *)
(* j of k gives, through the isomorphism fraction_field_map from             *)
(* fraction_ring r onto k, an extension g of fraction_ring r with g o        *)
(* fractionate = j on r, the same image, Galois group and degree, and the    *)
(* same finiteness and Galois property (FIELD_OF_FRACTIONS_BASE_EXTENSION).  *)
(* For K finite over Q_p, the integral closure O_K of Z_p in K is a complete *)
(* DVR with finite residue field and characteristic 0 and field of fractions *)
(* K (PADIC_FINITE_EXTENSION_COMPLETE_DVR, from                              *)
(* PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA and                           *)
(* INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS). So every finite Galois L/K meets    *)
(* the hypotheses of FLT/localfield_unitcoh.ml, with                         *)
(* galois_group(fraction_ring O_K,L) g = galois_group(K,L) j and with the    *)
(* integral closure of O_K in L equal to that of Z_p                         *)
(* (PADIC_FINITE_GALOIS_COMPLETE_DVR).                                       *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EQ = prove
 (`!(r:A ring) (l:B ring) f g x.
        ring_homomorphism(r,l) f /\ ring_homomorphism(r,l) g /\
        (!a. a IN ring_carrier r ==> f a = g a)
        ==> (integral_element (r,l) f x <=> integral_element (r,l) g x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGRAL_ELEMENT_EXPLICIT] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SMT_TAC[RING_SUM_EQ]);;

let PADIC_FINITE_EXTENSION_COMPLETE_DVR = prove
 (`!p (k:B ring) h.
        prime p /\ finite_extension(padic_number_field p,k) h
        ==> DVR(subring_generated k
                 {x | integral_element (padic_integer_ring p,k)
                       (h o padic_integer_inclusion p) x}) /\
            ring_char(subring_generated k
                       {x | integral_element (padic_integer_ring p,k)
                             (h o padic_integer_inclusion p) x}) = 0 /\
            field_of_fractions
             (subring_generated k
               {x | integral_element (padic_integer_ring p,k)
                     (h o padic_integer_inclusion p) x},k) I /\
            ?m. maximal_ideal
                 (subring_generated k
                   {x | integral_element (padic_integer_ring p,k)
                         (h o padic_integer_inclusion p) x}) m /\
                adically_complete
                 (subring_generated k
                   {x | integral_element (padic_integer_ring p,k)
                         (h o padic_integer_inclusion p) x}) m /\
                FINITE(ring_carrier
                 (quotient_ring
                   (subring_generated k
                     {x | integral_element (padic_integer_ring p,k)
                           (h o padic_integer_inclusion p) x}) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(padic_number_field p,k) (h:padic_number->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[finite_extension]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `h:padic_number->B`;
    `extension_degree(padic_number_field p,k) (h:padic_number->B)`;
    `b:num->B`] PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `M:B->bool`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[RING_CHAR_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD_CHAR; RING_CHAR_MONOMORPHIC_IMAGE; field_extension];
    MP_TAC(ISPECL [`padic_integer_ring p`; `k:B ring`; `h:padic_number->B`]
      INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
    REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    EXISTS_TAC `M:B->bool` THEN ASM_REWRITE_TAC[]]);;

let PADIC_FINITE_EXTENSION_CHAR = prove
 (`!p (k:B ring) h.
        prime p /\ finite_extension(padic_number_field p,k) h
        ==> ring_char k = 0`,
  MESON_TAC[PADIC_FINITE_EXTENSION_COMPLETE_DVR; RING_CHAR_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* A generator of the maximal ideal of O_K lies in K and is not zero.        *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_EXTENSION_UNIFORMIZER_NONZERO = prove
 (`!p (k:B ring) h t.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        t IN ring_carrier
              (subring_generated k
                {x | integral_element (padic_integer_ring p,k)
                      (h o padic_integer_inclusion p) x}) /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x})
         (ideal_generated
           (subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                   (h o padic_integer_inclusion p) x}) {t})
        ==> t IN ring_carrier k /\ ~(t = ring_0 k)`,
  ASM_SMT_TAC[PADIC_FINITE_EXTENSION_COMPLETE_DVR;
    RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBRING_GENERATED; IDEAL_GENERATED_0;
    MAXIMAL_IDEAL_0; DVR]);;

let PADIC_FINITE_GALOIS_COMPLETE_DVR = prove
 (`!p (k:B ring) (l:C ring) h j r.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j /\
        r = subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                   (h o padic_integer_inclusion p) x}
        ==> ?m g.
              DVR r /\ maximal_ideal r m /\ adically_complete r m /\
              FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
              finite_extension(fraction_ring r,l) g /\
              galois_extension(fraction_ring r,l) g /\
              galois_group(fraction_ring r,l) g = galois_group(k,l) j /\
              (!x. x IN ring_carrier r
                   ==> g(ring_fractionate r {a | ring_regular r a} x) = j x) /\
              (!x. integral_element (r,l)
                    (g o ring_fractionate r {a | ring_regular r a}) x <=>
                   integral_element (padic_integer_ring p,l)
                    ((j o h) o padic_integer_inclusion p) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:B ring`)) THEN
  MP_TAC(SPEC_ALL PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:B->bool`
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k:B ring,l:C ring) j /\
    ring_homomorphism(padic_integer_ring p,k)
     ((h:padic_number->B) o
      padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_HOMOMORPHISM_COMPOSE; padic_integer_inclusion; padic_number_field;
      RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FIELD_OF_FRACTIONS_BASE_EXTENSION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B#B->bool)->C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`m:B->bool`; `g:(B#B->bool)->C`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:C` THEN
  TRANS_TAC EQ_TRANS `integral_element (r,l) (j:B->C) x` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_EQ; o_THM; RING_HOMOMORPHISM_COMPOSE; field_extension;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE;
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `k:B ring`; `l:C ring`;
      `(h:padic_number->B) o padic_integer_inclusion p`;
      `j:B->C`; `x:C`] INTEGRAL_ELEMENT_OVER_INTEGRAL_CLOSURE) THEN
    ASM_REWRITE_TAC[o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The level K_n = K(mu_n), n prime to p, in the complete-DVR form: K_n is   *)
(* finite Galois over K, and through the base extension g of fraction_ring   *)
(* O_K it has a generator s of its Galois group and a maximal ideal Q of the *)
(* integral closure of O_K with trivial inertia group.                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_ROOTS_OF_UNITY_UNRAMIFIED_DVR = prove
 (`!p (k:B ring) (l:C ring) h j n kn r.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(p divides n) /\
        kn = subfield_generated l
              (IMAGE j (ring_carrier k) UNION
               {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}) /\
        r = subring_generated k
             {x | integral_element (padic_integer_ring p,k)
                   (h o padic_integer_inclusion p) x}
        ==> finite_extension(k,kn) j /\ galois_extension(k,kn) j /\
            (!x. integral_element (padic_integer_ring p,k)
                  (h o padic_integer_inclusion p) x
                 ==> integral_element (padic_integer_ring p,kn)
                      ((j o h) o padic_integer_inclusion p) (j x)) /\
            ?m g s Q.
              DVR r /\ maximal_ideal r m /\ adically_complete r m /\
              FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
              finite_extension(fraction_ring r,kn) g /\
              galois_extension(fraction_ring r,kn) g /\
              galois_group(fraction_ring r,kn) g = galois_group(k,kn) j /\
              (!x. integral_element (r,kn)
                    (g o ring_fractionate r {a | ring_regular r a}) x <=>
                   integral_element (padic_integer_ring p,kn)
                    ((j o h) o padic_integer_inclusion p) x) /\
              s IN group_carrier(galois_group(k,kn) j) /\
              subgroup_generated (galois_group(k,kn) j) {s} =
              galois_group(k,kn) j /\
              maximal_ideal
               (subring_generated kn
                 {x | integral_element (r,kn)
                       (g o ring_fractionate r {a | ring_regular r a}) x})
               Q /\
              group_carrier
               (inertia_group (fraction_ring r,kn) g
                 (subring_generated kn
                   {x | integral_element (r,kn)
                         (g o ring_fractionate r {a | ring_regular r a}) x})
                 Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`; `h:padic_number->B`;
                 `j:B->C`; `M1:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fr:C->C` (X_CHOOSE_THEN `a:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ ring_char k = 0 /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; PADIC_FINITE_EXTENSION_CHAR; DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `kn = subfield_generated l
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})`
   (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,k)
     ((h:padic_number->B) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; padic_integer_inclusion; padic_number_field;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE;
      finite_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `k:B ring`; `kn:C ring`;
    `h:padic_number->B`; `j:B->C`; `r:B ring`]
   PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN
   `r = subring_generated k
         {x | integral_element (padic_integer_ring p,k)
               ((h:padic_number->B) o
                padic_integer_inclusion p) x}`
   (ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `m:B->bool = M1` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[DVR; local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:B. t IN ring_carrier r /\ ideal_generated r {t} = M1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring p,kn)
          (((j:B->C) o (h:padic_number->B)) o
           padic_integer_inclusion p) x} =
    {x | integral_element (r,kn)
          ((g:(B#B->bool)->C) o ring_fractionate r {a | ring_regular r a})
          x}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `os = {x | integral_element (r,kn)
               ((g:(B#B->bool)->C) o ring_fractionate r {a | ring_regular r a})
               x}` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `{x | integral_element (padic_integer_ring p,kn)
          (((j:B->C) o (h:padic_number->B)) o
           padic_integer_inclusion p) x} = os`]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated kn os) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; finite_extension;
       field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `r:B ring`)) THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
      ASSUME `ring_homomorphism(padic_integer_ring p,k)
      ((h:padic_number->B) o padic_integer_inclusion p)`;
      IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `os:C->bool`)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (subring_generated kn os)
     {(g:(B#B->bool)->C)(ring_fractionate r {a:B | ring_regular r a} t)} =
    M2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_IMAGE_IDEAL_GENERATED; IMAGE_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`; `M1:B->bool`;
                 `t:B`; `os:C->bool`; `subring_generated kn os:C ring`;
                 `M2:C->bool`] COMPLETE_DVR_UNRAMIFIED_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`M1:B->bool`; `g:(B#B->bool)->C`; `fr:C->C`; `M2:C->bool`] THEN
  ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2 = prove
 (`!p (k:B ring) (l:C ring) h j n kn.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(p divides n) /\
        kn = subfield_generated l
              (IMAGE j (ring_carrier k) UNION
               {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})
        ==> cyclic_group
             (FST(group_cohomology (galois_group(k,kn) j)
                   (unit_group kn,\i x. group_zpow (unit_group kn) x i)
                   (\f x. f x) 2)) /\
            group_carrier
             (FST(group_cohomology (galois_group(k,kn) j)
                   (unit_group kn,\i x. group_zpow (unit_group kn) x i)
                   (\f x. f x) 2))
            HAS_SIZE extension_degree(k,kn) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `k:B ring`; `l:C ring`; `h:padic_number->B`; `j:B->C`; `n:num`;
    `kn:C ring`;
    `subring_generated k
      {x | integral_element (padic_integer_ring p,k)
            ((h:padic_number->B) o
             padic_integer_inclusion p) x}`]
   PADIC_ROOTS_OF_UNITY_UNRAMIFIED_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `r = subring_generated k
         {x | integral_element (padic_integer_ring p,k)
               ((h:padic_number->B) o
                padic_integer_inclusion p) x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT2))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
   (X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `Q:C->bool` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`; `m:B->bool`;
                 `s:C->C`; `Q:C->bool`]
    GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_UNRAMIFIED) THEN
  ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD]);;

(* ------------------------------------------------------------------------- *)
(* H^2 of the units for solvable Galois groups. Let G be a finite solvable   *)
(* group and M a G-module with H^1(H,M) = 0 for every subgroup H. If         *)
(* H^2(H/N,M^N) is finite of order at most |H/N| whenever N is normal of     *)
(* prime index in a subgroup H, then H^2(G,M) is finite of order at most |G| *)
(* (GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE). The proof runs down a composition  *)
(* series with factors of prime order (SOLVABLE_GROUP_PRIME_ORDER_CHAIN).    *)
(* Each step uses inflation-restriction in degree 2                          *)
(* (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT of                     *)
(* FLT/contcohomology.ml) and the count CARD_GROUP_EXACTNESS_LE: an exact    *)
(* sequence X -> Y -> Z with X and Z finite has |Y| <= |X| |Z|. Both are in  *)
(* FLT/contcohomology.ml.                                                    *)
(*                                                                           *)
(* For the units of a finite Galois extension l/k: every subgroup H of       *)
(* Gal(l/k) is the Galois group of l over its fixed field, so Hilbert 90     *)
(* holds for H (GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP). For N normal in    *)
(* Gal(l/k), H^i(G/N,(l^x)^N) is isomorphic to H^i(Gal(F_N/k),F_N^x), where  *)
(* F_N is the fixed field of N (GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP, *)
(* an instance of GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP of               *)
(* FLT/kummer.ml, which rests on                                             *)
(* GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM of FLT/contcohomology.ml).    *)
(* In the complete-DVR form of FLT/localfield_unitcoh.ml, the integral       *)
(* closure of r in a finite extension is again a complete DVR with finite    *)
(* residue field and characteristic 0                                        *)
(* (COMPLETE_DVR_FINITE_EXTENSION_INTEGERS). So for N normal in H with H/N   *)
(* cyclic, H^2(H/N,(l^x)^N) has |H/N| elements                               *)
(* (GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP), by                          *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC over the fixed field of H.    *)
(* Hence H^2(Gal(l/K),l^x) is finite of order at most [l:K] when Gal(l/K) is *)
(* solvable (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE, with solvability *)
(* a hypothesis).                                                            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_SUBGROUP_FIXED_FIELD = prove
 (`!(h:A->B) k l H.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> subgroup_generated (galois_group(k,l) h) H =
            galois_group(subfield_generated l (fixed_field l H),l) I /\
            finite_extension(subfield_generated l (fixed_field l H),l) I /\
            galois_extension(subfield_generated l (fixed_field l H),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_EXTENSION_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUPS_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GENERATED;
     GALOIS_GROUP];
    ALL_TAC] THEN
  ASM_SMT_TAC[GALOIS_EXTENSION_INTERMEDIATE; I_O_ID; finite_extension;
    FINITE_EXTENSION_SUBFIELD_GENERATED]);;

let GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP = prove
 (`!(h:A->B) k l H.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> trivial_group
             (FST(group_cohomology (subgroup_generated (galois_group(k,l) h) H)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x) 1))`,
  ASM_SMT_TAC[GALOIS_GROUP_SUBGROUP_FIXED_FIELD;
    GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP]);;

let GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP = prove
 (`!(h:A->B) k l N i.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        N normal_subgroup_of galois_group(k,l) h
        ==> FST(group_cohomology (quotient_group (galois_group(k,l) h) N)
                 (subgroup_generated (unit_group l)
                   (group_invariants
                     (subgroup_generated (galois_group(k,l) h) N)
                     (unit_group l,\j x. group_zpow (unit_group l) x j)
                     (\f x. f x)),
                  \j x. group_zpow (unit_group l) x j)
                 (group_quotient_action (\f x. f x)) i)
            isomorphic_group
            FST(group_cohomology
                 (galois_group(k,subfield_generated l (fixed_field l N)) h)
                 (unit_group(subfield_generated l (fixed_field l N)),
                  \j x. group_zpow
                         (unit_group(subfield_generated l (fixed_field l N)))
                         x j)
                 (\f x. f x) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(SPEC_ALL GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = fixed_field (l:B ring) (N:(B->B)->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ field_extension(k:A ring,l) (h:A->B) /\
    galois_extension(k,subfield_generated l s) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
     GALOIS_EXTENSION_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(k:A ring,l:B ring) h`;
    `galois_group(k:A ring,subfield_generated (l:B ring) s) h`;
    `N:(B->B)->bool`; `l:B ring`; `s:B->bool`; `i:num`]
   GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; GALOIS_GROUP_RESTRICTION_NORMAL;
    GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [UNDISCH_THEN
     `group_carrier(galois_group(subfield_generated (l:B ring) s,l) I) = N`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM;
                CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_INTERMEDIATE; FUN_EQ_THM; I_THM] THEN
    MESON_TAC[];
    ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM;
                  GROUP_ISOMORPHISM_IMP_ISOMORPHIC; ISOMORPHIC_GROUP_SYM]]);;

let COMPLETE_DVR_FINITE_EXTENSION_INTEGERS = prove
 (`!r (l:B ring) h m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h
        ==> DVR(subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a:A | ring_regular r a}) x}) /\
            ring_char(subring_generated l
                       {x | integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             x}) = 0 /\
            field_of_fractions
             (subring_generated l
               {x | integral_element (r,l)
                     (h o ring_fractionate r {a | ring_regular r a}) x},l) I /\
            ?m'. maximal_ideal
                  (subring_generated l
                    {x | integral_element (r,l)
                          (h o ring_fractionate r {a | ring_regular r a}) x})
                  m' /\
                 adically_complete
                  (subring_generated l
                    {x | integral_element (r,l)
                          (h o ring_fractionate r {a | ring_regular r a}) x})
                  m' /\
                 FINITE(ring_carrier
                  (quotient_ring
                    (subring_generated l
                      {x | integral_element (r,l)
                            (h o ring_fractionate r {a | ring_regular r a})
                            x}) m'))`,
  ASM_SMT_TAC[FINITE_EXTENSION_FREE_BASIS; RING_CHAR_EQ_0; EXTENSION_DEGREE_EQ_0; DVR;
    PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL;
    COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA; COMPLETE_DVR_INTEGRAL_CLOSURE;
    RING_CHAR_SUBRING_GENERATED; INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS;
    FINITE_IMP_ALGEBRAIC_EXTENSION; finite_extension; field_extension;
    RING_CHAR_MONOMORPHIC_IMAGE; RING_MONOMORPHISM_FRACTIONATE]);;

let GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP = prove
 (`!(r:A ring) (l:B ring) h m H N.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        H subgroup_of galois_group(fraction_ring r,l) h /\
        N normal_subgroup_of
        subgroup_generated (galois_group(fraction_ring r,l) h) H /\
        cyclic_group
         (quotient_group
           (subgroup_generated (galois_group(fraction_ring r,l) h) H) N)
        ==> group_carrier
             (FST(group_cohomology
               (quotient_group
                 (subgroup_generated (galois_group(fraction_ring r,l) h) H) N)
               (subgroup_generated (unit_group l)
                 (group_invariants
                   (subgroup_generated
                     (subgroup_generated (galois_group(fraction_ring r,l) h) H)
                     N)
                   (unit_group l,\j x. group_zpow (unit_group l) x j)
                   (\f x. f x)),
                \j x. group_zpow (unit_group l) x j)
               (group_quotient_action (\f x. f x)) 2))
            HAS_SIZE
            CARD(group_carrier
                  (quotient_group
                    (subgroup_generated (galois_group(fraction_ring r,l) h) H)
                    N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`;
                 `H:(B->B)->bool`] GALOIS_GROUP_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fh = subfield_generated (l:B ring) (fixed_field l H)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `fn = subfield_generated (l:B ring) (fixed_field l N)` THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`; `N:(B->B)->bool`; `2`]
    GALOIS_GROUP_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG
    (MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th)]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`] GALOIS_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N:(B->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:B->B`; `fh:B ring`; `l:B ring`; `fixed_field l N:B->bool`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group (galois_group(fh,l) I)
                        (N:(B->B)->bool))) =
    CARD(group_carrier(galois_group(fh:B ring,fn:B ring) I))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_CARD_IMP; FINITE_GALOIS_GROUP; ISOMORPHIC_GROUP_CARD_EQ;
      FINITE_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(galois_group(fh:B ring,fn:B ring) I)` MP_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_CYCLICITY];
    REWRITE_TAC[cyclic_group] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`]
    GALOIS_CORRESPONDENCE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(B->B)->bool` o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fh:B ring`; `h:(A#A->bool)->B`; `m:A->bool`]
    COMPLETE_DVR_FINITE_EXTENSION_INTEGERS) THEN
  ASM_SMT_TAC[FIELD_OF_FRACTIONS_BASE_EXTENSION; finite_extension;
    GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC; FINITE_EXTENSION_SUBFIELD_GENERATED]);;

let GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE = prove
 (`!(r:A ring) (l:B ring) h m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        solvable_group(galois_group(fraction_ring r,l) h)
        ==> FINITE(group_carrier(FST(group_cohomology
                     (galois_group(fraction_ring r,l) h)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) /\
            CARD(group_carrier(FST(group_cohomology
                     (galois_group(fraction_ring r,l) h)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) <=
            CARD(group_carrier(galois_group(fraction_ring r,l) h))`,
  ASM_SMT_TAC[GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE; FINITE_GALOIS_GROUP;
    GROUP_MODULE_GALOIS_UNIT_GROUP; GALOIS_SUBGROUP_COHOMOLOGY_1_UNIT_GROUP;
    GALOIS_SUBQUOTIENT_COHOMOLOGY_2_UNIT_GROUP; PRIME_ORDER_IMP_CYCLIC_GROUP;
    FINITE_QUOTIENT_GROUP; FINITE_SUBGROUP_GENERATED; HAS_SIZE]);;
