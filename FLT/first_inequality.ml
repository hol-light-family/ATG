(* ========================================================================= *)
(* The first inequality of global class field theory for a cyclic extension: *)
(* for a Galois extension l/k of number fields with cyclic group G, the norm *)
(* index [I_k : k^x N(I_l)] is finite and divisible by [l:k]                 *)
(* (NUMBER_FIELD_FIRST_INEQUALITY). The index is the order of the quotient   *)
(* of the units of adele_ring k by the product (group_setmul) of             *)
(* principal_ideles k and the image of idelic_norm (k,l) h of                *)
(* FLT/adele_basechange.ml. The route is the Herbrand quotient. The idele    *)
(* class group C_l = I_l/l^x has h(C_l) = [l:k]                              *)
(* (IDELE_CLASS_GROUP_TATE_COHOMOLOGY of FLT/sidele_cohomology.ml), and      *)
(* H^0_T(G, C_l) is isomorphic to I_k/k^x N(I_l). The ideles of k map to     *)
(* those of l by adele_transport (k,l) h of FLT/adele_galois.ml, and the     *)
(* file adds no constants.                                                   *)
(*                                                                           *)
(* Section 1 has the base change of adeles. For a ring homomorphism h : k -> *)
(* l of number fields, adele_transport (k,l) h sends z at the infinite       *)
(* places to g |-> z(g o h), and at a nonzero prime Q of O_l it takes the    *)
(* component at the contraction p = h^-1(Q), a nonzero prime with h(p) in Q, *)
(* into L_Q by the monomorphism K_p -> L_Q of the completions, which extends *)
(* the map of the completed integers (FINITE_ADELE_BASECHANGE_LOCAL). It is  *)
(* a ring homomorphism of the finite adeles                                  *)
(* (RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE, by                            *)
(* RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE: only finitely many    *)
(* primes lie above the primes where an adele is not integral). Both         *)
(* transports are monomorphisms with images fixed by galois_group(k,l) h     *)
(* (INFINITE_ADELE_BASECHANGE, as every complex embedding of k extends to l; *)
(* FINITE_ADELE_BASECHANGE, as there are primes above every p and the Galois *)
(* group permutes the completions compatibly,                                *)
(* ADIC_COMPLETION_FIELD_HOM_GALOIS). So adele_transport (k,l) h is a ring   *)
(* monomorphism A_k -> A_l compatible with the diagonal maps, with           *)
(* Galois-fixed image (ADELE_BASECHANGE).                                    *)
(*                                                                           *)
(* Section 2 is Galois descent, for l/k Galois. A Galois-fixed infinite      *)
(* adele of l is constant on the extensions of each embedding of k, on which *)
(* G acts transitively                                                       *)
(* (GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL), so it is a base   *)
(* change (INFINITE_ADELE_BASECHANGE_FIXED). At a prime Q above p the        *)
(* decomposition group is the Galois group of L_Q/K_p                        *)
(* (NUMBER_FIELD_COMPLETION_GALOIS of FLT/sidele_cohomology.ml), so a fixed  *)
(* component lies in K_p (FIXED_FIELD_GALOIS_GROUP), and G permutes the      *)
(* primes above p transitively (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE). An    *)
(* element of K_p whose image in L_Q is an integral unit is an integral unit *)
(* (ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT, by                              *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION). So every Galois-fixed      *)
(* finite idele of l is the base change of a finite idele of k               *)
(* (FINITE_IDELE_BASECHANGE_FIXED), and likewise for ideles                  *)
(* (IDELE_BASECHANGE_FIXED). An adele of k whose base change is principal is *)
(* principal (PRINCIPAL_IDELES_BASECHANGE: if the base change is adele_map l *)
(* y then y is fixed by G, so it comes from k), so the base change of b is   *)
(* principal iff b is (PRINCIPAL_IDELES_BASECHANGE_EQ).                      *)
(*                                                                           *)
(* Section 3 identifies the idelic norm with the Galois norm. At a prime P   *)
(* of O_l above p, the product of the conjugates of u in L_P under the       *)
(* decomposition group is the image of the local norm of u from L_P to K_p   *)
(* (NUMBER_FIELD_COMPLETION_NORM_PRODUCT, from the Library's                 *)
(* ALGEBRA_TRACE_NORM_GALOIS). G is the disjoint union of the sets {f | f(P) *)
(* = Q} over the primes P above p, each a coset of the decomposition group   *)
(* of P, so the product over G of the components at Q of the conjugates of a *)
(* finite adele w is the image in L_Q of the component at p of               *)
(* finite_idelic_norm (k,l) h w (FINITE_IDELE_GALOIS_NORM_COMPONENT). At an  *)
(* embedding g of l the products over G and over the extensions of g o h to  *)
(* l agree (INFINITE_IDELE_GALOIS_NORM_COMPONENT). So the norm of the        *)
(* G-module of ideles, the product of the conjugates (group_module_norm of   *)
(* Algebra/group_modules.ml), is the base change of the idelic norm          *)
(* (IDELE_GALOIS_NORM).                                                      *)
(*                                                                           *)
(* Section 4 has the invariant idele classes, for G cyclic with generator s. *)
(* If the class of an idele x is fixed, then s(x)/x is a principal idele     *)
(* adele_map l c. The product of the conjugates of s(x)/x telescopes         *)
(* (RING_PRODUCT_GROUP_TRANSLATION), so c has norm 1 and c = b/s(b) for a    *)
(* unit b of l by Hilbert 90 (the Library's HILBERT_90_CYCLIC). Then the     *)
(* product of x and the principal idele of b is fixed, hence a base change,  *)
(* so x is the base change of an idele of k times a principal idele          *)
(* (IDELE_CLASS_INVARIANT). So the G-invariants of the quotient module C_l   *)
(* are the classes of the base changes of the ideles of k                    *)
(* (IDELE_CLASS_INVARIANTS).                                                 *)
(*                                                                           *)
(* Section 5 computes H^0_T(G, C_l). The norm of the module C_l sends the    *)
(* class of y to the class of the base change of its idelic norm, so its     *)
(* image is the set of these classes (IDELE_CLASS_NORMS, by                  *)
(* IDELE_GALOIS_NORM and GROUP_MODULE_HOMOMORPHISM_NORM for the quotient     *)
(* map), and the class of the base change of an idele a of k is such a norm  *)
(* class iff a lies in k^x N(I_l) (IDELE_CLASS_NORM_KERNEL, by               *)
(* PRINCIPAL_IDELES_BASECHANGE_EQ and the injectivity of base change). So a  *)
(* |-> the class of its base change maps I_k onto the invariants, the norm   *)
(* classes pull back to k^x N(I_l), and the first isomorphism theorem gives  *)
(* H^0_T(G, C_l) isomorphic to I_k/k^x N(I_l)                                *)
(* (IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT). Section 6 combines this    *)
(* with |H^0_T(G, C_l)| = [l:k] |H^-1_T(G, C_l)|                             *)
(* (NUMBER_FIELD_FIRST_INEQUALITY).                                          *)
(*                                                                           *)
(* The file loads FLT/sidele_cohomology.ml.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 43 theorems of this file are kept.  *)

needs "FLT/sidele_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Base change of adeles. For a homomorphism h : k -> l of number fields,    *)
(* adele_transport (k,l) h is a ring monomorphism of the adeles, compatible  *)
(* with the diagonal maps, with image fixed by the Galois group              *)
(* (ADELE_BASECHANGE).                                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_BASECHANGE_LOCAL = prove
 (`!k l (h:A->B) Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k)
             {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} /\
            ~({a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} =
              {ring_0 k}) /\
            IMAGE h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}
            SUBSET Q /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k)
               {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q) /\
            !y. y IN ring_carrier(adic_completion_ring (ring_of_integers k)
                      {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})
                ==> adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h
                     {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k)
                         {a | a IN ring_carrier(ring_of_integers k) /\
                              h a IN Q})
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k)
                               {a | a IN ring_carrier(ring_of_integers k) /\
                                    h a IN Q}) a} y) =
                    ring_fractionate
                      (adic_completion_ring (ring_of_integers l) Q)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) Q) a}
                     (adic_completion_ring_hom (ring_of_integers l) Q h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->
      B) a IN Q}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `Q:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers k:A ring) p)`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers l:B ring) Q)`;
                 `adic_completion_field_hom
                   (ring_of_integers k:A ring,ring_of_integers l:B ring)
                   h p Q`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; adic_completion_field_hom;
    RING_MONOMORPHISM_RING_OF_INTEGERS; FIELD_HOMOMORPHISM_IMP_MONOMORPHISM;
    NUMBER_FIELD_IMP_FIELD; RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL]);;

let RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_homomorphism
             (finite_adele_ring(ring_of_integers k),
              finite_adele_ring(ring_of_integers l))
             (finite_adele_transport
               (ring_of_integers k,ring_of_integers l) h)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [finite_adele_ring] THEN
  SIMP_TAC[RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE;
    SUBRING_ADIC_COMPLETION_INTEGERS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; finite_adele_transport;
                RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o
       MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1)))) THEN
    MP_TAC(ISPECL
     [`\P. fraction_ring(adic_completion_ring (ring_of_integers k)
                          (P:A->bool))`;
      `{P | prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0(ring_of_integers k):A})}`;
      `\P. IMAGE (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) (P:A->bool))
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) a})
                 (ring_carrier(adic_completion_ring (ring_of_integers k) P))`;
      `p:A->bool`] RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM finite_adele_ring; RING_OF_INTEGERS;
      IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[o_THM; finite_adele_transport; RESTRICTION; IN_ELIM_THM;
      RING_OF_INTEGERS];
    X_GEN_TAC `x:finite_adele` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\p. {Q | prime_ideal (ring_of_integers l) Q /\
                              IMAGE (h:A->B) p SUBSET Q})
                    {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k}) /\
                         ~(x p IN
                           IMAGE (ring_fractionate
                                   (adic_completion_ring
                                     (ring_of_integers k) p)
                                   {a | ring_regular
                                         (adic_completion_ring
                                           (ring_of_integers k) p) a})
                                 (ring_carrier(adic_completion_ring
                                   (ring_of_integers k) p)))})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[FINITE_IMAGE; NUMBER_FIELD_PRIME_IDEALS_ABOVE;
        NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    STRIP_TAC THEN EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(finite_adele_transport (ring_of_integers k,ring_of_integers l)
         (h:A->B) x Q IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers l) Q)
                      a})
              (ring_carrier(adic_completion_ring (ring_of_integers l) Q)))` THEN
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k) (p:A->bool)` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM; PRIME_IMP_RING_IDEAL;
      RING_HOMOMORPHISM_RING_OF_INTEGERS]]);;

let INFINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism(infinite_adele_ring k,infinite_adele_ring l)
                             (infinite_adele_transport (k,l) h) /\
            !f z. f IN group_carrier(galois_group(k,l) h)
                  ==> infinite_adele_transport (l,l) f
                       (infinite_adele_transport (k,l) h z) =
                      infinite_adele_transport (k,l) h z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_monomorphism; RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
                 INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:(A->complex)->complex`; `w:(A->complex)->complex`]
    THEN STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(z:(A->complex)->complex) IN
       cartesian_product (complex_embeddings k) (\g. (:complex))`;
      `(w:(A->complex)->complex) IN
       cartesian_product (complex_embeddings k) (\g. (:complex))`] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_UNIV] THEN
    REPEAT DISCH_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `e:A->complex` THEN
    ASM_CASES_TAC `(e:A->complex) IN complex_embeddings k` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `e:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  IN_ELIM_THM]] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:B->complex) IN complex_embeddings l /\
                  RESTRICTION (ring_carrier k) (g o (h:A->B)) = e`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; o_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:B->complex`) THEN
    ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_COMPOSE; GALOIS_GROUP_RING_HOMOMORPHISM] THEN
    ASM_SMT_TAC[INFINITE_ADELE_TRANSPORT_EQ; o_THM; IN_GALOIS_GROUP]]);;

let FINITE_ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism
             (finite_adele_ring(ring_of_integers k),
              finite_adele_ring(ring_of_integers l))
             (finite_adele_transport (ring_of_integers k,ring_of_integers l)
                                     h) /\
            (!x. x IN ring_carrier k
                 ==> finite_adele_transport
                      (ring_of_integers k,ring_of_integers l) h
                      (finite_adele_map (ring_of_integers k,k) I x) =
                     finite_adele_map (ring_of_integers l,l) I (h x)) /\
            (!f x. f IN group_carrier(galois_group(k,l) h) /\
                   x IN ring_carrier(finite_adele_ring(ring_of_integers k))
                   ==> finite_adele_transport
                        (ring_of_integers l,ring_of_integers l) f
                        (finite_adele_transport
                          (ring_of_integers k,ring_of_integers l) h x) =
                       finite_adele_transport
                        (ring_of_integers k,ring_of_integers l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
          ==> finite_adele_transport (ring_of_integers k,ring_of_integers l)
               h x Q =
              adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}
               Q (x {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})`
  (LABEL_TAC "comp") THENL
   [SIMP_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
             RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_monomorphism; RING_HOMOMORPHISM_FINITE_ADELE_BASECHANGE]
    THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k:A})`
    THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SMT_TAC[ring_monomorphism];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
    THEN ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                         RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers l,ring_of_integers l) (f:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `P = {b | b IN ring_carrier(ring_of_integers l) /\
                       (f:B->B) b IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
                 `finite_adele_transport (ring_of_integers k,ring_of_integers l)
                   (h:A->B) x`; `P:B->bool`; `Q:B->bool`]
    FINITE_ADELE_GALOIS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "comp" (fun th -> ASM_SIMP_TAC[]) THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN P} =
    {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q}`
  SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SMT_TAC[IN_GALOIS_GROUP; RING_OF_INTEGERS_SUBSET;
     RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_GALOIS THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "P" THEN EXPAND_TAC "p" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_RING_OF_INTEGERS;
      IN_GALOIS_GROUP; RING_OF_INTEGERS_SUBSET];
    UNDISCH_TAC
     `x IN ring_carrier(finite_adele_ring(ring_of_integers(k:A ring)))` THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
      RING_OF_INTEGERS]]);;

let ADELE_BASECHANGE = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> ring_monomorphism(adele_ring k,adele_ring l)
                             (adele_transport (k,l) h) /\
            (!x. x IN ring_carrier k
                 ==> adele_transport (k,l) h (adele_map k x) =
                     adele_map l (h x)) /\
            (!f x. f IN group_carrier(galois_group(k,l) h) /\
                   x IN ring_carrier(adele_ring k)
                   ==> adele_transport (l,l) f (adele_transport (k,l) h x) =
                       adele_transport (k,l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_BASECHANGE) THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                    RING_HOMOMORPHISM_PAIRED2; ETA_AX];
    ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS; adele_transport];
    ASM_SIMP_TAC[adele_map; adele_transport; INFINITE_ADELE_TRANSPORT_MAP];
    ASM_SIMP_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS; adele_transport]]);;

(* ------------------------------------------------------------------------- *)
(* For the completion map K_p -> L_Q of an extension of number fields, an    *)
(* element of K_p whose image in L_Q is an integral unit is an integral unit *)
(* (ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT).                                *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT = prove
 (`!k l (h:A->B) p Q t.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        t IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers k) p)) /\
        ring_unit
         (subring_generated
           (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
           (IMAGE (ring_fractionate
             (adic_completion_ring (ring_of_integers l) Q)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) Q) a})
                  (ring_carrier(adic_completion_ring (ring_of_integers l) Q))))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
           h p Q t)
        ==> ring_unit
             (subring_generated
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))
               (IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) p)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) p) a})
                      (ring_carrier(adic_completion_ring
                        (ring_of_integers k) p))))
             t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT; DEDEKIND_RING_OF_INTEGERS;
    RING_OF_INTEGERS; RING_HOMOMORPHISM_0;
    DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION; DEDEKIND_RAMIFICATION_INDEX_NONZERO;
    INT_ENTIRE; RING_MONOMORPHISM_RING_OF_INTEGERS;
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
    RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Galois descent of ideles. For l/k Galois the Galois-fixed ideles of l are *)
(* the base changes of the ideles of k (IDELE_BASECHANGE_FIXED), and the     *)
(* base change of an adele is principal iff the adele is                     *)
(* (PRINCIPAL_IDELES_BASECHANGE_EQ).                                         *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        z IN ring_carrier(infinite_adele_ring l) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> infinite_adele_transport (l,l) f z = z)
        ==> ?w. w IN ring_carrier(infinite_adele_ring k) /\
                infinite_adele_transport (k,l) h w = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM] o
    check (fun th -> is_comb(concl th) && is_comb(rand(concl th)) &&
      can (find_term (fun t -> try fst(dest_const t) = "infinite_adele_ring"
                               with Failure _ -> false)) (concl th))) THEN
  SUBGOAL_THEN
   `!g g'. g IN complex_embeddings l /\ g' IN complex_embeddings l /\
           (!x. x IN ring_carrier k ==> g'((h:A->B) x) = g(h x))
           ==> (z:(B->complex)->complex) g' = z g`
  (LABEL_TAC "conj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`]
      GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION;
                   FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING] THEN
      UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `g':B->complex` o CONJUNCT2 o
      GEN_REWRITE_RULE I [SURJ] o CONJUNCT2 o GEN_REWRITE_RULE I [BIJ]) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(g':B->complex) IN complex_embeddings l` THEN
      ASM_SIMP_TAC[complex_embeddings; ring_homomorphism_extensions; IN_ELIM_THM;
        o_THM];
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` (STRIP_ASSUME_TAC o BETA_RULE))] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:B->complex` o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> ?g. g IN complex_embeddings l /\
                !x. x IN ring_carrier k ==> g((h:A->B) x) = e x`
  MP_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `e:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      UNDISCH_TAC `(e:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                  complex_embeddings; IN_ELIM_THM] THEN
      MESON_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `ext:(A->complex)->(B->complex)` THEN DISCH_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings (k:A ring))
     (\e. (z:(B->complex)->complex) (ext e))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ; RESTRICTION; RING_HOMOMORPHISM_IN_CARRIER;
      o_THM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `(z:(B->complex)->complex) IN
                 cartesian_product (complex_embeddings l) (\g. (:complex))` THEN
    ASM_SIMP_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL]] THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_COMPOSE; RESTRICTION; o_THM]);;

(* ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT is in section 1.                  *)

let FINITE_IDELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        ring_unit (finite_adele_ring(ring_of_integers l)) y /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> finite_adele_transport (ring_of_integers l,ring_of_integers l)
                  f y = y)
        ==> ?x. ring_unit (finite_adele_ring(ring_of_integers k)) x /\
                finite_adele_transport (ring_of_integers k,ring_of_integers l)
                 h x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [RING_UNIT_FINITE_ADELE_RING]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> ring_unit (fraction_ring(adic_completion_ring
                        (ring_of_integers (l:B ring)) Q))
                      ((y:finite_adele_b) Q)` (LABEL_TAC "yu") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(y:finite_adele_b) IN
      cartesian_product
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
       (\Q. {z | ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q)) z})` THEN
    ASM_SIMP_TAC[cartesian_product; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
            ==> prime_ideal (ring_of_integers l) (a p) /\
                IMAGE (h:A->B) p SUBSET a p`
  (X_CHOOSE_THEN `a:(A->bool)->B->bool` (LABEL_TAC "a")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?t. ring_unit (fraction_ring(adic_completion_ring
                            (ring_of_integers k) p)) t /\
                adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) (h:A->B) p (a p) t =
                y (a p)`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_COMPLETION_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p ((a:(A->bool)->B->bool) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
         ((a:(A->bool)->B->bool) p))`]
     FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(y:finite_adele_b) ((a:(A->bool)->B->bool) p)` o MATCH_MP (SET_RULE
       `s = t ==> !x:adic_number_b. x IN s ==> x IN t`))
    THEN ANTS_TAC THENL
     [REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      X_GEN_TAC `g:adic_number_b-> adic_number_b` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM])
      THEN
      DISCH_THEN(MP_TAC o SPEC `g:adic_number_b-> adic_number_b` o
       MATCH_MP (SET_RULE `IMAGE (f:C->D) s = t ==> !y. y IN t
         ==> ?x. x IN s /\ f x = y`) o
       CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[FINITE_ADELE_GALOIS_COMPONENT];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_IMAGE; DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; field_of_fractions; FIELD_UNIT;
      RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:finite_adele` THEN
  DISCH_THEN(LABEL_TAC "t") THEN
  EXISTS_TAC
   `RESTRICTION {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})}
     (t:finite_adele)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\Q. {a | a IN ring_carrier(ring_of_integers k) /\
                      (h:A->B) a IN Q})
            {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
                 ~ring_unit
                   (subring_generated
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) Q))
                     (IMAGE (ring_fractionate
                              (adic_completion_ring (ring_of_integers l) Q)
                              {a | ring_regular
                                    (adic_completion_ring
                                      (ring_of_integers l) Q) a})
                            (ring_carrier
                              (adic_completion_ring (ring_of_integers l) Q))))
                   ((y:finite_adele_b) Q)}`
    THEN CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; RESTRICTION] THEN
    X_GEN_TAC `p:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `(a:(A->bool)->B->bool) p` THEN
    USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SMT_TAC[ADIC_COMPLETION_FIELD_HOM_INTEGRAL_UNIT; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
      RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `(y:finite_adele_b) IN
      cartesian_product
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})}
       (\Q. {z | ring_unit (fraction_ring(adic_completion_ring
                              (ring_of_integers l) Q)) z})` THEN
    ASM_SIMP_TAC[cartesian_product; EXTENSIONAL; IN_ELIM_THM]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
    RING_OF_INTEGERS] THEN
  USE_THEN "a" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "t" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `(a:(A->bool)->B->bool) p`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_SMT_TAC[NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE; FINITE_ADELE_GALOIS_COMPONENT;
    ADIC_COMPLETION_FIELD_HOM_GALOIS;
    RING_UNIT_IN_CARRIER]);;

let IDELE_BASECHANGE_FIXED = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ ring_unit (adele_ring l) y /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> adele_transport (l,l) f y = y)
        ==> ?x. ring_unit (adele_ring k) x /\ adele_transport (k,l) h x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `z:(B->complex)->complex`;
    `w:finite_adele_b`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; adele_transport; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:finite_adele_b`]
    FINITE_IDELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:finite_adele` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_inv (infinite_adele_ring l) (z:(B->complex)->complex)`]
    INFINITE_ADELE_BASECHANGE_FIXED) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
  ASM_SMT_TAC[ring_unit; INFINITE_ADELE_BASECHANGE; ring_monomorphism; RING_MUL;
    RING_1; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL; RING_MUL_RINV;
      RING_HOMOMORPHISM_INV; RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
      GALOIS_GROUP_RING_HOMOMORPHISM]);;

let PRINCIPAL_IDELES_BASECHANGE = prove
 (`!k l (h:A->B) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ z IN ring_carrier(adele_ring k) /\
        adele_transport (k,l) h z IN principal_ideles l
        ==> z IN principal_ideles k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono")
    (CONJUNCTS_THEN2 (LABEL_TAC "map") (LABEL_TAC "fix"))) THEN
  MP_TAC(SPEC_ALL ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "aut" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(c:B) IN fixed_field l (group_carrier(galois_group(k,l) (h:A->B)))`
  MP_TAC THENL
   [REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN
   ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
     ring_monomorphism; RING_MONOMORPHISM_ADELE_MAP; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[FIXED_FIELD_GALOIS_GROUP; IN_IMAGE; ring_monomorphism;
    RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_ADELE_MAP; NUMBER_FIELD_IMP_FIELD;
      FIELD_UNIT;
    RING_HOMOMORPHISM_0]);;

let PRINCIPAL_IDELES_BASECHANGE_EQ = prove
 (`!k l (h:A->B) b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ b IN ring_carrier(adele_ring k)
        ==> (adele_transport (k,l) h b IN principal_ideles l <=>
             b IN principal_ideles k)`,
  ASM_SMT_TAC[PRINCIPAL_IDELES_BASECHANGE; principal_ideles; IN_IMAGE;
    ADELE_BASECHANGE; RING_UNIT_IN_CARRIER; RING_UNIT_HOMOMORPHIC_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm as the Galois norm. The local norm is the product of the  *)
(* conjugates under the decomposition group, and the norm of the G-module of *)
(* ideles is the base change of the idelic norm (IDELE_GALOIS_NORM).         *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_NORM_PRODUCT = prove
 (`!k l (h:A->B) p P u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        u IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers l) P))
        ==> ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (group_carrier(decomposition_group(k,l) h P))
             (\f. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f P P u) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h p P
             (algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) u)`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[NUMBER_FIELD_COMPLETION_GALOIS; ALGEBRA_TRACE_NORM_GALOIS;
    GROUP_ISOMORPHISM; RING_PRODUCT_IMAGE; RING_PRODUCT_EQ; o_THM]);;

let FINITE_IDELE_GALOIS_NORM_COMPONENT = prove
 (`!k l (h:A->B) w Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        w IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
        prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (group_carrier(galois_group(k,l) h))
             (\f. finite_adele_transport
                   (ring_of_integers l,ring_of_integers l) f w Q) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q} Q
             (finite_idelic_norm (k,l) h w
               {a | a IN ring_carrier(ring_of_integers k) /\ h a IN Q})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (h:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
        (ASSUME `ring_monomorphism
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
            (h:A->B) p Q)`))) o rand o snd) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (ISPECL [`fraction_ring(adic_completion_ring
              (ring_of_integers (l:B ring)) (Q:B->bool))`;
             `\f:B->B. {b | b IN ring_carrier(ring_of_integers l) /\ f b IN Q}`]
      RING_PRODUCT_IMAGE_GEN) o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!x P. x IN ring_carrier(finite_adele_ring(ring_of_integers l)) /\
          prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
        ==> (x:finite_adele_b) P IN
            ring_carrier(fraction_ring(adic_completion_ring
                           (ring_of_integers l) P))`
  (LABEL_TAC "wc") THENL
   [ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f. {b | b IN ring_carrier(ring_of_integers l) /\ f b IN Q})
          (group_carrier(galois_group(k,l) (h:A->B))) =
    {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      EXPAND_TAC "p" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
        RING_HOMOMORPHISM_RING_OF_INTEGERS; IN_GALOIS_GROUP; RING_OF_INTEGERS_SUBSET];
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                     `P:B->bool`; `Q:B->bool`]
        NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `P:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(galois_group(k,l) (h:A->B)) /\
         {b | b IN ring_carrier(ring_of_integers l) /\ x b IN Q} = P} =
    IMAGE (\d. (f0:B->B) o d) (group_carrier(decomposition_group(k,l) h P))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; DECOMPOSITION_GROUP] THEN
    X_GEN_TAC `f:B->B` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `inverse(f0:B->B) o (f:B->B)` THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE; FUN_EQ_THM; o_THM;
        IMAGE_o] THEN
      UNDISCH_TAC `IMAGE (f0:B->B) P = Q` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF; IMAGE_ID];
      DISCH_THEN(X_CHOOSE_THEN `d:B->B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `(f0:B->B) o (d:B->
                         B)`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; IMAGE_o]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:B->B`; `e:B->B`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[o_THM];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(decomposition_group(k,l) (h:A->B) P)
        ==> d IN group_carrier(galois_group(k,l) h) /\ IMAGE d P = P /\
            ring_isomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) P),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) d P P)`
  (LABEL_TAC "dp") THENL
   [ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; ADIC_COMPLETION_FIELD_ISOMORPHISM;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers l) P),
      fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
       (f0:B->B) P Q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ADIC_COMPLETION_FIELD_ISOMORPHISM; DEDEKIND_RING_OF_INTEGERS;
     RING_OF_INTEGERS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (fraction_ring(adic_completion_ring (ring_of_integers l) Q))
     (group_carrier(decomposition_group(k,l) (h:A->B) P))
     (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
       (f0:B->B) P Q o
      (\d. adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
            d P P ((w:finite_adele_b) P)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    X_GEN_TAC `d:B->B` THEN DISCH_TAC THEN
    USE_THEN "dp" (MP_TAC o SPEC `d:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(f0:B->B) o (d:B->B)`;
                   `w:finite_adele_b`;
                   `P:B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; IMAGE_o; ADIC_COMPLETION_FIELD_HOM_COMPOSE;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
      (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
        (ASSUME `ring_isomorphism
          (fraction_ring(adic_completion_ring (ring_of_integers l) P),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
            (f0:B->B) P Q)`))) o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
      ASM_REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[NUMBER_FIELD_COMPLETION_NORM_PRODUCT; ADIC_COMPLETION_FIELD_HOM_GALOIS;
    ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let INFINITE_IDELE_GALOIS_NORM_COMPONENT = prove
 (`!k l (h:A->B) z g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ g IN complex_embeddings l
        ==> cproduct (group_carrier(galois_group(k,l) h))
             (\f. infinite_adele_transport (l,l) f z g) =
            infinite_adele_transport (k,l) h
             (infinite_idelic_norm (k,l) h z) g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[infinite_adele_transport; infinite_idelic_norm;
                  RESTRICTION; COMPLEX_EMBEDDINGS_COMPOSE] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`]
    GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING] THEN
    UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism_extensions; RESTRICTION] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(SYM(MATCH_MP (SET_RULE
      `(!x. x IN s ==> (f:A->B) x IN t) /\
       (!y. y IN t ==> ?x. x IN s /\ f x = y) ==> IMAGE f s = t`)
      (CONJUNCT2(REWRITE_RULE[BIJ; SURJ] th)))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT1(REWRITE_RULE[BIJ; INJ] th)))) THEN
  ASM_SMT_TAC[CPRODUCT_IMAGE; CPRODUCT_EQ; o_THM]);;

let IDELE_GALOIS_NORM = prove
 (`!k l (h:A->B) y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ ring_unit (adele_ring l) y
        ==> group_module_norm (galois_group(k,l) h)
             (unit_group(adele_ring l),
              \n x. group_zpow (unit_group(adele_ring l)) x n)
             (adele_transport (l,l)) y =
            adele_transport (k,l) h (idelic_norm (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "aut" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
                             (adele_transport (l,l) f)`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_norm] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) UNIT_GROUP_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [adele_transport] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> adele_transport (l,l) f y IN ring_carrier(adele_ring l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`\g:B->B. adele_transport (l:B ring,l) g (y:adele_b)`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ISPECL [`infinite_adele_ring(l:B ring)`;
                `finite_adele_ring(ring_of_integers(l:B ring))`] th))) THEN
    REWRITE_TAC[GSYM adele_ring] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC])
   [RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND] THEN
  REWRITE_TAC[idelic_norm; o_DEF; adele_transport] THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring l) (FST (y:adele_b)) /\
                ring_unit (finite_adele_ring(ring_of_integers l)) (SND y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:B->complex` THEN
    ASM_CASES_TAC `(g:B->complex) IN complex_embeddings l` THENL
     [SUBGOAL_THEN
       `ring_homomorphism(infinite_adele_ring l,complex_ring)
                         (\z:(B->complex)->complex. z g)`
      ASSUME_TAC THENL
       [REWRITE_TAC[infinite_adele_ring] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
          RING_HOMOMORPHISM_PRODUCT_PROJECTION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\f:B->B. infinite_adele_transport (l:B ring,l) f
                                (FST (y:adele_b))`;
                     `group_carrier(galois_group(k,l) (h:A->B))`]
       (MATCH_MP RING_HOMOMORPHISM_PRODUCT
         (ASSUME `ring_homomorphism(infinite_adele_ring l,complex_ring)
                    (\z:(B->complex)->complex. z g)`))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `infinite_adele_ring(l:B ring)` THEN
        ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
          GALOIS_GROUP_RING_HOMOMORPHISM];
        REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[COMPLEX_RING_PRODUCT; INFINITE_IDELE_GALOIS_NORM_COMPONENT];
      MP_TAC(ISPECL [`infinite_adele_ring(l:B ring)`;
                     `group_carrier(galois_group(k,l) (h:A->B))`;
                     `\f:B->B. infinite_adele_transport (l:B ring,l) f
                                (FST (y:adele_b))`] RING_PRODUCT) THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                  EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->complex` o CONJUNCT1 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[infinite_adele_transport; RESTRICTION]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l:B})`
  THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (finite_adele_ring(ring_of_integers l),
        fraction_ring(adic_completion_ring (ring_of_integers l) Q))
       (\x:finite_adele_b. x Q)` ASSUME_TAC THENL
     [REWRITE_TAC[finite_adele_ring] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION; RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\f:B->B. finite_adele_transport
                              (ring_of_integers l,ring_of_integers (l:B ring)) f
                              (SND (y:adele_b))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ASSUME `ring_homomorphism
                 (finite_adele_ring(ring_of_integers l),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (\x:finite_adele_b. x Q)`)))
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `finite_adele_ring(ring_of_integers(l:B ring))` THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
        DEDEKIND_RING_OF_INTEGERS; ring_automorphism;
        GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FINITE_IDELE_GALOIS_NORM_COMPONENT; RING_UNIT_IN_CARRIER] THEN
    REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`finite_adele_ring(ring_of_integers(l:B ring))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`;
                   `\f:B->B. finite_adele_transport
                              (ring_of_integers l,ring_of_integers (l:B ring)) f
                              (SND (y:adele_b))`] RING_PRODUCT) THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Invariant idele classes. For a cyclic Galois group, by Hilbert 90 the     *)
(* invariant idele classes are the classes of the base changes of the ideles *)
(* of k (IDELE_CLASS_INVARIANTS).                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_INVARIANT = prove
 (`!k l (h:A->B) s x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        x IN group_carrier(unit_group(adele_ring l)) /\
        group_div (unit_group(adele_ring l)) (adele_transport (l,l) s x) x IN
        principal_ideles l
        ==> ?a. a IN group_carrier(unit_group(adele_ring k)) /\
                group_div (unit_group(adele_ring l)) x
                          (adele_transport (k,l) h a) IN
                principal_ideles l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; group_div; principal_ideles;
    IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 (LABEL_TAC "c")
    ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act") (LABEL_TAC "aut")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(adele_ring l,adele_ring l)
                             (adele_transport (l,l) f)`
  (LABEL_TAC "hom") THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (l,l) s x =
    ring_mul (adele_ring l) (adele_map l c)
     (x:adele_b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER; RING_MUL_ASSOC;
     RING_INV; RING_MUL_LINV; RING_MUL_RID];
    REMOVE_THEN "c" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_unit (adele_ring l) (adele_transport (l,l) f (x:adele_b))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product l (group_carrier(galois_group(k,l) (h:A->B)))
     (\f. f (c:B)) = ring_1 l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[RING_PRODUCT; RING_1] THEN
    MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`\f:B->B. f (c:B)`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
     (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
         (ASSUME `ring_monomorphism(l,adele_ring l) (adele_map(l:B ring))`))))
    THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; GALOIS_GROUP_RING_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l) f (adele_map l (c:B)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_RCANCEL THEN EXISTS_TAC `adele_ring(l:B ring)` THEN
    EXISTS_TAC
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l) f (x:adele_b))` THEN
    REWRITE_TAC[RING_PRODUCT; RING_1] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IMP_REGULAR; RING_UNIT_PRODUCT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_PRODUCT] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (adele_ring l) (group_carrier(galois_group(k,l) (h:A->B)))
       (\f. adele_transport (l,l)
             (group_mul (galois_group(k,l) h) f s) (x:adele_b))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RING_PRODUCT_GROUP_TRANSLATION]] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ; group_action; RING_UNIT_IN_CARRIER;
      RING_HOMOMORPHISM_MUL; RING_UNIT_ADELE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->B`; `c:B`]
    HILBERT_90_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit l (b:B) /\ ring_unit l ((s:B->B) b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_UNIT_HOMOMORPHIC_IMAGE; NUMBER_FIELD_IMP_FIELD;
      GALOIS_GROUP_RING_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (ring_mul (adele_ring l) (x:adele_b) (adele_map l
           (b:B)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (l,l) s (ring_mul (adele_ring l) (x:adele_b) (adele_map l
           (b:B))) = ring_mul (adele_ring l) x (adele_map l b)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o C MATCH_MP (ASSUME
     `(s:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(MP_TAC o SPECL [`(x:adele_b)`; `adele_map l (b:B)`]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "aut" (MP_TAC o CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME
     `(s:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    DISCH_THEN(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring l) (adele_map l (ring_inv l ((s:B->B) b)))
               (adele_map l (s b)) = ring_1 (adele_ring l)`
    MP_TAC THENL
     [ASM_SMT_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_HOMOMORPHISM_1;
       RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c x:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r /\ x IN ring_carrier r
                    ==> ring_mul r b c = ring_1 r
                        ==> ring_mul r (ring_mul r (ring_mul r a b) x) c =
                            ring_mul r x a`) THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> adele_transport (l,l) f
             (ring_mul (adele_ring l) (x:adele_b) (adele_map l (b:B))) =
            ring_mul (adele_ring l) x (adele_map l b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(k,l) (h:A->B)`;
      `group_stabilizer (galois_group(k,l) (h:A->B)) (adele_transport (l,l))
        (ring_mul (adele_ring l) (x:adele_b) (adele_map l (b:B)))`;
      `{s:B->B}`] SUBGROUP_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[SING_SUBSET; group_stabilizer; IN_ELIM_THM];
        ASM_SMT_TAC[SUBGROUP_OF_GROUP_STABILIZER; RING_UNIT_IN_CARRIER]];
      ASM_SIMP_TAC[SUBSET; group_stabilizer; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_mul (adele_ring l) (x:adele_b) (adele_map l (b:B))`]
    IDELE_BASECHANGE_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:adele` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:adele` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_inv l (b:B)` THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
  MP_TAC(ISPECL [`l:B ring`; `adele_ring(l:B ring)`; `adele_map(l:B ring)`]
    RING_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP] THEN
  MATCH_MP_TAC(RING_RULE
   `!r x y u:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                u IN ring_carrier r /\ ring_mul r x y = ring_1 r
                ==> ring_mul r x (ring_mul r y u) = u`) THEN
  ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_UNIT_ADELE_MAP]);;

let IDELE_CLASS_INVARIANTS = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> group_invariants (galois_group(k,l) h)
             (quotient_module
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l))
             (group_module_quotient_action
               (unit_group(adele_ring l),
                \n x. group_zpow (unit_group(adele_ring l)) x n)
               (principal_ideles l) (adele_transport (l,l))) =
            IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
                   adele_transport (k,l) h)
                  (group_carrier(unit_group(adele_ring k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  MP_TAC(SPEC_ALL ADELE_BASECHANGE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(unit_group(adele_ring k))
        ==> adele_transport (k,l) (h:A->B) a IN
            group_carrier(unit_group(adele_ring l))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_invariants; quotient_module; QUOTIENT_GROUP;
    ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; o_THM] THEN
  X_GEN_TAC `c:adele_b->bool` THEN EQ_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_QUOTIENT_ACTION; FST; GROUP_MODULE_ACTION; RIGHT_COSET_EQ;
     IDELE_CLASS_INVARIANT; GROUP_MODULE_IDELES];
    DISCH_THEN(X_CHOOSE_THEN `a:adele` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `adele_transport (k,l) (h:A->B) a` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`integer_ring`; `galois_group(k,l) (h:A->B)`;
        `(unit_group(adele_ring l),
          \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
        `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`;
        `f:B->B`; `adele_transport (k,l) (h:A->B) a`]
       GROUP_MODULE_QUOTIENT_ACTION) THEN
      ASM_SIMP_TAC[GROUP_MODULE_IDELES] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(a:adele) IN group_carrier(unit_group(adele_ring k))` THEN
      SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate group H^0_T(G, C_l). The norm classes of C_l are the classes of  *)
(* the base changes of the idelic norms, and H^0_T(G, C_l) is isomorphic to  *)
(* I_k/k^x N(I_l) (IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT).             *)
(* ------------------------------------------------------------------------- *)

let IDELE_CLASS_NORMS = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> group_image
             (FST(quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l)),
              FST(quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l)))
             (group_module_norm (galois_group(k,l) h)
               (quotient_module
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l))
               (group_module_quotient_action
                 (unit_group(adele_ring l),
                  \n x. group_zpow (unit_group(adele_ring l)) x n)
                 (principal_ideles l) (adele_transport (l,l)))) =
            IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
                   adele_transport (k,l) h o idelic_norm (k,l) h)
                  (group_carrier(unit_group(adele_ring l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `adele_transport (l:B ring,l)`; `principal_ideles (l:B ring)`]
   GROUP_MODULE_QUOTIENT_MODULE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_IDELES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
    (CONJUNCTS_THEN2 (LABEL_TAC "rc") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k,l) (h:A->B)`;
    `(unit_group(adele_ring l),
      \n x. group_zpow (unit_group(adele_ring (l:B ring))) x n)`;
    `(quotient_module
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l))`;
    `adele_transport (l:B ring,l)`;
    `(group_module_quotient_action
       (unit_group(adele_ring (l:B ring)),
        \n x. group_zpow (unit_group(adele_ring l)) x n)
       (principal_ideles l) (adele_transport (l,l)))`;
    `right_coset (unit_group(adele_ring (l:B ring))) (principal_ideles l)`]
   GROUP_MODULE_HOMOMORPHISM_NORM) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GROUP_MODULE_IDELES] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  REWRITE_TAC[group_image] THEN USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `d:adele_b->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:adele_b->bool` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `y:adele_b` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `y:adele_b` THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC IDELE_GALOIS_NORM THEN
    UNDISCH_TAC `(y:adele_b) IN group_carrier(unit_group(adele_ring l))` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `y:adele_b` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (y:adele_b)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC IDELE_GALOIS_NORM THEN
      UNDISCH_TAC `(y:adele_b) IN group_carrier(unit_group(adele_ring l))` THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      EXISTS_TAC `y:adele_b` THEN ASM_SIMP_TAC[]]]);;

let IDELE_CLASS_NORM_KERNEL = prove
 (`!k l (h:A->B) a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        a IN group_carrier(unit_group(adele_ring k))
        ==> (right_coset (unit_group(adele_ring l)) (principal_ideles l)
              (adele_transport (k,l) h a) IN
             IMAGE (right_coset (unit_group(adele_ring l))
               (principal_ideles l) o
                    adele_transport (k,l) h o idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))) <=>
             a IN group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "map") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                       (adele_transport (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a. a IN group_carrier(unit_group(adele_ring k))
         ==> adele_transport (k,l) (h:A->B) a IN
             group_carrier(unit_group(adele_ring l))) /\
    (!y. y IN group_carrier(unit_group(adele_ring l))
         ==> idelic_norm (k,l) (h:A->B) y IN
             group_carrier(unit_group(adele_ring k)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE])
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(k:A ring)`)) THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(unit_group(adele_ring k))
        ==> (adele_transport (k,l) (h:A->B) b IN principal_ideles l <=>
             b IN principal_ideles k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
   ASM_SMT_TAC[PRINCIPAL_IDELES_BASECHANGE_EQ; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; o_THM; IN_GROUP_SETMUL] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:adele_b` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (adele_transport (k,l) (h:A->B) a) =
      right_coset (unit_group(adele_ring l)) (principal_ideles l)
       (adele_transport (k,l) h (idelic_norm (k,l) h y))` THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; GROUP_DIV; group_div; GROUP_MUL_ASSOC;
      GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID];
    DISCH_THEN(X_CHOOSE_THEN `p:adele` (X_CHOOSE_THEN `n:adele`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `y:adele_b` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
    EXISTS_TAC `y:adele_b`
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:adele) IN group_carrier(unit_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `idelic_norm (k,l) (h:A->B) (y:adele_b) IN
      group_carrier(unit_group(adele_ring k)) /\
      group_mul (unit_group(adele_ring k)) (p:adele)
       (idelic_norm (k,l) h y) IN group_carrier(unit_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; group_div;
      GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID]]);;

let IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT = prove
 (`!k l (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))
            isomorphic_group
            FST(group_tate_cohomology_0 (galois_group(k,l) h)
                 (quotient_module
                   (unit_group(adele_ring l),
                    \n x. group_zpow (unit_group(adele_ring l)) x n)
                   (principal_ideles l))
                 (group_module_quotient_action
                   (unit_group(adele_ring l),
                    \n x. group_zpow (unit_group(adele_ring l)) x n)
                   (principal_ideles l) (adele_transport (l,l))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_INVARIANTS) THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_NORMS) THEN
  ASM_REWRITE_TAC[group_tate_cohomology_0; module_on; quotient_module] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASSUME_TAC(MATCH_MP PRINCIPAL_IDELES_SUBGROUP
   (ASSUME `number_field(l:B ring)`)) THEN
  SUBGOAL_THEN
   `(principal_ideles l) normal_subgroup_of unit_group(adele_ring(l:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(adele_ring k),unit_group(adele_ring l))
                       (adele_transport (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `C = quotient_group (unit_group(adele_ring l)) (principal_ideles(l:B ring))`
  THEN
  SUBGOAL_THEN `(IMAGE (right_coset (unit_group(adele_ring l))
    (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))) subgroup_of C
                /\ (IMAGE
                (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) subgroup_of C`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_image; SUBGROUP_GROUP_IMAGE; GROUP_HOMOMORPHISM_COMPOSE;
      GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (right_coset (unit_group(adele_ring l))
    (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) SUBSET
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k))))` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:adele_b` THEN
    DISCH_TAC THEN EXISTS_TAC `idelic_norm (k,l) (h:A->B) y` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ASSUME `group_homomorphism (unit_group(adele_ring l),unit_group(adele_ring
      k)) (idelic_norm (k,l) (h:A->B))`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(subgroup_generated C
    (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_QUOTIENT_GROUP;
     ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`;
    `quotient_group (subgroup_generated C
      (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l))))`;
    `right_coset (subgroup_generated C
      (IMAGE (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
               adele_transport (k,l) (h:A->B))
              (group_carrier(unit_group(adele_ring k)))))
                (IMAGE (right_coset (unit_group(adele_ring l))
                (principal_ideles l) o
               adele_transport (k,l) (h:A->B) o idelic_norm (k,l) h)
              (group_carrier(unit_group(adele_ring l)))) o
     (right_coset (unit_group(adele_ring l)) (principal_ideles l) o
      adele_transport (k,l) (h:A->B))`] FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
     SUBSET_REFL; ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_OF_SUBGROUP_GENERATED;
     GROUP_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!a b c d. a = b /\ c = d
              ==> quotient_group (G:Z group) a isomorphic_group (c:W group)
                  ==> quotient_group G b isomorphic_group d`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `a:adele` THEN
    ASM_CASES_TAC `(a:adele) IN group_carrier(unit_group(adele_ring k))` THENL
     [ASM_SMT_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP;
        CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_IMAGE;
        o_THM; IDELE_CLASS_NORM_KERNEL; ABELIAN_GROUP_NORMAL_SUBGROUP;
          SUBGROUP_OF_SUBGROUP_GENERATED];
      ASM_SMT_TAC[IN_GROUP_SETMUL; GROUP_MUL; SUBGROUP_OF_IMP_SUBSET;
        PRINCIPAL_IDELES_SUBGROUP; group_homomorphism]];
    REWRITE_TAC[group_image] THEN
    MATCH_MP_TAC(MESON[SUBGROUP_GENERATED_GROUP_CARRIER]
     `s = group_carrier G ==> subgroup_generated (G:Z group) s = G`) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SIMPLE_IMAGE;
      IMAGE_o; ETA_AX; ABELIAN_GROUP_NORMAL_SUBGROUP;
        SUBGROUP_OF_SUBGROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The first inequality. For l/k cyclic the norm index [I_k : k^x N(I_l)] is *)
(* finite and divisible by [l:k] (NUMBER_FIELD_FIRST_INEQUALITY).            *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FIRST_INEQUALITY = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
        ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
            extension_degree(k,l) h divides
            CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_TATE_COHOMOLOGY_0_NORM_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  MATCH_MP_TAC(MESON[CARD_EQ_CARD; NUMBER_RULE
    `!a b x:num. b = a * x ==> a divides b`]
   `!s:Z->bool t:W->bool n m.
        (FINITE s <=> FINITE t) /\ FINITE t /\ CARD t = n * m
        ==> s =_c t ==> FINITE s /\ n divides CARD s`) THEN
  ASM_SIMP_TAC[IDELE_CLASS_GROUP_TATE_COHOMOLOGY] THEN MESON_TAC[]);;
