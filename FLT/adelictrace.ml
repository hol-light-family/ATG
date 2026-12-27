(* ========================================================================= *)
(* The adelic trace. For number fields k and l and a ring homomorphism h : k *)
(* -> l, adelic_trace (k,l) h maps the adeles of l to those of k: at an      *)
(* infinite place g of k it sums the coordinates at the complex embeddings   *)
(* of l extending g along h, and at a nonzero prime p of k it sums the local *)
(* traces K_P -> K_p (via adic_completion_field_hom) over the primes P of l  *)
(* above p. It mirrors idelic_norm of FLT/adele_basechange.ml, with sums     *)
(* and traces in place of products and norms. It is additive                 *)
(* (ADELIC_TRACE_ADD), takes the principal adele of x in l to that of its    *)
(* field trace (ADELIC_TRACE_PRINCIPAL) and is continuous                    *)
(* (ADELIC_TRACE_CONTINUOUS, from the continuity of the local trace,         *)
(* CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE). It feeds the standard      *)
(* additive character of FLT/adelicfourier.ml.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 14 theorems of this file are kept.  *)

needs "FLT/adele_basechange.ml";;
needs "FLT/adele_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The adelic trace.                                                         *)
(* ------------------------------------------------------------------------- *)

let adelic_trace = new_definition
 `adelic_trace (k:A ring,l:B ring) (h:A->B)
     ((z:(B->complex)->complex),
      (a:finite_adele_b)) =
    RESTRICTION (complex_embeddings k)
     (\g. vsum (ring_homomorphism_extensions (k,l,complex_ring) (h,g)) z),
    RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0(ring_of_integers k)})}
     (\p. ring_sum (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
           (\P. algebra_trace
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P)
                 (a P)))`;;


(* ------------------------------------------------------------------------- *)
(* Additivity and principal adeles. The extensions to l of a complex         *)
(* embedding of k are finitely many complex embeddings of l                  *)
(* (COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE, FLT/adele_basechange.ml).   *)
(* ------------------------------------------------------------------------- *)

let ADELIC_TRACE_ADD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier(adele_ring l) /\ y IN ring_carrier(adele_ring l)
        ==> adelic_trace (k,l) h (ring_add (adele_ring l) x y) =
            ring_add (adele_ring k) (adelic_trace (k,l) h x)
                                    (adelic_trace (k,l) h y)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`z1:(B->complex)->complex`; `a1:finite_adele_b`;
    `z2:(B->complex)->complex`; `a2:finite_adele_b`] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; adelic_trace; PAIR_EQ;
    INFINITE_ADELE_RING; FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
    EXTENSIONAL] THEN
  STRIP_TAC THEN CONJ_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[RESTRICTION] THENL
   [ASM_SMT_TAC[COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE; VSUM_ADD; VSUM_EQ;
     RESTRICTION];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "above")) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_OF_INTEGERS;
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION; ring_monomorphism;
      ALGEBRA_TRACE_ADD]]);;

let ADELIC_TRACE_PRINCIPAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier l
        ==> adelic_trace (k,l) h (adele_map l x) =
            adele_map k (algebra_trace (k,l) h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_trace; adele_map; PAIR_EQ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_adele_map; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))
           (\s:B->complex. s x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[ring_homomorphism_extensions;
        IN_ELIM_THM; RESTRICTION; complex_embeddings];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `g:A->complex`; `k:A ring`; `l:B ring`;
                   `complex_ring`; `x:B`]
      ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
        NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[SEPARABLE_EXTENSION_CHAR0; FINITE_IMP_ALGEBRAIC_EXTENSION;
         number_field; NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
        UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_SMT_TAC[COMPLEX_RING_SUM; COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) p /\
      ~(p = {ring_0(ring_of_integers (k:A ring))})` THENL
     [ASM_SMT_TAC[NUMBER_FIELD_TRACE_NORM_COMPLETIONS; RING_OF_INTEGERS;
       RESTRICTION];
      ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]]]);;

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE_LEMMA_TRACEG = prove
 (`!k l (h:A->B) n g tk tl.
        topological_ring k tk /\ topological_ring l tl /\
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n g /\
        (!i. continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i))
        ==> continuous_map (tl,tk) (algebra_trace (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. ring_sum k {i | i < n}
         (\i. basis_coordinates (k,l) (h:A->B) n g
               (ring_mul l x (g i)) i)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; FREE_BASIS_PROJECTIVE;
      topological_ring];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. basis_coordinates (k,l) (h:A->B) n g (ring_mul l x (g i)) i) =
    (\x. basis_coordinates (k,l) h n g x i) o (\x. ring_mul l x (g i))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `tl:B topology` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; FREE_BASIS_IN_CARRIER;
    topological_ring]);;

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE_LEMMA_COORD = prove
 (`!r s (g:A->B) Q P n b i.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        free_basis (adic_completion_ring r P,adic_completion_ring s Q)
                   (adic_completion_ring_hom s Q g) n b /\
        free_basis (fraction_ring(adic_completion_ring r P),
                    fraction_ring(adic_completion_ring s Q))
                   (adic_completion_field_hom (r,s) g P Q) n
                   (ring_fractionate (adic_completion_ring s Q)
                     {a | ring_regular (adic_completion_ring s Q) a} o b)
        ==> continuous_map (adic_completion_field_topology s Q,
                            adic_completion_field_topology r P)
             (\x. basis_coordinates
                   (fraction_ring(adic_completion_ring r P),
                    fraction_ring(adic_completion_ring s Q))
                   (adic_completion_field_hom (r,s) g P Q) n
                   (ring_fractionate (adic_completion_ring s Q)
                     {a | ring_regular (adic_completion_ring s Q) a} o b)
                   x i)`,
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM_LEMMA_COORD);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the local trace and of the adelic trace.                    *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> continuous_map (adic_completion_field_topology s Q,
                            adic_completion_field_topology r P)
             (algebra_trace (fraction_ring(adic_completion_ring r P),
                            fraction_ring(adic_completion_ring s Q))
                           (adic_completion_field_hom (r,s) g P Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE_LEMMA_TRACEG THEN
  MAP_EVERY EXISTS_TAC
   [`ramification_index (r:A ring,s:B ring) g Q * residue_degree (r,s) g Q`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a} o
     (b:num->num->B->bool)`] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
    ASM_SMT_TAC[adic_completion_field_hom; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE_LEMMA_COORD]]);;

let ADELIC_TRACE_CONTINUOUS_LEMMA_DATA = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> dedekind_domain(ring_of_integers k) /\
            dedekind_domain(ring_of_integers l) /\
            ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
            ~(P = {ring_0(ring_of_integers l)}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
            ~(residue_degree (ring_of_integers k,ring_of_integers l) h P =
              0)`,
  ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_DATA; RING_OF_INTEGERS]);;

let ADELIC_TRACE_CONTINUOUS_LEMMA_TINT = prove
 (`!k:A ring l:B ring h p P y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        y IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) P) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers l) P))
        ==> algebra_trace
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) y IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) p)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) p) a})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`;
                 `x:num->B->bool`]
    DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
  ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER;
    ADELIC_TRACE_CONTINUOUS_LEMMA_DATA]);;

let ADELIC_TRACE_CONTINUOUS_LEMMA_INF = prove
 (`!k:A ring l:B ring h.
        number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (infinite_adele_topology l,
                            infinite_adele_topology k)
             (\z:(B->complex)->complex.
                RESTRICTION (complex_embeddings k)
                 (\g:A->complex. vsum (ring_homomorphism_extensions
                                        (k,l,complex_ring) ((h:A->B),g)) z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `g:A->complex` (SPEC_ALL
    COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring l)
        ==> RESTRICTION (complex_embeddings k)
             (\g:A->complex. vsum (ring_homomorphism_extensions
                                    (k,l,complex_ring) ((h:A->B),g)) z) IN
            ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION;
      COMPLEX_EMBEDDINGS_CNJ; COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ;
      VSUM_IMAGE; COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_VSUM; VSUM_EQ; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[infinite_adele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(CONV_RULE (ONCE_DEPTH_CONV ETA_CONV) (BETA_RULE (ISPECL
     [`complex_ring`; `euclidean:complex topology`;
      `product_topology (complex_embeddings l)
                        (\g:B->complex. euclidean:complex topology)`;
      `\i:B->complex z:(B->complex)->complex. z i`;
      `ring_homomorphism_extensions (k,l,complex_ring)
                                    ((h:A->B),(g:A->complex))`]
     CONTINUOUS_MAP_RING_SUM))) THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; TOPOLOGICAL_RING_COMPLEX_RING] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER]]);;

let ADELIC_TRACE_CONTINUOUS_LEMMA_FIN = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (finite_adele_topology (ring_of_integers l),
                            finite_adele_topology (ring_of_integers k))
             (\a:finite_adele_b.
               RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                                ~(p = {ring_0(ring_of_integers k)})}
                (\p. ring_sum
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                      {P | prime_ideal (ring_of_integers l) P /\
                           IMAGE (h:A->B) p SUBSET P}
                      (\P. algebra_trace
                            (fraction_ring(adic_completion_ring
                                            (ring_of_integers k) p),
                             fraction_ring(adic_completion_ring
                                            (ring_of_integers l) P))
                            (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers l) h p P)
                            (a P))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring)) /\
                dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_FIBRED THEN
  EXISTS_TAC
   `\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_CONTRACTION];
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_CONTRACTION];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
    EXISTS_TAC
     `adic_completion_field_topology (ring_of_integers l) (P:B->bool)` THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION;
      ADIC_COMPLETION_FIELD_TOPOLOGY;
      CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_TRACE;
        ADELIC_TRACE_CONTINUOUS_LEMMA_DATA];
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    MAP_EVERY X_GEN_TAC [`x:finite_adele_b`; `p:A->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_SMT_TAC[RESTRICTION; IN_SUBRING_SUM;
      SUBRING_ADIC_COMPLETION_INTEGERS; ADELIC_TRACE_CONTINUOUS_LEMMA_TINT]]);;

let ADELIC_TRACE_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> continuous_map (adele_topology l,adele_topology k)
                           (adelic_trace (k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_topology] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  ASM_SIMP_TAC[LAMBDA_PAIR_THM; adelic_trace; CONTINUOUS_MAP_PROD;
    ADELIC_TRACE_CONTINUOUS_LEMMA_INF; ADELIC_TRACE_CONTINUOUS_LEMMA_FIN]);;
