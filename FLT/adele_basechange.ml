(* ========================================================================= *)
(* Adeles under base change. Let h : k -> l be a homomorphism of number      *)
(* fields and p a nonzero prime of the ring of integers O_k. The completion  *)
(* fibre of l over p is the product of the completed fields L_P over the     *)
(* primes P of O_l above p (completion_fibre).                               *)
(* It is a K_p-algebra through the completions K_p -> L_P of h               *)
(* (adic_completion_field_hom, completion_fibre_hom), and l embeds           *)
(* diagonally in it (completion_fibre_map). Its dimension over K_p is [l:k]  *)
(* (EXTENSION_DEGREE_COMPLETION_FIBRE, from the local degrees), and every    *)
(* k-basis of l is a K_p-basis of it (FREE_BASIS_COMPLETION_FIBRE), the form *)
(* taken here of K_p (x)_k l = prod_{P|p} L_P. Consequently the trace and    *)
(* norm of l over k are, at p, the sum and product of the local traces and   *)
(* norms (NUMBER_FIELD_TRACE_NORM_COMPLETIONS). At each prime of l the norm  *)
(* scales valuations by the residue degree: v_p(N y) = f v_P(y) for y in L_P *)
(* (NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION). Section 5 defines the      *)
(* idelic norm componentwise (idelic_norm), a homomorphism of idele groups   *)
(* (GROUP_HOMOMORPHISM_IDELIC_NORM).                                         *)
(* Section 6 shows that an idele that is a local norm at every place, with   *)
(* the usual sign condition at the real places, is an idelic norm            *)
(* (IDELIC_NORM_LOCAL_NORMS).                                                *)
(*                                                                           *)
(* Section 1 has general tools: subtraction in product rings and continuity  *)
(* of finite sums in a topological ring (free bases, trace and norm of       *)
(* finite product rings are in section 1 of FLT/adele_ring.ml). Section 2    *)
(* treats the completions of an extension: the map K_p -> L_P is continuous, *)
(* and for number fields it is compatible with the embeddings of k and l; a  *)
(* Dedekind domain is dense in the product of finitely many of its completed *)
(* rings of integers. Section 3 is the completion fibre; spanning is proved  *)
(* by compactness, without the trace form. Section 4 has norms and           *)
(* valuations in the completions of an extension of Dedekind domains. The    *)
(* completed extension has ramification index e and is free of rank e f;     *)
(* with v_Q(H a) = e v_P(a) this gives the norm formula. Section 5 is the    *)
(* idelic norm, and section 6 its image on ideles that are local norms.      *)
(*                                                                           *)
(* The file loads FLT/ideles.ml first, before the libraries that end in      *)
(* prioritize_num(), so that its Multivariate files load under real          *)
(* priority, and FLT/idele_content.ml (the divisors of ideles) last.         *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 67 theorems of this file are kept.  *)

needs "FLT/ideles.ml";;
needs "ANT/relative_split.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/localfield_ext.ml";;
needs "FLT/localfield_absgal.ml";;
needs "FLT/idele_content.ml";;

(* ------------------------------------------------------------------------- *)
(* Tools. Distinct homomorphisms from a group into the units of an integral  *)
(* domain are linearly independent over it                                   *)
(* (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT, and                               *)
(* GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_SET for a set of homomorphisms), by *)
(* the argument of RING_HOMOMORPHISMS_INDEPENDENT in Library/fieldtheory.ml: *)
(* a relation sum_i c_i f_i = 0 gives the shorter one with coefficients c_i  *)
(* (f_i y - f_a y) (GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_LEMMA).            *)
(* Subtraction in a product ring is componentwise (RING_SUB_PRODUCT_RING);   *)
(* the free basis of a finite product ring and its trace and norm            *)
(* (FREE_BASIS_PRODUCT_RING, ALGEBRA_TRACE_NORM_PRODUCT_RING) are in section *)
(* 1 of FLT/adele_ring.ml. A finite sum of continuous maps into a            *)
(* topological ring is continuous (CONTINUOUS_MAP_RING_SUM). For the idelic  *)
(* norm (section 5): the valuation of a finite product of nonzero elements   *)
(* is the sum of their valuations (DEDEKIND_VALUATION_RING_PRODUCT); the     *)
(* contraction of a nonzero prime of O_l is a nonzero prime of O_k below it, *)
(* since it contains the ideal norm (NUMBER_FIELD_PRIME_IDEAL_CONTRACTION);  *)
(* and conjugation maps the extensions to l of an embedding of k onto the    *)
(* extensions of its conjugate (COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ).   *)
(* ------------------------------------------------------------------------- *)

let RING_SUB_PRODUCT_RING = prove
 (`!k (r:K->A ring) x y.
        ring_sub (product_ring k r) x y =
        RESTRICTION k (\i. ring_sub (r i) (x i) (y i))`,
  ASM_SIMP_TAC[ring_sub; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let CONTINUOUS_MAP_RING_SUM = prove
 (`!r (top:A topology) (top':B topology) (f:K->B->A) s.
        topological_ring r top /\ FINITE s /\
        (!i. i IN s ==> continuous_map (top',top) (f i))
        ==> continuous_map (top',top) (\x. ring_sum r s (\i. f i x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; CONTINUOUS_MAP_CONST; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_MESON_TAC[topological_ring; RING_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. ring_add r ((f:K->B->A) j x) (ring_sum r s (\i. f i x))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; continuous_map; topological_ring];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let NUMBER_FIELD_PRIME_IDEAL_CONTRACTION = prove
 (`!k:A ring l:B ring h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0(ring_of_integers l)})
        ==> prime_ideal (ring_of_integers k)
             {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} =
              {ring_0(ring_of_integers k)}) /\
            IMAGE h {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P}
            SUBSET P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
     RING_MONOMORPHISM_RING_OF_INTEGERS; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
     NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE];
    REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM; NOT_FORALL_THM] THEN
    ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; IDEAL_NORM_IN_IDEAL;
      PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS; NUMBER_FIELD_RING_OF_NUM_EQ_0;
      IDEAL_NORM_POS];
    SET_TAC[]]);;

let COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ = prove
 (`!k:A ring l:B ring h g.
        ring_homomorphism(k,l) h
        ==> ring_homomorphism_extensions (k,l,complex_ring)
             (h,RESTRICTION (ring_carrier k) (cnj o g)) =
            IMAGE (\f. RESTRICTION (ring_carrier l) (cnj o f))
                  (ring_homomorphism_extensions (k,l,complex_ring) (h,g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->complex.
      f IN EXTENSIONAL (ring_carrier l) /\
      ring_homomorphism (l,complex_ring) f
      ==> RESTRICTION (ring_carrier l) (cnj o f) IN
            EXTENSIONAL (ring_carrier l) /\
          ring_homomorphism (l,complex_ring)
            (RESTRICTION (ring_carrier l) (cnj o f)) /\
          RESTRICTION (ring_carrier l)
            (cnj o RESTRICTION (ring_carrier l) (cnj o f)) = f`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->complex`] COMPLEX_EMBEDDINGS_CNJ) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; ring_homomorphism_extensions;
              IN_ELIM_THM] THEN
  X_GEN_TAC `f:B->complex` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (ring_carrier l) (cnj o (f:B->complex))` THEN
    ASM_SMT_TAC[RESTRICTION; o_THM; CNJ_CNJ; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RESTRICTION; o_THM; RING_HOMOMORPHISM_IN_CARRIER]]);;


(* ------------------------------------------------------------------------- *)
(* Completions of an extension. For a monomorphism g : r -> s of Dedekind    *)
(* domains, a nonzero prime Q of s and its nonzero contraction P, the map of *)
(* completed fields K_P -> L_Q induced by g                                  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP) is continuous for the valuation      *)
(* topologies, since the completion of g maps P^n O_P into Q^n O_Q           *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS). For number fields this   *)
(* map is adic_completion_field_hom (O_k,O_l) h p P, a continuous            *)
(* monomorphism compatible with the embeddings of k into K_p and of l into   *)
(* L_P (NUMBER_FIELD_ADIC_COMPLETION_EXTENSION). A Dedekind domain is dense  *)
(* in the product of its completed rings of integers at finitely many        *)
(* nonzero primes (FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT, from             *)
(* FINITE_ADELE_MAP_DENSE).                                                  *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r})
        ==> continuous_map
             (adic_completion_field_topology r P,
              adic_completion_field_topology s Q)
             (fraction_field_map
               (adic_completion_ring r P,
                fraction_ring(adic_completion_ring r P))
               (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (fraction_ring(adic_completion_ring s Q))
               (ring_fractionate (adic_completion_ring s Q)
                 {a | ring_regular (adic_completion_ring s Q) a} o
                adic_completion_ring_hom s Q g))`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `fraction_field_map
      (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
      (ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring (r:A ring) P) a})
      (fraction_ring(adic_completion_ring s Q))
      (ring_fractionate (adic_completion_ring s Q)
        {a | ring_regular (adic_completion_ring (s:B ring) Q) a} o
       adic_completion_ring_hom s Q (g:A->B))`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(adic_completion_ring r P,adic_completion_ring s Q)
                     (adic_completion_ring_hom s Q (g:A->B)) /\
    !a. a IN ring_carrier r
        ==> adic_completion_ring_hom s Q g (adic_completion_ring_map r P a) =
            adic_completion_ring_map s Q (g a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM];
    ALL_TAC] THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  SUBGOAL_THEN
   `!n. IMAGE (adic_completion_ring_hom s Q (g:A->B))
              (ideal_pow (adic_completion_ring (r:A ring) P)
                         (mp:(num->A->bool)->bool) n) SUBSET
        ideal_pow (adic_completion_ring (s:B ring) Q)
                  (mq:(num->B->bool)->bool) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    MAP_EVERY EXPAND_TAC ["mp"; "mq"] THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                 `adic_completion_ring (s:B ring) Q`;
                 `adic_completion_ring_hom s Q (g:A->B)`;
                 `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
        IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_IDEAL_IMP_SUBSET];
    MATCH_MP_TAC(SET_RULE
     `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q` STRIP_ASSUME_TAC
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `KP = fraction_ring(adic_completion_ring (r:A ring) P)` THEN
  ABBREV_TAC `LQ = fraction_ring(adic_completion_ring (s:B ring) Q)` THEN
  ABBREV_TAC
   `jp = ring_fractionate (adic_completion_ring r P)
          {a | ring_regular (adic_completion_ring (r:A ring) P) a}` THEN
  ABBREV_TAC
   `jq = ring_fractionate (adic_completion_ring s Q)
          {a | ring_regular (adic_completion_ring (s:B ring) Q) a}` THEN
  ABBREV_TAC
   `H = fraction_field_map
         (adic_completion_ring (r:A ring) P,
          KP:adic_number ring) jp
         (LQ:adic_number_b ring)
         (jq o adic_completion_ring_hom s Q (g:A->B))` THEN
  ABBREV_TAC
   `fp = \x:adic_number.
           if x = ring_0 KP then &0
           else &2 zpow --(dedekind_valuation
                            (adic_completion_ring (r:A ring) P,KP) jp mp x)`
                              THEN
  ABBREV_TAC
   `fq = \x:adic_number_b.
           if x = ring_0 LQ then &0
           else &2 zpow --(dedekind_valuation
                            (adic_completion_ring (s:B ring) Q,LQ) jq mq x)`
                              THEN
  SUBGOAL_THEN
   `adic_completion_field_topology (r:A ring) P =
    mtopology(absolute_value_metric KP fp) /\
    adic_completion_field_topology (s:B ring) Q =
    mtopology(absolute_value_metric LQ fq)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[adic_completion_field_topology];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `KP:adic_number ring`;
                 `jp:(num->A->bool)->adic_number`;
                 `mp:(num->A->bool)->bool`; `&2:real`; `fp:adic_number->real`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `LQ:adic_number_b ring`;
                 `jq:(num->B->bool)->adic_number_b`;
                 `mq:(num->B->bool)->bool`; `&2:real`;
                 `fq:adic_number_b->real`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  ANTS_TAC THENL [EXPAND_TAC "fq" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL [EXPAND_TAC "fp" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (KP:adic_number ring) /\
                field (LQ:adic_number_b ring) /\
                absolute_value KP fp /\ absolute_value LQ fq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(KP,LQ) (H:adic_number-> adic_number_b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_SIMP_TAC[METRIC_CONTINUOUS_MAP; ABSOLUTE_VALUE_METRIC_FIELD] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`inv(&2):real`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `inv(&2) pow N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  X_GEN_TAC `x:adic_number` THEN STRIP_TAC THEN
  ABBREV_TAC `z = ring_sub KP a (x:adic_number)` THEN
  SUBGOAL_THEN `(z:adic_number) IN ring_carrier KP` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub LQ ((H:adic_number-> adic_number_b) a) (H x) = H z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:adic_number) IN
    IMAGE jp (ring_carrier(adic_completion_ring (r:A ring) P))`
  MP_TAC THENL
   [ASM_SIMP_TAC[IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_SUB_LZERO;
      ABSOLUTE_VALUE_NEG] THEN
    ASM_SMT_TAC[REAL_POW_1_LE];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(c:num->A->bool) IN ideal_pow (adic_completion_ring r P) mp N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`; `KP:adic_number ring`;
                   `jp:(num->A->bool)->adic_number`;
                   `mp:(num->A->bool)->bool`; `&2:real`;
                   `fp:adic_number->real`; `c:num->A->bool`; `N:num`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ASM_SMT_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `inv(&2) pow N` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[REAL_ARITH `inv(&2) = &1 / &2`]] THEN
  SUBGOAL_THEN
   `(H:adic_number->
       adic_number_b) z =
    jq(adic_completion_ring_hom s Q (g:A->B) c)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`adic_completion_ring (s:B ring) Q`; `LQ:adic_number_b ring`;
                 `jq:(num->B->bool)->adic_number_b`;
                 `mq:(num->B->bool)->bool`; `&2:real`;
                 `fq:adic_number_b->real`;
                 `adic_completion_ring_hom s Q (g:A->B) c`; `N:num`]
    DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&1 < &2:real`] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_POW_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM SET_TAC[]]);;

let adic_completion_field_hom = new_definition
 `adic_completion_field_hom (r:A ring,s:B ring) (g:A->B) P Q =
        fraction_field_map
         (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
         (ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a})
         (fraction_ring(adic_completion_ring s Q))
         (ring_fractionate (adic_completion_ring s Q)
           {a | ring_regular (adic_completion_ring s Q) a} o
          adic_completion_ring_hom s Q g)`;;

let NUMBER_FIELD_ADIC_COMPLETION_EXTENSION = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> ~(P = {ring_0 l}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_IDEAL_EXTENSION_PRIME) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\X. (P:B->bool) IN X` o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS;
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers k:A ring) p)`;
                 `fraction_ring(adic_completion_ring
                    (ring_of_integers l:B ring) P)`;
                 `adic_completion_field_hom
                   (ring_of_integers k:A ring,ring_of_integers l:B ring)
                   h p P`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `P:B->bool`; `p:A->bool`;
                 `k:A ring`; `I:A->A`; `l:B ring`; `I:B->B`; `h:A->B`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; I_THM;
    adic_completion_field_hom; RING_OF_INTEGERS; finite_adele_map; RESTRICTION;
    IN_ELIM_THM]);;

let FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT = prove
 (`!r k (h:A->B) S y U.
        dedekind_domain r /\ field_of_fractions (r,k) h /\ FINITE S /\
        (!P. P IN S ==> prime_ideal r P /\ ~(P = {ring_0 r})) /\
        y IN cartesian_product S
              (\P. IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))) /\
        open_in (product_topology S (adic_completion_field_topology r)) U /\
        y IN U
        ==> ?x. x IN ring_carrier r /\
                RESTRICTION S (finite_adele_map (r,k) h (h x)) IN U`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:finite_adele` o
    GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->adic_number->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?n. !P N z.
          P IN S /\ n <= N /\
          z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          ring_sub (fraction_ring(adic_completion_ring r P))
                   ((y:finite_adele) P) z IN
          IMAGE (ring_fractionate (adic_completion_ring r P)
                  {c | ring_regular (adic_completion_ring r P) c})
                (ideal_pow (adic_completion_ring r P)
                  (ideal_generated (adic_completion_ring r P)
                    (IMAGE (adic_completion_ring_map r P) P)) N)
          ==> z IN w P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!P. P IN S
          ==> ?n. !N z.
                n <= N /\
                z IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
                ring_sub (fraction_ring(adic_completion_ring r P))
                  ((y:finite_adele) P) z IN
                IMAGE (ring_fractionate (adic_completion_ring r P)
                        {c | ring_regular (adic_completion_ring r P) c})
                      (ideal_pow (adic_completion_ring r P)
                        (ideal_generated (adic_completion_ring r P)
                          (IMAGE (adic_completion_ring_map r P) P)) N)
                ==> z IN w P`
    MP_TAC THENL
     [ASM_SMT_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD;
       IN_CARTESIAN_PRODUCT];
      DISCH_THEN(X_CHOOSE_TAC `np:(A->bool)->num` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      MP_TAC(ISPECL [`np:(A->bool)->num`; `S:(A->bool)->bool`]
        UPPER_BOUND_FINITE_SET) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. if P IN S then
           (y:finite_adele) P
              else ring_0(fraction_ring(adic_completion_ring r P)))` THEN
  SUBGOAL_THEN `(a:finite_adele) IN integral_finite_adeles r` ASSUME_TAC THENL
   [ASM_SMT_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT;
     IN_CARTESIAN_PRODUCT; IN_SUBRING_0;
     SUBRING_ADIC_COMPLETION_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `S:(A->bool)->bool`; `n:num`; `a:finite_adele`]
   INTEGRAL_FINITE_ADELES_APPROXIMATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(h:A->B) x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; DEDEKIND_ADIC_COMPLETION_FIELD;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "ideal_pow" th)) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "a" THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; finite_adele_map;
      DEDEKIND_ADIC_COMPLETION_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The completion fibre. completion_fibre (k,l) h p is the product of the    *)
(* L_P over the primes P of O_l above p, completion_fibre_hom (k,l) h p the  *)
(* diagonal map from K_p and completion_fibre_map (k,l) h p the embedding of *)
(* l; they are ring homomorphisms, compatible with h                         *)
(* (COMPLETION_FIBRE_HOMOMORPHISMS). By the local degrees the fibre has      *)
(* dimension [l:k] over K_p (EXTENSION_DEGREE_COMPLETION_FIBRE). The         *)
(* O_p-combinations of a Z-basis of O_l form a compact subset of the fibre   *)
(* (Tychonoff and the continuity of the maps K_p -> L_P), closed since the   *)
(* fibre is Hausdorff; it contains the image of O_l, which is dense in the   *)
(* product of the O_P, so every integral element of the fibre is such a      *)
(* combination (COMPLETION_FIBRE_INTEGRAL_SPAN). Every element of the fibre  *)
(* differs from an element of l by an integral one, so the image of a        *)
(* k-basis of l spans the fibre over K_p, and by the dimension count it is a *)
(* free basis (FREE_BASIS_COMPLETION_FIBRE). Through this basis the trace    *)
(* and norm of l over k become those of the fibre over K_p, which by section *)
(* 1 are the sum and product over P of the local traces and norms            *)
(* (NUMBER_FIELD_TRACE_NORM_COMPLETIONS): N_{l/k}(y) = prod_{P|p}            *)
(* N_{L_P/K_p}(y) in K_p.                                                    *)
(* ------------------------------------------------------------------------- *)

let completion_fibre = new_definition
 `completion_fibre (k:A ring,l:B ring) (h:A->B) p =
        product_ring
         {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
         (\P. fraction_ring(adic_completion_ring (ring_of_integers l) P))`;;

let completion_fibre_hom = new_definition
 `completion_fibre_hom (k:A ring,l:B ring) (h:A->B) p =
        \a. RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P a)`;;

let completion_fibre_map = new_definition
 `completion_fibre_map (k:A ring,l:B ring) (h:A->B) p =
        \x. RESTRICTION
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (finite_adele_map (ring_of_integers l,l) I x)`;;

let COMPLETION_FIBRE_HOMOMORPHISMS = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) /\
            ring_homomorphism (l,completion_fibre (k,l) h p)
             (completion_fibre_map (k,l) h p) /\
            ring_homomorphism
             (k,fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (\a. finite_adele_map (ring_of_integers k,k) I a p) /\
            (!a. a IN ring_carrier k
                 ==> completion_fibre_map (k,l) h p (h a) =
                     completion_fibre_hom (k,l) h p
                      (finite_adele_map (ring_of_integers k,k) I a p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ~(P = {ring_0 l}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_EXTENSION];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
      RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_ELIM_THM;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; ETA_AX];
    REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
    ASM_SIMP_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers l,l) I
       (fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (l:B ring)) P) a} o
        adic_completion_ring_map (ring_of_integers l) P)` THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD;
      RING_OF_INTEGERS_FRACTION_FIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `fraction_field_map (ring_of_integers k,k) I
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
         {a | ring_regular (adic_completion_ring (ring_of_integers
           (k:A ring)) p) a} o
        adic_completion_ring_map (ring_of_integers k) p)` THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD;
      RING_OF_INTEGERS_FRACTION_FIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ASM_SMT_TAC[RESTRICTION_EXTENSION]]);;

(* ------------------------------------------------------------------------- *)
(* The setting of the proofs about the completion fibre: names S, W, tw, D   *)
(* and io for the set of primes above p, the fibre, its topology and its two *)
(* maps, with the facts about them that these proofs start from. The tactic  *)
(* chooses the names, writes the goal and the assumptions with them and      *)
(* assumes the facts; the equations for D and io are labelled "D" and "io".  *)
(* Each L_P has a basis over K_p of [L_P:K_p] elements                       *)
(* (NUMBER_FIELD_ADIC_COMPLETION_FREE_BASIS, by the local degree formula).   *)
(* ------------------------------------------------------------------------- *)

let COMPLETION_FIBRE_SETTING = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?S W tw D io.
              ({P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P} =
               S /\
               completion_fibre (k,l) h p = W /\
               product_topology S
                (adic_completion_field_topology (ring_of_integers l)) = tw /\
               completion_fibre_hom (k,l) h p = D /\
               completion_fibre_map (k,l) h p = io) /\
              product_ring S
               (\P. fraction_ring
                     (adic_completion_ring (ring_of_integers l) P)) = W /\
              (!a. RESTRICTION S
                    (\P. adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P a) =
                   D a) /\
              (!x. RESTRICTION S
                    (finite_adele_map (ring_of_integers l,l) I x) = io x) /\
              FINITE S /\ ~(S = {}) /\
              field(fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)) /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers l) P /\
                       IMAGE h p SUBSET P /\ ~(P = {ring_0 l}) /\
                       ring_monomorphism
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p),
                         fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) /\
                       continuous_map
                        (adic_completion_field_topology (ring_of_integers k) p,
                         adic_completion_field_topology (ring_of_integers l) P)
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) /\
                       (!x. x IN ring_carrier k
                            ==> adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p P
                                 (finite_adele_map
                                   (ring_of_integers k,k) I x p) =
                                finite_adele_map (ring_of_integers l,l) I
                                 (h x) P) /\
                       topological_ring
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_topology
                          (ring_of_integers l) P) /\
                       hausdorff_space
                        (adic_completion_field_topology
                          (ring_of_integers l) P)) /\
              topological_ring W tw /\ hausdorff_space tw /\
              topspace tw = ring_carrier W /\
              ring_homomorphism
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
               D /\
              continuous_map
               (adic_completion_field_topology (ring_of_integers k) p,tw) D /\
              ring_homomorphism(l,W) io /\
              (!a. a IN ring_carrier k
                   ==> finite_adele_map (ring_of_integers k,k) I a p IN
                       ring_carrier
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p)) /\
                       io (h a) =
                       D (finite_adele_map (ring_of_integers k,k) I a p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
  THEN
  MAP_EVERY EXISTS_TAC
   [`S:(B->bool)->bool`; `completion_fibre (k:A ring,l:B ring) h p`;
    `product_topology (S:(B->bool)->bool)
      (adic_completion_field_topology (ring_of_integers (l:B ring)))`;
    `completion_fibre_hom (k:A ring,l:B ring) h p`;
    `completion_fibre_map (k:A ring,l:B ring) h p`] THEN
  MP_TAC(SPEC_ALL COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; completion_fibre; completion_fibre_hom;
    completion_fibre_map] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> prime_ideal (ring_of_integers l) P /\
            IMAGE h p SUBSET P /\ ~(P = {ring_0 l}) /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            continuous_map
             (adic_completion_field_topology (ring_of_integers k) p,
              adic_completion_field_topology (ring_of_integers l) P)
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (!x. x IN ring_carrier k
                 ==> adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P
                      (finite_adele_map (ring_of_integers k,k) I x p) =
                     finite_adele_map (ring_of_integers l,l) I (h x) P) /\
            topological_ring
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_topology (ring_of_integers l) P) /\
            hausdorff_space
             (adic_completion_field_topology (ring_of_integers l) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS; NUMBER_FIELD_ADIC_COMPLETION_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; field_of_fractions];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_PRODUCT_RING; HAUSDORFF_SPACE_PRODUCT_TOPOLOGY;
    CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION; ETA_AX] THEN
  ASM_SMT_TAC[TOPOLOGICAL_RING_PRODUCT_RING; topological_ring;
              RING_HOMOMORPHISM_IN_CARRIER]);;

let COMPLETION_FIBRE_SETTING_TAC =
  MP_TAC(SPEC_ALL COMPLETION_FIBRE_SETTING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
              LABEL_TAC "fibre" th)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "D")
     (CONJUNCTS_THEN2 (LABEL_TAC "io") STRIP_ASSUME_TAC)))));;

let NUMBER_FIELD_ADIC_COMPLETION_FREE_BASIS = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> ?g. free_basis
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p P)
                 (extension_degree
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_EXTENSION_FREE_BASIS THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) p P`;
    `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`]
    EXTENSION_DEGREE_EQ_0) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; adic_completion_field_hom;
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS; field_extension; MULT_EQ_0;
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; DEDEKIND_RING_OF_INTEGERS;
    RING_OF_INTEGERS; field_of_fractions;
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION]);;

(* The type finite_adele for a second field, with elements of type B.        *)
new_type_abbrev("finite_adele_b",`:(B->bool)->adic_number_b`);;

let EXTENSION_DEGREE_COMPLETION_FIBRE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> extension_degree
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COMPLETION_FIBRE_SETTING_TAC THEN
  SUBGOAL_THEN
   `?g. !P. P IN S
            ==> free_basis
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) P))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p P)
                 (extension_degree
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)) (g P)`
  (X_CHOOSE_TAC `g:(B->bool)->num->adic_number_b`) THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM;
      NUMBER_FIELD_ADIC_COMPLETION_FREE_BASIS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`;
    `\P. adic_completion_field_hom
          (ring_of_integers k:A ring,ring_of_integers l:B ring) (h:A->B) p P`;
    `S:(B->bool)->bool`;
    `\P. extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p),
           fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p P)`;
    `g:(B->bool)->num->adic_number_b`] FREE_BASIS_PRODUCT_RING) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->finite_adele_b`
    (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
      [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
      FREE_BASIS_EXTENSION_DEGREE) o
     GEN_REWRITE_RULE (RATOR_CONV o RATOR_CONV o RAND_CONV) [ETA_AX])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_RELATIVE_LOCAL_DEGREES) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom]);;

let COMPLETION_FIBRE_INTEGRAL_SPAN = prove
 (`!k:A ring l:B ring h p m u y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        free_basis (integer_ring,ring_of_integers l) (ring_of_int l) m u /\
        y IN cartesian_product
              {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
              (\P. IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers l) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers l) P)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers l) P)))
        ==> ?c. (!j. j < m
                     ==> c j IN
                         IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers k) p)
                                 {a | ring_regular
                                       (adic_completion_ring
                                         (ring_of_integers k) p) a})
                               (ring_carrier
                                 (adic_completion_ring
                                   (ring_of_integers k) p))) /\
                y = ring_sum (completion_fibre (k,l) h p) {j | j < m}
                     (\j. ring_mul (completion_fibre (k,l) h p)
                           (completion_fibre_hom (k,l) h p (c j))
                           (completion_fibre_map (k,l) h p (u j)))`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COMPLETION_FIBRE_SETTING_TAC THEN
  ABBREV_TAC
   `Op = IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers (k:A ring)) p)
                       a})
               (ring_carrier(adic_completion_ring (ring_of_integers k) p))` THEN
  SUBGOAL_THEN
   `compact_in (adic_completion_field_topology (ring_of_integers k) p)
               (Op:adic_number->bool) /\
    topological_ring
     (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     (adic_completion_field_topology (ring_of_integers (k:A ring)) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
     RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `fc = \c. ring_sum W {j | j < m}
              (\j. ring_mul W
                    ((D:adic_number->finite_adele_b) (c j))
                    ((io:B->finite_adele_b)
                      ((u:num->B) j)))` THEN
  SUBGOAL_THEN `!j. j < m ==> (u:num->B) j IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (product_topology {j | j < m}
       (\j. adic_completion_field_topology (ring_of_integers (k:A ring)) p),
      tw) (fc:(num->adic_number)->finite_adele_b)` ASSUME_TAC THENL
   [EXPAND_TAC "fc" THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_SUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x:num->adic_number.
          (D:adic_number->finite_adele_b) (x j)) =
        D o (\x. x j)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `adic_completion_field_topology (ring_of_integers (k:A ring)) p` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_ELIM_THM];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = IMAGE (fc:(num->adic_number)->finite_adele_b)
              (cartesian_product {j | j < m}
                (\j. Op:adic_number->bool))` THEN
  SUBGOAL_THEN `closed_in tw (C:finite_adele_b->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN; IMAGE_COMPACT_IN;
      COMPACT_IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:finite_adele_b) IN C` MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "C"
      THEN REWRITE_TAC[IN_IMAGE; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN EXPAND_TAC "fc" THEN SIMP_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`; `S:(B->bool)->bool`;
    `y:finite_adele_b`; `topspace tw DIFF (C:finite_adele_b->bool)`]
   FINITE_ADELE_MAP_DENSE_INTEGRAL_PRODUCT) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD; I_THM] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ ~c ==> ~(a /\ b ==> c)`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[closed_in];
    ASM_SMT_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN_IMAGE;
      RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; IN_DIFF] THEN X_GEN_TAC `x:B` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> ring_mul l (ring_of_int l ((z:num->int) j)) ((u:num->B) j) IN
            ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_MUL; RING_OF_INT; free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) = ring_sum l {j | j < m}
             (\j. ring_mul l (ring_of_int l ((z:num->int) j)) ((u:num->B) j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS; RING_SUM_RING_OF_INTEGERS; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:B` &&
    can (find_term
      (fun t -> is_const t && fst(dest_const t) = "ring_of_integers"))
        (rhs(concl th)))) THEN
  SUBGOAL_THEN
   `(io:B->finite_adele_b) x =
    ring_sum W {j | j < m}
     (\j. ring_mul W (ring_of_int W ((z:num->int) j)) (io ((u:num->B) j)))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:B`)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; FINITE_NUMSEG_LT;
                   IN_ELIM_THM; RING_MUL; RING_OF_INT; o_DEF]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism")) THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  EXPAND_TAC "C" THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `RESTRICTION {j:num | j < m}
     (\j. ring_of_int
           (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
           ((z:num->int) j))` THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION; RING_HOMOMORPHISM_RING_OF_INT; IN_IMAGE;
    RING_OF_INT; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    RING_MONOMORPHISM_FRACTIONATE]);;

let FREE_BASIS_COMPLETION_FIBRE = prove
 (`!k:A ring l:B ring h p n w.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        free_basis (k,l) h n w
        ==> free_basis
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) n
             (completion_fibre_map (k,l) h p o w)`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EXTENSION_DEGREE_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = extension_degree(k:A ring,l:B ring) h` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_EXTENSION_DEGREE; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  COMPLETION_FIBRE_SETTING_TAC THEN
  MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN ASM_REWRITE_TAC[o_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; free_basis];
    SUBGOAL_THEN
   `!i. i < extension_degree(k:A ring,l:B ring) h
        ==> (w:num->B) i IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[free_basis];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!x:B. x IN ring_carrier l
          ==> (io:B->finite_adele_b) x IN
              ring_span
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
               (D:adic_number->finite_adele_b)
               (IMAGE (io o w) {i | i < extension_degree(k:A ring,l:B ring)
                 (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `!i. i < extension_degree(k:A ring,l:B ring) h
          ==> (h:A->B) (a i) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; FINITE_NUMSEG_LT;
                   IN_ELIM_THM; RING_MUL; o_DEF]) o
      check (fun th ->
        has_var "io" th &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism")) THEN
    ASM_SMT_TAC[RING_SPAN_SUM; RING_HOMOMORPHISM_MUL; RING_SPAN_MUL;
      RING_HOMOMORPHISM_IN_CARRIER; RING_SPAN_INC; IN_IMAGE];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!y. y IN cartesian_product S
              (\P. IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers l) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers l) P)
                                 a})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers
                             (l:B ring)) P)))
        ==> y IN
            ring_span
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
             (D:adic_number->finite_adele_b)
             (IMAGE ((io:B->finite_adele_b) o
                     (w:num->B))
                    {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:finite_adele_b` THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `u:num->B`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `extension_degree (subfield_generated l {},l)
                     (I:B->B)`;
                   `u:num->B`; `y:finite_adele_b`]
      COMPLETION_FIBRE_INTEGRAL_SPAN) THEN
    ASM_SMT_TAC[RING_SPAN_SUM; IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE;
      RING_SPAN_MUL; RING_OF_INTEGERS_SUBSET; free_basis];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!y. y IN ring_carrier W
        ==> y IN
            ring_span
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),W)
             (D:adic_number->finite_adele_b)
             (IMAGE ((io:B->finite_adele_b) o
                     (w:num->B))
                    {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:finite_adele_b` THEN
    DISCH_TAC THEN
    ABBREV_TAC
     `a = RESTRICTION
           {P | prime_ideal (ring_of_integers l) P /\
                ~(P = {ring_0 (ring_of_integers l)})}
           (\P. if P IN S then
             (y:finite_adele_b) P
                else ring_0(fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring)) P)))`
                                             THEN
    SUBGOAL_THEN
     `(a:finite_adele_b) IN
      ring_carrier(finite_adele_ring (ring_of_integers l))`
    ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      UNDISCH_TAC `(y:finite_adele_b) IN ring_carrier W`
         THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(B->bool)->bool` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RESTRICTION] THEN
        ASM_SMT_TAC[IN_SUBRING_0; SUBRING_ADIC_COMPLETION_INTEGERS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                   `a:finite_adele_b`;
                   `S:(B->bool)->bool`; `0`] FINITE_ADELE_MAP_DENSE) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]
      THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS];
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `y = ring_add W (ring_sub W y ((io:B->finite_adele_b) x)) (io x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      W(MATCH_MP_TAC o RING_RULE o snd) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_ADD THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[RING_SUB_PRODUCT_RING;
      RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_sub (finite_adele_ring (ring_of_integers l))
        (a:finite_adele_b)
        (finite_adele_map (ring_of_integers l,l) I x) IN
      integral_finite_adeles (ring_of_integers l)` THEN
    REWRITE_TAC[integral_finite_adeles; FINITE_ADELE_RING_SUB;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
    EXPAND_TAC "a" THEN REMOVE_THEN "io" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!i j. i < extension_degree(k:A ring,l:B ring) (h:A->B) /\
          j < extension_degree(k,l) h /\
          (io:B->finite_adele_b)
            ((w:num->B) i) =
          io (w j)
          ==> i = j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:num->B) i = w j` ASSUME_TAC THENL
     [MP_TAC(ASSUME `~(S:(B->bool)->bool = {})`) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `P:B->bool`) THEN
      UNDISCH_TAC `(io:B->finite_adele_b) ((w:num->B) i) = io (w j)` THEN
      USE_THEN "io" (fun th ->
        REWRITE_TAC[GSYM th; RESTRICTION_EXTENSION]) THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    has_const "finite_adele_map" th)) THEN
  REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                 `P:B->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
    RING_OF_INTEGERS; ring_monomorphism];
      ALL_TAC] THEN
    ASM_SMT_TAC[FREE_BASIS_FIELD; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
    X_GEN_TAC `y:finite_adele_b` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:finite_adele_b` o
    check (fun th -> is_forall(concl th) &&
      has_const "ring_span" th &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "W"))
          (lhand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`D:adic_number->finite_adele_b`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `W:finite_adele_b ring`;
    `IMAGE ((io:B->finite_adele_b) o
            (w:num->B))
           {i | i < extension_degree(k:A ring,l:B ring) (h:A->B)}`]
    RING_SPAN_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `c:finite_adele_b-> adic_number` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\i. (c:finite_adele_b->
          adic_number)
        ((io:B->finite_adele_b)
          ((w:num->B) i))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; o_THM];
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_BASIS_RING_SUM_IMAGE o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_THM]]]);;

let NUMBER_FIELD_TRACE_NORM_COMPLETIONS = prove
 (`!k:A ring l:B ring h p y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        y IN ring_carrier l
        ==> finite_adele_map (ring_of_integers k,k) I
             (algebra_trace (k,l) h y) p =
            ring_sum (fraction_ring(adic_completion_ring
              (ring_of_integers k) p))
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. algebra_trace
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (finite_adele_map (ring_of_integers l,l) I y P)) /\
            finite_adele_map (ring_of_integers k,k) I
             (algebra_norm (k,l) h y) p =
            ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. algebra_norm
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (finite_adele_map (ring_of_integers l,l) I y P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num->B` o MATCH_MP FINITE_EXTENSION_FREE_BASIS o
    CONJUNCT1) THEN
  MP_TAC(SPEC_ALL COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `completion_fibre_hom (k:A ring,l:B ring) h p`;
    `\a. finite_adele_map (ring_of_integers k,k) I a (p:A->bool)`;
    `completion_fibre_map (k:A ring,l:B ring) h p`;
    `k:A ring`; `l:B ring`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `completion_fibre (k:A ring,l:B ring) h p`;
    `extension_degree(k:A ring,l:B ring) h`; `w:num->B`; `y:B`]
   ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FREE_BASIS_COMPLETION_FIBRE] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; completion_fibre_map] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}`
     THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN S
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            ?n g. free_basis
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P) n g`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "S" THEN
    ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_FREE_BASIS;
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `\P. adic_completion_field_hom
          (ring_of_integers k:A ring,ring_of_integers l:B ring) (h:A->B) p P`;
    `S:(B->bool)->bool`;
    `RESTRICTION S (finite_adele_map (ring_of_integers l,l) I (y:B))`]
   ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RESTRICTION]] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; completion_fibre;
    completion_fibre_map]);;

(* ------------------------------------------------------------------------- *)
(* Norms and valuations in completions. Let g : r -> s be a monomorphism of  *)
(* Dedekind domains, Q a nonzero prime of s whose contraction P is nonzero,  *)
(* with ramification index e and residue degree f nonzero, and H : K_P ->    *)
(* L_Q the map of completed fields (adic_completion_field_hom).              *)
(*                                                                           *)
(* The completed extension O_P -> O_Q has a free basis of size e f, which is *)
(* also a K_P-basis of L_Q (DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS, from  *)
(* DEDEKIND_ADIC_COMPLETION_FREE_BASIS), so the norms and traces of integers *)
(* are integral (DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL). The          *)
(* completed extension has ramification index e                              *)
(* (DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX), so v_Q(H a) = e v_P(a)     *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION).                           *)
(*                                                                           *)
(* The norm formula v_P(N y) = f v_Q(y)                                      *)
(* (DEDEKIND_ADIC_COMPLETION_NORM_VALUATION) follows. Units of O_Q have unit *)
(* norms, so v_P(N y) depends only on v_Q(y). With m = v_Q(y) and a          *)
(* uniformizer p of K_P, y^e and the m-th power of H p have the same         *)
(* valuation, and N(H p) = p^(e f) gives e v_P(N y) = e f m. For number      *)
(* fields this is NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION.               *)
(*                                                                           *)
(* An element of K_P is an integral unit iff it is nonzero of valuation 0    *)
(* (FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT, from                             *)
(* FINITE_ADELE_VALUATION_UNIT). For number fields,                          *)
(* NUMBER_FIELD_ADIC_COMPLETION_DATA collects the hypotheses of this section *)
(* at a prime P above p, NUMBER_FIELD_PRIMES_ABOVE gives them for all P | p  *)
(* (finitely many), and the local norm maps units to units                   *)
(* (NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT).                                 *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        {c | c IN ring_carrier(adic_completion_ring r P) /\
             adic_completion_ring_hom s Q g c IN
             ideal_generated (adic_completion_ring s Q)
              (IMAGE (adic_completion_ring_map s Q) Q)} =
        ideal_generated (adic_completion_ring r P)
         (IMAGE (adic_completion_ring_map r P) P)
        ==> ramification_index
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g)
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q)) =
            ramification_index (r,s) g Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ramification_index] THEN
  MP_TAC(SPEC_ALL DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ ~(t = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; IN_RING_IDEAL_0;
     RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IDEAL_GENERATED_IMAGE_IDEAL_GENERATED o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES; DEDEKIND_ADIC_COMPLETION_VALUATION;
    RING_HOMOMORPHISM_IN_CARRIER;
    RING_MONOMORPHISM_EQ_0] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `t:A`]
    IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING) THEN
  ASM_SMT_TAC[ramification_index; DEDEKIND_ADIC_COMPLETION_VALUATION;
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER;
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; IDEAL_VALUATION_PRIME]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0)
        ==> ?b. free_basis
                 (adic_completion_ring r P,adic_completion_ring s Q)
                 (adic_completion_ring_hom s Q g)
                 (ramification_index (r,s) g Q * residue_degree (r,s) g Q)
                 b /\
                free_basis
                 (fraction_ring(adic_completion_ring r P),
                  fraction_ring(adic_completion_ring s Q))
                 (adic_completion_field_hom (r,s) g P Q)
                 (ramification_index (r,s) g Q * residue_degree (r,s) g Q)
                 (ring_fractionate (adic_completion_ring s Q)
                   {a | ring_regular (adic_completion_ring s Q) a} o b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = ramification_index (r:A ring,s:B ring) g Q` THEN
  ABBREV_TAC `f = residue_degree (r:A ring,s:B ring) g Q` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_of_fractions] th))) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `adic_completion_ring s (Q:B->bool)`;
    `adic_completion_ring_hom s (Q:B->bool) (g:A->B)`; `e * f:num`;
    `\i. adic_completion_ring_map s (Q:B->bool)
          (ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f)))`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`]
   FREE_BASIS_FRACTION_FIELD_MAP) THEN
  ASM_SMT_TAC[adic_completion_field_hom; FREE_BASIS_MONOMORPHISM; MULT_EQ_0]);;

let DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL = prove
 (`!r s (g:A->B) Q P x.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0) /\
        x IN ring_carrier(adic_completion_ring s Q)
        ==> algebra_trace
             (fraction_ring(adic_completion_ring r P),
              fraction_ring(adic_completion_ring s Q))
             (adic_completion_field_hom (r,s) g P Q)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} x) =
            ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a}
             (algebra_trace (adic_completion_ring r P,adic_completion_ring s Q)
               (adic_completion_ring_hom s Q g) x) /\
            algebra_norm
             (fraction_ring(adic_completion_ring r P),
              fraction_ring(adic_completion_ring s Q))
             (adic_completion_field_hom (r,s) g P Q)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} x) =
            ring_fractionate (adic_completion_ring r P)
             {a | ring_regular (adic_completion_ring r P) a}
             (algebra_norm (adic_completion_ring r P,adic_completion_ring s Q)
               (adic_completion_ring_hom s Q g) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_SMT_TAC[adic_completion_field_hom; ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; DEDEKIND_PRIME_IDEAL_CONTRACTION;
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM; field_of_fractions]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION = prove
 (`!r s (g:A->B) Q P a.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        ~(a = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> dedekind_valuation
             (adic_completion_ring s Q,fraction_ring(adic_completion_ring s Q))
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a})
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q))
             (adic_completion_field_hom (r,s) g P Q a) =
            &(ramification_index (r,s) g Q) *
            dedekind_valuation
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  SUBGOAL_THEN
   `IMAGE (adic_completion_ring_hom s Q (g:A->B)) mp SUBSET
    (mq:(num->B->bool)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mp"; "mq"] THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                   `adic_completion_ring (s:B ring) Q`;
                   `adic_completion_ring_hom s Q (g:A->B)`;
                   `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
          IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; SUBSET;
        FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
        RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_IDEAL_IMP_SUBSET];
      MATCH_MP_TAC(SET_RULE
       `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM; IN_IMAGE] THEN
    EXISTS_TAC `(g:A->B) p` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier(adic_completion_ring r P) /\
         adic_completion_ring_hom s Q (g:A->B) c IN mq} =
    (mp:(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `prime_ideal (adic_completion_ring r P)
       {c | c IN ring_carrier(adic_completion_ring r P) /\
            adic_completion_ring_hom s Q (g:A->B) c IN mq}`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE;
       RING_MONOMORPHISM_IMP_HOMOMORPHISM; MAXIMAL_IMP_PRIME_IDEAL];
      ALL_TAC] THEN
    UNDISCH_TAC `maximal_ideal (adic_completion_ring r P)
                  (mp:(num->A->bool)->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{c | c IN ring_carrier(adic_completion_ring r P) /\
           adic_completion_ring_hom s Q (g:A->B) c IN mq}` o CONJUNCT2) THEN
    ASM_SIMP_TAC[PRIME_IMP_PROPER_IDEAL] THEN
    MATCH_MP_TAC(SET_RULE
     `!s t:C->bool. s SUBSET t ==> ~(s PSUBSET t) ==> t = s`) THEN
    MP_TAC(MATCH_MP RING_IDEAL_IMP_SUBSET (MATCH_MP MAXIMAL_IMP_RING_IDEAL
     (ASSUME `maximal_ideal (adic_completion_ring (r:A ring) P)
                (mp:(num->A->bool)->bool)`))) THEN
    UNDISCH_TAC
     `IMAGE (adic_completion_ring_hom s Q (g:A->B)) mp SUBSET
      (mq:(num->B->bool)->bool)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`; `adic_completion_ring (s:B ring) Q`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_ring_hom s Q (g:A->B)`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring (r:A ring) P) a}`;
    `ring_fractionate (adic_completion_ring s Q)
      {a | ring_regular (adic_completion_ring (s:B ring) Q) a}`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
    `mq:(num->B->bool)->bool`; `a:adic_number`]
   DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; field_of_fractions;
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
    DEDEKIND_ADIC_COMPLETION_RAMIFICATION_INDEX]);;

let DEDEKIND_ADIC_COMPLETION_NORM_VALUATION = prove
 (`!r s (g:A->B) Q P y.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        ~(residue_degree (r,s) g Q = 0) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring s Q)) /\
        ~(y = ring_0(fraction_ring(adic_completion_ring s Q)))
        ==> dedekind_valuation
             (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             (algebra_norm
               (fraction_ring(adic_completion_ring r P),
                fraction_ring(adic_completion_ring s Q))
               (adic_completion_field_hom (r,s) g P Q) y) =
            &(residue_degree (r,s) g Q) *
            dedekind_valuation
             (adic_completion_ring s Q,fraction_ring(adic_completion_ring s Q))
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a})
             (ideal_generated (adic_completion_ring s Q)
               (IMAGE (adic_completion_ring_map s Q) Q))
             y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `KP = fraction_ring(adic_completion_ring (r:A ring) P)` THEN
  ABBREV_TAC `LQ = fraction_ring(adic_completion_ring (s:B ring) Q)` THEN
  ABBREV_TAC
   `jp = ring_fractionate (adic_completion_ring r P)
          {a | ring_regular (adic_completion_ring (r:A ring) P) a}` THEN
  ABBREV_TAC
   `jq = ring_fractionate (adic_completion_ring s Q)
          {a | ring_regular (adic_completion_ring (s:B ring) Q) a}` THEN
  ABBREV_TAC
   `mp = ideal_generated (adic_completion_ring r P)
          (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  ABBREV_TAC
   `mq = ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) (Q:B->bool))` THEN
  ABBREV_TAC `H = adic_completion_field_hom (r:A ring,s:B ring) g P Q` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ)
        ==> ~(algebra_norm (KP,LQ) H x =
              ring_0(KP:adic_number ring)) /\
            algebra_norm (KP,LQ)
             (H:adic_number->
                adic_number_b) x IN ring_carrier KP` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_NORM_UNIT;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; field_of_fractions; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ) /\
        &0 <= dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ) jq mq x
        ==> &0 <= dedekind_valuation
                   (adic_completion_ring (r:A ring) P,KP) jp mp
                   (algebra_norm (KP,LQ)
                     (H:adic_number->
                        adic_number_b) x)` ASSUME_TAC THENL
   [X_GEN_TAC `x:adic_number_b` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (s:B ring) Q`;
                   `LQ:adic_number_b ring`; `jq:(num->B->bool)->adic_number_b`;
                   `mq:(num->B->bool)->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:adic_number_b` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
                   `c:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`; `KP:adic_number ring`;
                   `jp:(num->A->bool)->adic_number`; `mp:(num->A->bool)->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `algebra_norm (KP,LQ) (H:adic_number-> adic_number_b) x` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_SMT_TAC[IN_IMAGE; ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (KP:adic_number ring) /\ field (LQ:adic_number_b ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier LQ /\ ~(x = ring_0 LQ) /\
        dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ) jq mq x = &0
        ==> dedekind_valuation (adic_completion_ring (r:A ring) P,KP) jp mp
             (algebra_norm (KP,LQ)
               (H:adic_number->
                  adic_number_b) x) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; FIELD_INV_EQ_0; ALGEBRA_NORM_INV;
     DEDEKIND_VALUATION_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (KP,LQ) (H:adic_number-> adic_number_b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c:adic_number_b.
      a IN ring_carrier LQ /\ ~(a = ring_0 LQ) /\
      c IN ring_carrier LQ /\ ~(c = ring_0 LQ) /\
      dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
        (jq:(num->B->bool)->adic_number_b) mq a =
      dedekind_valuation (adic_completion_ring s Q,LQ) jq mq c
      ==> dedekind_valuation (adic_completion_ring (r:A ring) P,KP)
           (jp:(num->A->bool)->adic_number) mp
           (algebra_norm (KP,LQ)
             (H:adic_number->
                adic_number_b) a) =
          dedekind_valuation (adic_completion_ring r P,KP) jp mp
           (algebra_norm (KP,LQ) H c)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `ring_mul LQ (a:adic_number_b) (ring_inv LQ c)` o
      check (let tm = `&0:int` in fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = tm)) (concl th) &&
        is_eq(rand(concl(SPEC_ALL th))))) THEN
    ASM_SMT_TAC[RING_MUL; FIELD_MUL_EQ_0; ALGEBRA_NORM_MUL; ALGEBRA_NORM_INV;
      DEDEKIND_VALUATION_MUL;
      DEDEKIND_VALUATION_INV; RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `t:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (t:A) IN
    ring_carrier(adic_completion_ring r P) /\
    ~(adic_completion_ring_map r P t = ring_0(adic_completion_ring r P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; IDEAL_GENERATED_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (adic_completion_ring (r:A ring) P,KP)
     (jp:(num->A->bool)->adic_number)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jp:(num->A->bool)->adic_number)
      (adic_completion_ring_map r P (t:A)) IN ring_carrier KP /\
    ~(jp (adic_completion_ring_map r P t) = ring_0 KP) /\
    dedekind_valuation (adic_completion_ring (r:A ring) P,KP) jp mp
      (jp (adic_completion_ring_map r P t)) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME;
      RING_MONOMORPHISM_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `wpi = (jp:(num->A->bool)->adic_number)
          (adic_completion_ring_map r P (t:A))` THEN
  SUBGOAL_THEN
   `(H:adic_number->
       adic_number_b) wpi IN ring_carrier LQ /\
    ~(H wpi = ring_0 LQ) /\
    dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
      (jq:(num->B->bool)->adic_number_b) mq (H wpi) =
    &(ramification_index (r:A ring,s) (g:A->B) Q) /\
    algebra_norm (KP,LQ) H (H wpi) =
    ring_pow KP wpi (ramification_index (r,s) g Q * residue_degree (r,s) g Q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`;
                     `P:A->bool`; `wpi:adic_number`]
        DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
      ASM_REWRITE_TAC[INT_MUL_RID];
      ASM_SMT_TAC[ALGEBRA_TRACE_NORM_BASE_FREE_BASIS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:int. ?z:adic_number_b.
      z IN ring_carrier LQ /\ ~(z = ring_0 LQ) /\
      dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
        (jq:(num->B->bool)->adic_number_b) mq z =
      &(ramification_index (r:A ring,s) (g:A->B) Q) * m /\
      dedekind_valuation (adic_completion_ring r P,KP)
        (jp:(num->A->bool)->adic_number) mp
        (algebra_norm (KP,LQ)
          (H:adic_number->
             adic_number_b) z) =
      &(ramification_index (r,s) g Q * residue_degree (r,s) g Q) * m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
      (SPEC `m:int` INT_IMAGE) THENL
     [ASM_SMT_TAC[RING_POW; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW;
        ALGEBRA_NORM_POW];
      EXISTS_TAC
       `ring_inv LQ (ring_pow LQ ((H:adic_number-> adic_number_b) wpi) k)` THEN
      ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0;
                   DEDEKIND_VALUATION_INV; DEDEKIND_VALUATION_POW;
                   ALGEBRA_NORM_INV; ALGEBRA_NORM_POW] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `dedekind_valuation (adic_completion_ring (s:B ring) Q,LQ)
     (jq:(num->B->bool)->adic_number_b) mq
     (y:adic_number_b)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:adic_number_b` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_pow LQ (y:adic_number_b)
      (ramification_index (r:A ring,s:B ring) (g:A->B) Q)`;
    `z:adic_number_b`]) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW;
    ALGEBRA_NORM_POW; DEDEKIND_RAMIFICATION_INDEX_NONZERO; GSYM INT_OF_NUM_MUL;
    GSYM INT_MUL_ASSOC; INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]);;

let NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION = prove
 (`!k:A ring l:B ring h p P y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P)) /\
        ~(y = ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers l) P)))
        ==> dedekind_valuation
             (adic_completion_ring (ring_of_integers k) p,
              fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) p) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) p)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
             (algebra_norm
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y) =
            &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
            dedekind_valuation
             (adic_completion_ring (ring_of_integers l) P,
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) P) a})
             (ideal_generated (adic_completion_ring (ring_of_integers l) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) P) P))
             y`,
  ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_EXTENSION;
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS; NUMBER_FIELD_IMP_FIELD;
    DEDEKIND_ADIC_COMPLETION_NORM_VALUATION; DEDEKIND_RING_OF_INTEGERS;
    RING_OF_INTEGERS; RING_MONOMORPHISM_RING_OF_INTEGERS;
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING]);;

let FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT = prove
 (`!r P (y:adic_number).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> (ring_unit
              (subring_generated (fraction_ring(adic_completion_ring r P))
                (IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ring_carrier(adic_completion_ring r P))))
              y <=>
             ~(y = ring_0(fraction_ring(adic_completion_ring r P))) /\
             dedekind_valuation
              (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a})
              (ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) P))
              y = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `P:A->bool`;
    `RESTRICTION {Q | prime_ideal r Q /\ ~(Q = {ring_0 r})}
      (\Q. if Q = P then y
           else ring_1(fraction_ring(adic_completion_ring (r:A ring) Q)))`]
   FINITE_ADELE_VALUATION_UNIT) THEN
  ASM_REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; RESTRICTION] THEN
    X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=>
      a /\ b ==> c`] THEN ASM_SMT_TAC[IN_IMAGE; RING_1; RING_HOMOMORPHISM_1;
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let NUMBER_FIELD_ADIC_COMPLETION_DATA = prove
 (`!k:A ring l:B ring h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> dedekind_domain(ring_of_integers k) /\
            dedekind_domain(ring_of_integers l) /\
            ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
            ~(P = {ring_0(ring_of_integers l)}) /\
            p = {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
            ~(p = {ring_0(ring_of_integers k)}) /\
            ~(ramification_index (ring_of_integers k,ring_of_integers l) h P =
              0) /\
            ~(residue_degree (ring_of_integers k,ring_of_integers l) h P = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_SMT_TAC[NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS; NUMBER_FIELD_IMP_FIELD;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
    RING_MONOMORPHISM_RING_OF_INTEGERS; FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
    FIELD_IMP_NONTRIVIAL_RING]);;

let NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT = prove
 (`!k:A ring l:B ring h p P y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers l) P))
        ==> (ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l) P))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p P) y) <=>
             ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers l) P)) y)`,
  ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_DATA; ALGEBRA_NORM_UNIT;
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS]);;

let NUMBER_FIELD_PRIMES_ABOVE = prove
 (`!k:A ring l:B ring h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> FINITE {P | prime_ideal (ring_of_integers l) P /\
                        IMAGE h p SUBSET P} /\
            !P. prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
                ==> ~(P = {ring_0(ring_of_integers l)}) /\
                    p = {x | x IN ring_carrier(ring_of_integers k) /\
                             h x IN P}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The idelic norm. For a homomorphism h : k -> l of number fields,          *)
(* idelic_norm (k,l) h takes an idele x of l to the pair of an infinite and  *)
(* a finite part. At a complex embedding g of k the infinite part is the     *)
(* product of x over the embeddings of l that extend g                       *)
(* (infinite_idelic_norm); at a nonzero prime p of O_k the finite part is    *)
(* the product over the P | p of the local norms N_{L_P/K_p}(x_P)            *)
(* (finite_idelic_norm). The idelic norm is the algebra norm of A_l over     *)
(* A_k; this is its componentwise form.                                      *)
(*                                                                           *)
(* The infinite part keeps the conjugation condition of the infinite adeles, *)
(* because conjugation permutes the extensions, and it takes units to units  *)
(* and is multiplicative (INFINITE_IDELIC_NORM). The finite part takes       *)
(* ideles to ideles: its components are units because local norms of units   *)
(* are, and at almost all p they are integral units, since v_p(N_{L_P/K_p}   *)
(* y) = f v_P(y) by section 4 (FINITE_IDELIC_NORM_UNIT); it is               *)
(* multiplicative (FINITE_IDELIC_NORM_MUL). So idelic_norm is a homomorphism *)
(* of idele groups (GROUP_HOMOMORPHISM_IDELIC_NORM). On principal ideles it  *)
(* is the global norm (IDELIC_NORM_ADELE_MAP): at the infinite places        *)
(* because the norm is the product of the conjugates over an embedding       *)
(* (ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE), at the finite places by        *)
(* NUMBER_FIELD_TRACE_NORM_COMPLETIONS.                                      *)
(*                                                                           *)
(* The valuation of the norm at p is the sum over P | p of f_P v_P(x)        *)
(* (FINITE_IDELIC_NORM_VALUATION).                                           *)
(* ------------------------------------------------------------------------- *)

let infinite_idelic_norm = new_definition
 `infinite_idelic_norm (k:A ring,l:B ring) (h:A->B) (z:(B->complex)->complex) =
        RESTRICTION (complex_embeddings k)
         (\g. cproduct (ring_homomorphism_extensions (k,l,complex_ring) (h,g))
                       z)`;;

let finite_idelic_norm = new_definition
 `finite_idelic_norm (k:A ring,l:B ring) (h:A->B)
     (a:finite_adele_b) =
        RESTRICTION {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0(ring_of_integers k)})}
         (\p. ring_product
               (fraction_ring(adic_completion_ring (ring_of_integers k) p))
               {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
               (\P. algebra_norm
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p),
                      fraction_ring
                       (adic_completion_ring (ring_of_integers l) P))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h p P)
                     (a P)))`;;

(* The type adele for a second field, with elements of type B.               *)
new_type_abbrev("adele_b",`:((B->complex)->complex)#finite_adele_b`);;

let idelic_norm = new_definition
 `idelic_norm (k:A ring,l:B ring) (h:A->B)
     (x:adele_b) =
        infinite_idelic_norm (k,l) h (FST x),
        finite_idelic_norm (k,l) h (SND x)`;;

(* ------------------------------------------------------------------------- *)
(* The extensions to l of a complex embedding of k are finitely many complex *)
(* embeddings of l.                                                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE = prove
 (`!(k:A ring) (l:B ring) h g.
        number_field l
        ==> FINITE(ring_homomorphism_extensions (k,l,complex_ring) (h,g)) /\
            ring_homomorphism_extensions (k,l,complex_ring) (h,g) SUBSET
            complex_embeddings l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET]
   `!s t:(B->complex)->bool.
        FINITE t /\ s SUBSET t ==> FINITE s /\ s SUBSET t`) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SUBSET; ring_homomorphism_extensions;
    complex_embeddings; IN_ELIM_THM]);;

let INFINITE_IDELIC_NORM = prove
 (`!k:A ring l:B ring h.
        number_field l /\ ring_homomorphism(k,l) h
        ==> (!z. z IN ring_carrier(infinite_adele_ring l)
                 ==> infinite_idelic_norm (k,l) h z IN
                     ring_carrier(infinite_adele_ring k)) /\
            (!z. ring_unit (infinite_adele_ring l) z
                 ==> ring_unit (infinite_adele_ring k)
                      (infinite_idelic_norm (k,l) h z)) /\
            (!z w. infinite_idelic_norm (k,l) h
                    (ring_mul (infinite_adele_ring l) z w) =
                   ring_mul (infinite_adele_ring k)
                    (infinite_idelic_norm (k,l) h z)
                    (infinite_idelic_norm (k,l) h w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. FINITE(ring_homomorphism_extensions (k,l,complex_ring)
                ((h:A->B),g)) /\
        ring_homomorphism_extensions (k,l,complex_ring) (h,g) SUBSET
        complex_embeddings l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring l)
        ==> infinite_idelic_norm (k:A ring,l:B ring) (h:A->B) z IN
            ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[infinite_idelic_norm; RESTRICTION_IN_CARTESIAN_PRODUCT;
                IN_UNIV] THEN
    ASM_SMT_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ;
      COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ; CPRODUCT_IMAGE;
      COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CPRODUCT; CPRODUCT_EQ; o_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:(B->complex)->complex` THEN STRIP_TAC THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[infinite_idelic_norm; RESTRICTION; CPRODUCT_EQ_0] THEN
    ASM SET_TAC[];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INFINITE_ADELE_RING; infinite_idelic_norm] THEN
    ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; CPRODUCT_MUL;
      CPRODUCT_EQ]]);;

let FINITE_IDELIC_NORM_UNIT = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers l)) a
        ==> ring_unit (finite_adele_ring (ring_of_integers k))
                      (finite_idelic_norm (k,l) h a)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[finite_idelic_norm; EXTENSIONAL; IN_ELIM_THM; RESTRICTION];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
                 RING_UNIT_PRODUCT] THEN
    ASM_SMT_TAC[NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT; RING_OF_INTEGERS;
      RING_UNIT_IN_CARRIER];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\P. {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P})
       {P | prime_ideal (ring_of_integers l) P /\
            ~(P = {ring_0 (ring_of_integers l)}) /\
            ~ring_unit
             (subring_generated
              (fraction_ring (adic_completion_ring (ring_of_integers l) P))
             (IMAGE
              (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
              {a | ring_regular (adic_completion_ring
                (ring_of_integers l) P) a})
             (ring_carrier (adic_completion_ring (ring_of_integers l) P))))
             ((a:finite_adele_b) P)}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[TAUT `a /\ b /\ ~c ==> d <=> a /\ b /\ ~d ==> c`;
                NOT_EXISTS_THM] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
    W(fun (asl,w) ->
      let prod = find_term (fun t -> is_comb t &&
        (let f,_ = strip_comb t in is_const f &&
           fst(dest_const f) = "ring_product")) w in
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`; prod]
        FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT)) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_PRODUCT] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(fun (asl,w) ->
      let prod = find_term (fun t -> is_comb t &&
        (let f,_ = strip_comb t in is_const f &&
           fst(dest_const f) = "ring_product")) w in
      let r,s,f = (match snd(strip_comb prod) with
                     [r;s;f] -> r,s,f | _ -> failwith "prod") in
      let x = genvar(type_of prod) in
      let pr = mk_abs(x,subst [x,prod] w) in
      MP_TAC(ISPECL [r; pr; f; s] RING_PRODUCT_CLOSED)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; field_of_fractions; FIELD_NONTRIVIAL;
      DEDEKIND_VALUATION_1; FIELD_MUL_EQ_0; DEDEKIND_VALUATION_MUL;
      RING_UNIT_IN_CARRIER; FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT;
      RING_OF_INTEGERS; NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION;
      NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT; FIELD_UNIT]]);;

let FINITE_IDELIC_NORM_MUL = prove
 (`!k:A ring l:B ring h a b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        a IN ring_carrier(finite_adele_ring (ring_of_integers l)) /\
        b IN ring_carrier(finite_adele_ring (ring_of_integers l))
        ==> finite_idelic_norm (k,l) h
             (ring_mul (finite_adele_ring (ring_of_integers l)) a b) =
            ring_mul (finite_adele_ring (ring_of_integers k))
             (finite_idelic_norm (k,l) h a) (finite_idelic_norm (k,l) h b)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_PRODUCT_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER; RING_PRODUCT_EQ;
    RING_OF_INTEGERS; ALGEBRA_NORM_MUL; NUMBER_FIELD_ADIC_COMPLETION_EXTENSION;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let GROUP_HOMOMORPHISM_IDELIC_NORM = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> group_homomorphism
             (unit_group(adele_ring l),unit_group(adele_ring k))
             (idelic_norm (k,l) h)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING; idelic_norm;
    PROD_RING; RING_UNIT_IN_CARRIER; FINITE_IDELIC_NORM_UNIT;
    FINITE_IDELIC_NORM_MUL; INFINITE_IDELIC_NORM]);;

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM_LEMMA_CRUX = prove
 (`!k l (h:A->B) n g tk tl r (j:C->A) m s (j':D->B) i.
        topological_ring k tk /\ topological_ring l tl /\
        ring_monomorphism(k,l) h /\ field k /\ field l /\
        free_basis (k,l) h n g /\
        ring_monomorphism(r,k) j /\ ring_homomorphism(s,l) j' /\
        open_in tl (IMAGE j' (ring_carrier s)) /\
        (!y. y IN IMAGE j' (ring_carrier s)
             ==> basis_coordinates (k,l) h n g y i IN
                 IMAGE j (ring_carrier r)) /\
        ring_ideal r m /\ ~(m = {ring_0 r}) /\
        (!v y. open_in tk v /\ y IN v
               ==> ?N. !z. z IN ring_carrier k /\
                           ring_sub k y z IN IMAGE j (ideal_pow r m N)
                           ==> z IN v)
        ==> continuous_map (tl,tk) (\x. basis_coordinates (k,l) h n g x i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace tl = ring_carrier(l:B ring) /\
    topspace tk = ring_carrier(k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(r,k) (j:C->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[continuous_map] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x0:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`v:A->bool`; `basis_coordinates (k,l) (h:A->B) n g x0 i`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `?t:C. t IN m /\ ~(t = ring_0 r)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C) IN ring_carrier r /\ (j:C->A) t IN ring_carrier k /\
    ~(j t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier(k:A ring) /\ ~(a = ring_0 k) /\
        !w. w IN ring_carrier r
            ==> ring_mul k a ((j:C->A) w) IN IMAGE j (ideal_pow r m N)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(j:C->A) (ring_pow r t N)` THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(r,k) (j:C->A)`); INTEGRAL_DOMAIN_POW_EQ_0;
        FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_POW; FUN_IN_IMAGE;
        IN_RING_IDEAL_RMUL; RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((h:A->B) a)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `{x | x IN ring_carrier l /\
         ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x) IN
         IMAGE (j':D->B) (ring_carrier s)}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x. ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)`;
      `tl:B topology`; `tl:B topology`;
      `IMAGE (j':D->B) (ring_carrier s)`]
     OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_RING_MUL; CONTINUOUS_MAP_CONST; RING_INV;
      CONTINUOUS_MAP_RING_SUB; CONTINUOUS_MAP_ID];
    ASM_SMT_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_INV; IN_IMAGE;
      RING_HOMOMORPHISM_0; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y = ring_mul l (ring_inv l ((h:A->B) a)) (ring_sub l x0 x)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER] THEN
  SUBGOAL_THEN `x0 = ring_add l (ring_mul l ((h:A->B) a) y) x`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID; RING_INV;
                 RING_SUB; RING_RULE `ring_add r (ring_sub r x y) y = x:B`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_LMUL; RING_MUL;
    BASIS_COORDINATES_IN_CARRIER; RING_RULE `ring_sub r (ring_add r x y) y =
    x:A`] THEN
  ASM_SMT_TAC[IN_IMAGE]);;

let CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM_LEMMA_COORD = prove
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool) /\ IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "P" THENL
     [ASM_SMT_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `fraction_ring(adic_completion_ring (s:B ring) Q)`;
    `adic_completion_field_hom (r:A ring,s:B ring) g P Q`]
   DEDEKIND_ADIC_COMPLETION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[adic_completion_field_hom] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_MAXIMAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:adic_number`,`:A`; `:adic_number_b`,`:B`;
    `:num->A->bool`,`:C`; `:num->B->bool`,`:D`]
      CONTINUOUS_MAP_ADIC_COMPLETION_ALGEBRA_NORM_LEMMA_CRUX) THEN
  MAP_EVERY EXISTS_TAC
   [`adic_completion_ring (r:A ring) P`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
       {a | ring_regular (adic_completion_ring r P) a}`;
    `ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
    `adic_completion_ring (s:B ring) Q`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
       {a | ring_regular (adic_completion_ring s Q) a}`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:num->B->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring_hom (s:B ring) Q (g:A->B)`;
      `adic_completion_field_hom (r:A ring,s:B ring) g P Q`;
      `ring_fractionate (adic_completion_ring r (P:A->bool))
        {a | ring_regular (adic_completion_ring r P) a}`;
      `ring_fractionate (adic_completion_ring s (Q:B->bool))
        {a | ring_regular (adic_completion_ring s Q) a}`;
      `adic_completion_ring (r:A ring) P`;
      `adic_completion_ring (s:B ring) Q`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `fraction_ring(adic_completion_ring (s:B ring) Q)`;
      `n:num`; `b:num->num->B->bool`; `y:num->B->bool`; `i:num`]
     BASIS_COORDINATES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; FUN_IN_IMAGE;
      BASIS_COORDINATES_IN_CARRIER];
    ASM_SMT_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD; LE_REFL]]);;

let IDELIC_NORM_ADELE_MAP = prove
 (`!k:A ring l:B ring h x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier l
        ==> idelic_norm (k,l) h (adele_map l x) =
            adele_map k (algebra_norm (k,l) h x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idelic_norm; adele_map; PAIR_EQ] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[infinite_idelic_norm; infinite_adele_map;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g))
               (\s:B->complex. s x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[ring_homomorphism_extensions;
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
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_RING_PRODUCT THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `complex_embeddings(l:B ring)` THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SUBSET;
      ring_homomorphism_extensions; complex_embeddings; IN_ELIM_THM];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers k) p /\
      ~(p = {ring_0(ring_of_integers (k:A ring))})` THENL
     [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `x:B`]
        NUMBER_FIELD_TRACE_NORM_COMPLETIONS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[finite_idelic_norm; finite_adele_map; RESTRICTION;
                      IN_ELIM_THM]]]);;

let FINITE_IDELIC_NORM_VALUATION = prove
 (`!k:A ring l:B ring h a p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers l)) a /\
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> finite_adele_valuation (ring_of_integers k) p
             (finite_idelic_norm (k,l) h a) =
            isum {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
                 (\P. &(residue_degree (ring_of_integers k,ring_of_integers l)
                         h P) *
                      finite_adele_valuation (ring_of_integers l) P a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ~(P = {ring_0(ring_of_integers l)}) /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))
             ((a:finite_adele_b) P) /\
            a P IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers l) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[RING_UNIT_IN_CARRIER] THEN
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers l))
       (a:finite_adele_b)` THEN
    ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
      IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_adele_valuation; finite_idelic_norm; RESTRICTION;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
    DEDEKIND_RING_OF_INTEGERS; DEDEKIND_VALUATION_RING_PRODUCT;
    NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT; field_of_fractions; FIELD_UNIT;
    ISUM_EQ; NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* Ideles that are local norms.                                              *)
(* An idele u of k is the idelic norm of an idele of l                       *)
(* (IDELIC_NORM_LOCAL_NORMS) if, at each nonzero prime p, u_p is a local     *)
(* norm N_{L_P/K_p}(y) for one P | p, and u_g > 0 at each real embedding g   *)
(* of k whose extensions to l are all complex. This is the componentwise     *)
(* statement, not the Hasse norm theorem.                                    *)
(*                                                                           *)
(* At the finite places (FINITE_IDELIC_NORM_LOCAL_NORMS), take y at the      *)
(* chosen prime over each p and 1 at the other primes. This is an idele: at  *)
(* almost all p, u_p is an integral unit, so v_P(y) = 0 by                   *)
(* NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION (section 4). Its norm is u,   *)
(* because the other local norms are 1.                                      *)
(*                                                                           *)
(* At the infinite places (INFINITE_IDELIC_NORM_LOCAL_NORMS), choose for     *)
(* each embedding g of k an extension to l (sel g in the proof). When g is   *)
(* real and has a real extension, the chosen one is real. When g is not      *)
(* real, the extension chosen for the conjugate of g is the conjugate of the *)
(* one for g, through a choice of one embedding in each conjugate pair. Put  *)
(* u_g at the chosen extension, or, when g is real with only complex         *)
(* extensions, the real square root of u_g at it and at its conjugate, and 1 *)
(* elsewhere. This satisfies the conjugation condition of the infinite       *)
(* adeles, and its norm at g is u_g.                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h a.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (finite_adele_ring (ring_of_integers k)) a /\
        (!p. prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0(ring_of_integers k)})
             ==> ?P y. prime_ideal (ring_of_integers l) P /\
                       IMAGE h p SUBSET P /\
                       y IN ring_carrier
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) P)) /\
                       algebra_norm
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p),
                         fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) y =
                       a p)
        ==> ?b. ring_unit (finite_adele_ring (ring_of_integers l)) b /\
                finite_idelic_norm (k,l) h b = a`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Q:(A->bool)->(B->bool)`
     (X_CHOOSE_THEN `y:(A->bool)->adic_number_b` (LABEL_TAC "loc")) o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))))) THEN
  ABBREV_TAC
   `c = \P:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}` THEN
  EXISTS_TAC
   `RESTRICTION {P | prime_ideal (ring_of_integers l) P /\
                     ~(P = {ring_0(ring_of_integers l)})}
     (\P. if P = (Q:(A->bool)->(B->bool)) ((c:(B->bool)->(A->bool)) P)
          then (y:(A->bool)->adic_number_b) (c P)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers l) P)))` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0(ring_of_integers l)})
        ==> prime_ideal (ring_of_integers k) ((c:(B->bool)->(A->bool)) P) /\
            ~(c P = {ring_0(ring_of_integers k)}) /\
            IMAGE (h:A->B) (c P) SUBSET P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_CONTRACTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             ((a:finite_adele) p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> prime_ideal (ring_of_integers l)
             ((Q:(A->bool)->(B->bool)) p) /\
            ~(Q p = {ring_0(ring_of_integers l)}) /\
            (c:(B->bool)->(A->bool)) (Q p) = p /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) (Q p)))
             ((y:(A->bool)->adic_number_b) p)` ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "loc" (fun th -> LABEL_TAC "loc" th THEN
      MP_TAC(SPEC `p:A->bool` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(Q:(A->bool)->(B->bool)) p`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM; RESTRICTION] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
      ASM_SMT_TAC[RING_UNIT_1];
      FIRST_ASSUM(MP_TAC o ISPEC `Q:(A->bool)->(B->bool)` o
        MATCH_MP FINITE_IMAGE o last o CONJUNCTS o
        GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING]) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `P:B->bool` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        has_const "ring_unit" th)) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ALL_TAC;
        ASM_SMT_TAC[RING_UNIT_1; SUBRING_GENERATED]] THEN
      DISCH_TAC THEN EXISTS_TAC `(c:(B->bool)->(A->bool)) P` THEN
      ASM_SMT_TAC[FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT;
        DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
        field_of_fractions; FIELD_UNIT; RING_OF_INTEGERS;
        NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION;
        NUMBER_FIELD_ADIC_COMPLETION_DATA; INT_ENTIRE]];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `ring_unit (finite_adele_ring (ring_of_integers k))
         (a:finite_adele)` THEN
      ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
        EXTENSIONAL; IN_ELIM_THM]] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      has_const "ring_unit" th &&
      has_var "y" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_product
       (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))
       {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
       (\P. if P = (Q:(A->bool)->(B->bool)) p
            then algebra_norm
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                   fraction_ring(adic_completion_ring (ring_of_integers l)
                                   (Q p)))
                  (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h p (Q p))
                  ((y:(A->bool)->adic_number_b) p)
            else ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) p)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[RING_PRODUCT_DELTA; IN_ELIM_THM;
        ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ; ALGEBRA_NORM_1; RING_OF_INTEGERS;
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let INFINITE_IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (infinite_adele_ring k) z /\
        (!g. g IN real_embeddings k /\
             ring_homomorphism_extensions (k,l,complex_ring) (h,g) INTER
             real_embeddings l = {}
             ==> &0 < Re(z g))
        ==> ?w. ring_unit (infinite_adele_ring l) w /\
                infinite_idelic_norm (k,l) h w = z`,
  let has_var s th =
    can (find_term (fun t -> is_var t && fst(dest_var t) = s)) (concl th)
  and has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `cjk = \g:A->complex. RESTRICTION (ring_carrier k) (cnj o g)` THEN
  ABBREV_TAC `cjl = \f:B->complex. RESTRICTION (ring_carrier l) (cnj o f)` THEN
  ABBREV_TAC
   `E = \g:A->complex.
          ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g)` THEN
  ABBREV_TAC
   `res = \f:B->complex. RESTRICTION (ring_carrier k) (f o (h:A->B))` THEN
  SUBGOAL_THEN
   `!g. FINITE((E:(A->complex)->(B->complex)->bool) g) /\
        E g SUBSET complex_embeddings l`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> ~((E:(A->complex)->(B->complex)->bool) g = {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "E" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY THEN
    REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; NUMBER_FIELD_TOWER_LAW;
       NUMBER_FIELD_IMP_FIELD];
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f. f IN complex_embeddings l
         ==> (cjl:(B->complex)->(B->complex)) f IN complex_embeddings l /\
             cjl(cjl f) = f) /\
    (!g. g IN complex_embeddings k
         ==> (cjk:(A->complex)->(A->complex)) g IN complex_embeddings k /\
             cjk(cjk g) = g)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cjk"; "cjl"] THEN
    SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings l
        ==> (res:(B->complex)->(A->complex)) f IN complex_embeddings k`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->complex` THEN EXPAND_TAC "res" THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->complex) o (h:A->B)` THEN
    ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g f. g IN complex_embeddings k
          ==> (f IN (E:(A->complex)->(B->complex)->bool) g <=>
               f IN complex_embeddings l /\
               (res:(B->complex)->(A->complex)) f = g)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["E"; "res"] THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; FUN_EQ_THM;
      RESTRICTION; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings l
        ==> (res:(B->complex)->(A->complex))
             ((cjl:(B->complex)->(B->complex)) f) =
            (cjk:(A->complex)->(A->complex)) (res f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["res"; "cjk"; "cjl"] THEN
    ASM_SIMP_TAC[FUN_EQ_THM; RESTRICTION; o_THM; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t0:(A->complex)->(B->complex).
      !g. g IN complex_embeddings k
          ==> t0 g IN (E:(A->complex)->(B->complex)->bool) g /\
              (E g INTER real_embeddings l = {} \/
               t0 g IN real_embeddings l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:(A->complex)->(A->complex).
      !g. g IN complex_embeddings k
          ==> (rep g = g \/ rep g = (cjk:(A->complex)->(A->complex)) g) /\
              rep (cjk g) = rep g`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\g:A->complex. @s. s = g \/ s = (cjk:(A->complex)->(A->complex)) g` THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC SELECT_CONV THEN MESON_TAC[];
      AP_TERM_TAC THEN ABS_TAC THEN ASM_SIMP_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sel = \g:A->complex.
            if (rep:(A->complex)->(A->complex)) g = g
            then (t0:(A->complex)->(B->complex)) g
            else (cjl:(B->complex)->(B->complex))
                  (t0((cjk:(A->complex)->(A->complex)) g))` THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (sel:(A->complex)->(B->complex)) g IN
            (E:(A->complex)->(B->complex)->bool) g /\
            (~((cjk:(A->complex)->(A->complex)) g = g)
             ==> sel(cjk g) = (cjl:(B->complex)->(B->complex)) (sel g)) /\
            (cjk g = g ==> sel g = (t0:(A->complex)->(B->complex)) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s (a:B->complex) b.
      FINITE s /\ a IN s
      ==> cproduct s (\f. if f = a then b else Cx(&1)) = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `cproduct {a:B->complex} (\f. if f = a then b else Cx(&1))` THEN
    ASM_SMT_TAC[CPRODUCT_SUPERSET; CPRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN real_embeddings k <=>
         g IN complex_embeddings k /\
         (cjk:(A->complex)->(A->complex)) g = g) /\
    (!f. f IN real_embeddings l <=>
         f IN complex_embeddings l /\
         (cjl:(B->complex)->(B->complex)) f = f)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cjk"; "cjl"] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN ring_carrier(infinite_adele_ring k) /\
    !g. g IN complex_embeddings k ==> ~((z:(A->complex)->complex) g = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_INFINITE_ADELE_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (z:(A->complex)->complex) ((cjk:(A->complex)->(A->complex)) g) =
            cnj(z g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    EXPAND_TAC "cjk" THEN ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\f:B->complex.
        if ~((cjk:(A->complex)->(A->complex))
              ((res:(B->complex)->(A->complex)) f) = res f) \/
           (cjl:(B->complex)->(B->complex))
            ((sel:(A->complex)->(B->complex)) (res f)) = sel (res f)
        then (if f = sel (res f) then (z:(A->complex)->complex) (res f)
              else Cx(&1))
        else (if f = sel (res f) \/ f = cjl (sel (res f))
              then Cx(sqrt(Re(z (res f)))) else Cx(&1)))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
      IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    CONJ_TAC THEN ASM_SMT_TAC[RESTRICTION; CNJ_CX; CX_INJ;
      SQRT_POS_LT];
    SUBGOAL_THEN
     `(z:(A->complex)->complex) IN EXTENSIONAL (complex_embeddings k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
      ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT; IN];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_idelic_norm] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC
       `(z:(A->complex)->complex) IN EXTENSIONAL (complex_embeddings k)` THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),g) =
      (E:(A->complex)->(B->complex)->bool) g`
    SUBST1_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
      is_forall(concl th) &&
      has_var "sel" th &&
      has_var "t0" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct ((E:(A->complex)->(B->complex)->bool) g)
       (\f. if ~((cjk:(A->complex)->(A->complex)) g = g) \/
               (cjl:(B->complex)->(B->complex))
                ((sel:(A->complex)->(B->complex)) g) = sel g
            then (if f = sel g then (z:(A->complex)->complex) g else Cx(&1))
            else (if f = sel g \/ f = cjl (sel g)
                  then Cx(sqrt(Re(z g))) else Cx(&1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SMT_TAC[RESTRICTION];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `~((cjk:(A->complex)->(A->complex)) g = g) \/
      (cjl:(B->complex)->(B->complex)) ((sel:(A->complex)->(B->complex)) g) =
      sel g` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; NOT_CLAUSES] o
      check (fun th -> is_neg(concl th) && is_disj(rand(concl th)))) THEN
    TRANS_TAC EQ_TRANS
     `cproduct ((E:(A->complex)->(B->complex)->bool) g)
       (\f. (if f = (sel:(A->complex)->(B->complex)) g
             then Cx(sqrt(Re((z:(A->complex)->complex) g))) else Cx(&1)) *
            (if f = (cjl:(B->complex)->(B->complex)) (sel g)
             then Cx(sqrt(Re(z g))) else Cx(&1)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CPRODUCT_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_MUL] THEN
    ASM_SMT_TAC[CX_MUL; SQRT_POW_2; REAL_CNJ;
      REAL_EXISTS; RE_CX]]);;

let IDELIC_NORM_LOCAL_NORMS = prove
 (`!k:A ring l:B ring h u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (adele_ring k) u /\
        (!p. prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0(ring_of_integers k)})
             ==> ?P y. prime_ideal (ring_of_integers l) P /\
                       IMAGE h p SUBSET P /\
                       y IN ring_carrier
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers l) P)) /\
                       algebra_norm
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p),
                         fraction_ring
                          (adic_completion_ring (ring_of_integers l) P))
                        (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p P) y =
                       SND u p) /\
        (!g. g IN real_embeddings k /\
             ring_homomorphism_extensions (k,l,complex_ring) (h,g) INTER
             real_embeddings l = {}
             ==> &0 < Re(FST u g))
        ==> ?x. ring_unit (adele_ring l) x /\ idelic_norm (k,l) h x = u`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; adele_ring;
              RING_UNIT_PROD_RING; idelic_norm; PAIR_EQ] THEN
  ASM_SMT_TAC[INFINITE_IDELIC_NORM_LOCAL_NORMS;
    FINITE_IDELIC_NORM_LOCAL_NORMS]);;
