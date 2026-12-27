(* ========================================================================= *)
(* The idelic norm of a Galois extension of number fields is open at 1.      *)
(*                                                                           *)
(* Setting: number fields k and l and a Galois extension h:k->l. D3          *)
(* (IDELIC_NORM_OPEN_NEIGHBOURHOOD): the idelic norm is open at 1, from the  *)
(* local norms of higher units (ADIC_COMPLETION_NORM_HIGHER_UNITS, and       *)
(* ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS at the unramified primes), the      *)
(* finite box (FINITE_IDELIC_NORM_HIGHER_UNITS_BOX), d-th roots at the       *)
(* infinite places (INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD) and open boxes  *)
(* (IDELE_TOPOLOGY_BOX_OPEN). So the image of the idelic norm is open in the *)
(* ideles of k (IDELIC_NORM_IMAGE_OPEN).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 34 theorems of this file are kept.  *)

needs "FLT/heckechar.ml";;
needs "FLT/ideleclass_fundamental.ml";;
needs "FLT/first_inequality.ml";;
needs "FLT/idelic_reciprocity.ml";;
needs "FLT/sidele_cohomology.ml";;
needs "FLT/adele_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* General: the uniformizer idele at a nonzero prime P is a unit with        *)
(* infinite part 1 and valuation 1 at P, 0 at the other nonzero primes (the  *)
(* element of valuation 1 is DEDEKIND_VALUATION_UNIFORMIZER,                 *)
(* ANT/dedekind_valuation.ml; same statement as                              *)
(* NUMBER_FIELD_VALUATION_UNIFORMIZER, ANT/nf_valuation.ml).                 *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_VALUATION = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k) /\
            !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(uniformizer_idele k P)) =
                    if Q = P then &1 else &0`,
  MATCH_ACCEPT_TAC HCA_UNIFORMIZER_IDELE_VALUATION);;

(* ------------------------------------------------------------------------- *)
(* General: the uniformizer idele is a unit with infinite part 1.            *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_UNIT = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k)`,
  MESON_TAC[UNIFORMIZER_IDELE_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* General: multiplying an adele by a uniformizer idele keeps its            *)
(* infinite part.                                                            *)
(* ------------------------------------------------------------------------- *)

let UNIFORMIZER_IDELE_MUL_FST = prove
 (`!(k:A ring) P (x:adele).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier(adele_ring k)
        ==> FST(ring_mul (adele_ring k) (uniformizer_idele k P) x) = FST x`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; uniformizer_idele; adele_ring; PROD_RING;
    IN_CROSS; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Local norms of higher units (D3L, D3U).                        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_PRINCIPAL_UNITS = prove
 (`!r s (f:A->B) m n j u.
     ring_homomorphism(r,s) f /\ ring_ideal r m /\ ring_ideal s n /\
     IMAGE f m SUBSET n /\ u IN principal_units r m j
     ==> f u IN principal_units s n j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRINCIPAL_UNITS_IN_CARRIER) THEN
  UNDISCH_TAC `(u:A) IN principal_units r m j` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN
   `ring_sub s ((f:A->B) u) (ring_1 s) = f(ring_sub r u (ring_1 r))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `m:A->bool`;
                 `n:B->bool`; `j:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let ADIC_COMPLETION_RING_HOM_IDEAL_GENERATED_SUBSET = prove
 (`!r s (f:A->B) P Q.
     ring_homomorphism(r,s) f /\ ring_ideal r P /\ ring_ideal s Q /\
     IMAGE f P SUBSET Q
     ==> IMAGE (adic_completion_ring_hom s Q f)
          (ideal_generated (adic_completion_ring r P)
            (IMAGE (adic_completion_ring_map r P) P)) SUBSET
         ideal_generated (adic_completion_ring s Q)
          (IMAGE (adic_completion_ring_map s Q) Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
                 `adic_completion_ring (s:B ring) Q`;
                 `adic_completion_ring_hom s Q (f:A->B)`;
                 `IMAGE (adic_completion_ring_map r P) (P:A->bool)`]
          IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_IDEAL_IMP_SUBSET];
    MATCH_MP_TAC(SET_RULE
     `!s t u:C->bool. t SUBSET u ==> s SUBSET t ==> s SUBSET u`)] THEN
  ASM_SMT_TAC[IDEAL_GENERATED_MONO; RING_IDEAL_IMP_SUBSET; IN_IMAGE]);;

let ADIC_COMPLETION_NORM_HIGHER_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q n.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
    ==> ?c. !x. x IN higher_units_at (ring_of_integers k) p c
                ==> ?y. y IN higher_units_at (ring_of_integers l) Q n /\
                        algebra_norm
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p),
                          fraction_ring
                           (adic_completion_ring (ring_of_integers l) Q))
                         (adic_completion_field_hom
                           (ring_of_integers k,ring_of_integers l) h p Q)
                         y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(ring_of_integers(k:A ring)) /\
    dedekind_domain(ring_of_integers(l:B ring)) /\
    ~(p = {ring_0(ring_of_integers k)}) /\
    ~(Q = {ring_0(ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS;
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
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
  ANTS_TAC THENL [ASM_REWRITE_TAC[adic_completion_field_hom]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[field_of_fractions]) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `p:A->bool`; `Q:B->bool`]
    ADIC_COMPLETION_RING_HOM_IDEAL_GENERATED_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL];
    STRIP_TAC] THEN
  ABBREV_TAC
   `d = extension_degree
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),
           fraction_ring(adic_completion_ring (ring_of_integers l) Q))
          (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) (h:A->B) p Q)` THEN
  SUBGOAL_THEN `1 <= d` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; adic_completion_field_hom;
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS; MULT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `d:num`]
    NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e0:num` o MATCH_MP (MESON[]
   `!a r (m:C->bool) e. a = ideal_pow r m e ==> ?e0. a = ideal_pow r m e0`))
  THEN
  EXISTS_TAC `((n:num) + e0 + 1) + e0` THEN
  X_GEN_TAC `x:adic_number` THEN
  REWRITE_TAC[higher_units_at; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k:A ring) p`;
    `ideal_generated (adic_completion_ring (ring_of_integers k:A ring) p)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p)`;
    `d:num`; `e0:num`; `(n:num) + e0 + 1`; `w:num->A->bool`]
   PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_SIMP_TAC[ARITH_RULE `(e0:num) < n + e0 + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                ASSUME_TAC(MATCH_MP PRINCIPAL_UNITS_IN_CARRIER th))
     (SUBST_ALL_TAC o SYM))) THEN
  EXISTS_TAC
   `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
     (h:A->B) p Q
     (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
       (u:num->A->bool))` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `adic_completion_ring_hom (ring_of_integers l) Q (h:A->B)
                  (u:num->A->bool)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers l:B ring) Q`;
      `ideal_generated (adic_completion_ring (ring_of_integers l:B ring) Q)
        (IMAGE (adic_completion_ring_map (ring_of_integers l) Q) Q)`;
      `n:num`; `(n:num) + e0 + 1`] PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED;
      RING_HOMOMORPHISM_PRINCIPAL_UNITS];
    ALL_TAC] THEN
  ASM_SMT_TAC[ALGEBRA_TRACE_NORM_BASE; RING_HOMOMORPHISM_IN_CARRIER;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_POW; field_extension]);;

let HIGHER_UNITS_AT_0 = prove
 (`!(r:A ring) P.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> higher_units_at r P 0 =
         {y | ring_unit
               (subring_generated (fraction_ring(adic_completion_ring r P))
                 (IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                        (ring_carrier(adic_completion_ring r P))))
               y}`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; RING_MONOMORPHISM_UNITS_IMAGE;
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM; higher_units_at; PRINCIPAL_UNITS_0;
    UNIT_GROUP]);;

let ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q x.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
    group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I} /\
    x IN higher_units_at (ring_of_integers k) p 0
    ==> ?y. y IN higher_units_at (ring_of_integers l) Q 0 /\
            algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) Q))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p Q)
             y = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    HIGHER_UNITS_AT_0) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `Q:B->bool`]
    HIGHER_UNITS_AT_0) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; DEDEKIND_RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_SIMP_TAC[IN_ELIM_THM;
    NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM]);;


(* ------------------------------------------------------------------------- *)
(* Section 4. The finite box and the infinite part (D3b, D3a).               *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELIC_NORM_HIGHER_UNITS_BOX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (n:(B->bool)->num).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    FINITE {Q | prime_ideal (ring_of_integers l) Q /\
                ~(Q = {ring_0 l}) /\ ~(n Q = 0)}
    ==> ?c:(A->bool)->num.
          FINITE {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(c P = 0)} /\
          !a. ring_unit (finite_adele_ring (ring_of_integers k)) a /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> a P IN higher_units_at (ring_of_integers k) P (c P))
              ==> ?b. ring_unit (finite_adele_ring (ring_of_integers l)) b /\
                      (!Q. prime_ideal (ring_of_integers l) Q /\
                           ~(Q = {ring_0 l})
                           ==> b Q IN
                               higher_units_at (ring_of_integers l) Q
                                (n Q)) /\
                      finite_idelic_norm (k,l) h b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?Q0:(A->bool)->(B->bool).
      !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> prime_ideal (ring_of_integers l) (Q0 p) /\
              IMAGE (h:A->B) p SUBSET Q0 p`
  (X_CHOOSE_THEN `Q0:(A->bool)->(B->bool)` (LABEL_TAC "q0")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cl:(A->bool)->num.
      !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
          ==> !x. x IN higher_units_at (ring_of_integers k) p (cl p)
                  ==> ?y. y IN higher_units_at (ring_of_integers l)
                                ((Q0:(A->bool)->(B->bool)) p) (n(Q0 p)) /\
                          algebra_norm
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) p),
                            fraction_ring
                             (adic_completion_ring (ring_of_integers l)
                               (Q0 p)))
                           (adic_completion_field_hom
                             (ring_of_integers k,ring_of_integers l) (h:A->B)
                             p (Q0 p))
                           y = x`
  (X_CHOOSE_THEN `cl:(A->bool)->num` (LABEL_TAC "cl")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[ADIC_COMPLETION_NORM_HIGHER_UNITS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FINITE_RAMIFIED) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ~((Q0:(A->bool)->(B->bool)) p = {ring_0 l}) /\
            {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q0 p} =
            p`
  (LABEL_TAC "q0c") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  EXISTS_TAC
   `\p:A->bool. if unramified (ring_of_integers k,ring_of_integers l)
                     (h:A->B) p /\
                   (n:(B->bool)->num) ((Q0:(A->bool)->(B->bool)) p) = 0
                then 0 else (cl:(A->bool)->num) p` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p)}
      UNION
      IMAGE (\Q. {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
       {Q | prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            ~((n:(B->bool)->num) Q = 0)}` THEN
    ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `a:finite_adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ah")) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?y. y IN higher_units_at (ring_of_integers l)
                      ((Q0:(A->bool)->(B->bool)) p) (n(Q0 p)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l)
                                 (Q0 p)))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p (Q0 p))
                 y = a p`
  MP_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP; unramified;
     ADIC_COMPLETION_UNRAMIFIED_NORM_UNITS];
    DISCH_THEN(X_CHOOSE_THEN `y:(A->bool)->adic_number_b` (LABEL_TAC "y") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])]
  THEN
  ABBREV_TAC
   `cn = \Q:B->bool.
          {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN Q}` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
        ==> prime_ideal (ring_of_integers k) ((cn:(B->bool)->(A->bool)) Q) /\
            ~(cn Q = {ring_0 k}) /\ IMAGE (h:A->B) (cn Q) SUBSET Q`
  (LABEL_TAC "cn") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN EXPAND_TAC "cn" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {Q | prime_ideal (ring_of_integers l) Q /\
                     ~(Q = {ring_0(ring_of_integers l)})}
     (\Q. if Q = (Q0:(A->bool)->(B->bool)) ((cn:(B->bool)->(A->bool)) Q)
          then (y:(A->bool)->adic_number_b) (cn Q)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers l) Q)))` THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; RING_OF_INTEGERS; HIGHER_UNITS_AT_SUBGROUP;
     subgroup_of; UNIT_GROUP];
    DISCH_THEN(LABEL_TAC "bq")] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN ANTS_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`;
                     `(n:(B->bool)->num) Q`] HIGHER_UNITS_AT_SUBGROUP) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY] THEN GEN_REWRITE_TAC I [SUBSET] THEN
      X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      USE_THEN "bq" (MP_TAC o SPEC `Q:B->bool`) THEN ANTS_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `0:num`;
                     `(n:(B->bool)->num) Q`] HIGHER_UNITS_AT_ANTIMONO) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
        HIGHER_UNITS_AT_0) THEN
      ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `ring_unit (finite_adele_ring (ring_of_integers k)) (a:finite_adele)` THEN
    ASM_SIMP_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
      IN_ELIM_THM]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `~(p = {ring_0 k:A})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIMES_ABOVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "q0" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "y" (MP_TAC o SPEC `p:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product
     (fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p))
     {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
     (\P. if P = (Q0:(A->bool)->(B->bool)) p
          then algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l)
                                 (Q0 p)))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p (Q0 p))
                ((y:(A->bool)->adic_number_b) p)
          else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[RING_PRODUCT_DELTA; IN_ELIM_THM;
      ALGEBRA_TRACE_NORM_IN_CARRIER]] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[ALGEBRA_NORM_1;
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD_RT2 = prove
 (`!(d:num) z. &0 < Re z
               ==> cnj(cexp(clog z / Cx(&d))) = cexp(clog(cnj z) / Cx(&d))`,
  ASM_SMT_TAC[CNJ_CEXP; CNJ_DIV; CNJ_CX; CNJ_CLOG]);;

let INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD_RTC = prove
 (`!d:num. (\z. cexp(clog z / Cx(&d))) continuous_on {z | &0 < Re z}`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\z. cexp(clog z / Cx(&(d:num)))) = cexp o (\z. clog z * inv(Cx(&d)))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; complex_div]; ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_ON_COMPOSE; CONTINUOUS_ON_CEXP; CONTINUOUS_ON_COMPLEX_RMUL;
    CONTINUOUS_ON_CLOG]);;

let INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD = prove
 (`!(l:B ring) (d:num) (v:((B->complex)->complex)->bool).
    number_field l /\ open_in (infinite_idele_topology l) v /\
    ring_1(infinite_adele_ring l) IN v
    ==> ?u. open_in (infinite_adele_topology l) u /\
            ring_1(infinite_adele_ring l) IN u /\
            !y. y IN u
                ==> y IN ring_carrier(infinite_adele_ring l) /\
                    (!G. G IN complex_embeddings l ==> &0 < Re(y G)) /\
                    RESTRICTION (complex_embeddings l)
                     (\G. cexp(clog(y G) / Cx(&d))) IN v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:(B->complex)->complex.
      y IN ring_carrier(infinite_adele_ring l) /\
      (!G. G IN complex_embeddings l ==> &0 < Re(y G))
      ==> RESTRICTION (complex_embeddings l) (\G. cexp(clog(y G) / Cx(&d)))
          IN ring_carrier(infinite_adele_ring l)`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
      IN_UNIV; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ;
      INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD_RT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (infinite_adele_topology l)
     {y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)} =
      ring_carrier(infinite_adele_ring l) INTER
      cartesian_product (complex_embeddings l) (\G. {z | &0 < Re z})`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER; IN_CARTESIAN_PRODUCT;
                  INFINITE_ADELE_RING; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[infinite_adele_topology] THEN
    MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
    REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN; TOPSPACE_EUCLIDEAN] THEN
    DISJ2_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_COMPLEX_EMBEDDINGS; GSYM OPEN_IN;
      GSYM real_gt; OPEN_HALFSPACE_RE_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (subtopology (infinite_adele_topology l)
       {y:(B->complex)->complex | y IN ring_carrier(infinite_adele_ring l) /\
                     !G. G IN complex_embeddings l ==> &0 < Re(y G)},
      infinite_idele_topology l)
     (\y. RESTRICTION (complex_embeddings l) (\G. cexp(clog(y G) / Cx(&d))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_idele_topology; CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET;
      FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
      TOPSPACE_INFINITE_ADELE_TOPOLOGY; IN_ELIM_THM;
      RING_UNIT_INFINITE_ADELE_RING] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RESTRICTION; CEXP_NZ]] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
     [infinite_adele_topology] THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
        IN_ELIM_THM]] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `G:B->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `(\x:(B->complex)->complex. cexp(clog(x G) / Cx(&d))) =
      (\z. cexp(clog z / Cx(&d))) o (\x. x G)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclidean {z:complex | &0 < Re z}` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_EUCLIDEAN;
      INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD_RTC; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
      CONTINUOUS_MAP_FROM_SUBTOPOLOGY; infinite_adele_topology;
      CONTINUOUS_MAP_PRODUCT_PROJECTION; SUBSET; FORALL_IN_IMAGE;
      TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_CONTINUOUS_MAP_PREIMAGE o
    C CONJ (ASSUME `open_in (infinite_idele_topology (l:B ring))
                     (v:((B->complex)->complex)->bool)`)) THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN ASSUME_TAC th) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_TRANS_FULL];
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                TOPSPACE_INFINITE_ADELE_TOPOLOGY] THEN
    SUBGOAL_THEN
     `RESTRICTION (complex_embeddings l)
       (\G. cexp(clog(ring_1(infinite_adele_ring l) G) / Cx(&d))) =
      ring_1(infinite_adele_ring (l:B ring))`
    SUBST1_TAC THENL
     [SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION; RESTRICTION; CLOG_1;
        complex_div; COMPLEX_MUL_LZERO; CEXP_0];
      ASM_REWRITE_TAC[RING_1]] THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; RE_CX; REAL_LT_01];
    ASM_SMT_TAC[TOPSPACE_SUBTOPOLOGY]]);;

let INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD_RT1 = prove
 (`!(d:num) z. ~(d = 0) /\ ~(z = Cx(&0))
               ==> cexp(clog z / Cx(&d)) pow d = z`,
  ASM_SMT_TAC[CEXP_N; COMPLEX_DIV_LMUL; CX_INJ; CEXP_CLOG]);;

let INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:((B->complex)->complex)->bool).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    open_in (infinite_idele_topology l) v /\
    ring_1(infinite_adele_ring l) IN v
    ==> ?w. open_in (infinite_idele_topology k) w /\
            ring_1(infinite_adele_ring k) IN w /\
            w SUBSET IMAGE (infinite_idelic_norm (k,l) h) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. ~(d = 0) /\
        !f. f IN complex_embeddings (k:A ring)
            ==> ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f)
                HAS_SIZE d`
  (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hs")))
  THENL
   [EXISTS_TAC `separable_degree(k:A ring,l:B ring) (h:A->B)` THEN
    SUBGOAL_THEN
     `!f. f IN complex_embeddings (k:A ring)
          ==> ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f)
              HAS_SIZE separable_degree(k,l) h /\
              ~(ring_homomorphism_extensions (k,l,complex_ring) (h,f) = {})`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      ASM_SMT_TAC[HAS_SIZE_SEPARABLE_DEGREE; RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY;
        FINITE_IMP_ALGEBRAIC_EXTENSION; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
          NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NONEMPTY; HAS_SIZE_0];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL INFINITE_IDELE_ROOT_OPEN_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((B->complex)->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uy"))))
  THEN
  EXISTS_TAC
   `{x | x IN topspace(infinite_idele_topology k) /\
         infinite_adele_transport (k,l) (h:A->B) x IN u}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; infinite_idele_topology;
      CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT];
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY; RING_UNIT_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; TOPSPACE_INFINITE_IDELE_TOPOLOGY;
              IN_IMAGE] THEN
  X_GEN_TAC `x:(A->complex)->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `EXTENSIONAL (complex_embeddings (k:A ring)) (x:(A->complex)->complex) /\
    !f. f IN complex_embeddings k ==> ~(x f = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (infinite_adele_ring (k:A ring))
                  (x:(A->complex)->complex)` THEN
    SIMP_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
             IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  USE_THEN "uy" (MP_TAC o SPEC
   `infinite_adele_transport (k,l) (h:A->B) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (complex_embeddings l)
     (\G. cexp(clog(infinite_adele_transport (k,l) (h:A->B) x G) /
               Cx(&d)))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[infinite_idelic_norm; RESTRICTION_UNIQUE] THEN
  X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
  USE_THEN "hs" (MP_TAC o C MP
   (ASSUME `(f:A->complex) IN complex_embeddings (k:A ring)`) o
   SPEC `f:A->complex`) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `cproduct (ring_homomorphism_extensions (k,l,complex_ring) ((h:A->B),f))
             (\G. cexp(clog((x:(A->complex)->complex) f) / Cx(&d)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `G:B->complex` THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(G:B->complex) IN complex_embeddings l /\
      RESTRICTION (ring_carrier k) (G o (h:A->B)) = f`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM];
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
        REWRITE_TAC[RESTRICTION; o_THM] THEN COND_CASES_TAC THENL
         [ASM_SIMP_TAC[];
          UNDISCH_TAC `(f:A->complex) IN complex_embeddings k` THEN
          ASM_SIMP_TAC[complex_embeddings; EXTENSIONAL; IN_ELIM_THM]]];
      ASM_REWRITE_TAC[RESTRICTION; infinite_adele_transport]];
    ASM_SMT_TAC[CPRODUCT_CONST; INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD_RT1]]);;


(* ------------------------------------------------------------------------- *)
(* Section 5. Boxes are open; the idelic norm is open at 1 (D3c, D3).        *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_HIGHER_UNITS_AT = prove
 (`!(r:A ring) P n.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
     ==> open_in
          (subtopology (adic_completion_field_topology r P)
            {x | ring_unit (fraction_ring(adic_completion_ring r P)) x})
          (higher_units_at r P n)`,
  MATCH_ACCEPT_TAC
  ADIC_COMPLETION_LOCALLY_CONSTANT_UNITS_INVARIANT_ADIC_HIGHER_UNITS_OPEN_IN_UNITS);;

let IDELE_TOPOLOGY_BOX_OPEN = prove
 (`!(k:A ring) (w:((A->complex)->complex)->bool) (n:(A->bool)->num).
    number_field k /\ open_in (infinite_idele_topology k) w /\
    FINITE {P | prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k}) /\ ~(n P = 0)}
    ==> open_in (idele_topology k)
         {x | x IN group_carrier(unit_group(adele_ring k)) /\
              FST x IN w /\
              !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                  ==> SND x P IN higher_units_at (ring_of_integers k) P
                                  (n P)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN (w:((A->complex)->complex)->bool)
        ==> ring_unit (infinite_adele_ring k) a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; infinite_idele_topology; TOPSPACE_SUBTOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!t. s = t /\ open_in top t ==> open_in (top:C topology) s`) THEN
  EXISTS_TAC
   `(w:((A->complex)->complex)->bool) CROSS
    cartesian_product
     {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
     (\P. higher_units_at (ring_of_integers k) P ((n:(A->bool)->num) P))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_CARTESIAN_PRODUCT;
      UNIT_GROUP; adele_ring;
                RING_UNIT_PROD_RING] THEN
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`; `b:finite_adele`] THEN
    ASM_CASES_TAC `(a:(A->complex)->complex) IN w` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> (x <=> y)) ==> (x /\ q <=> y /\ q)`) THEN
    DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
      IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> ((e /\ p) /\ q <=> e)`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                     `(n:(A->bool)->num) P`] HIGHER_UNITS_AT_SUBGROUP) THEN
      ASM_SIMP_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
      ASM_SIMP_TAC[HIGHER_UNITS_AT_0; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[idele_topology; OPEN_IN_CROSS] THEN
  REPEAT DISJ2_TAC THEN ASM_REWRITE_TAC[finite_idele_topology] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_HIGHER_UNITS_AT];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    ASM_SMT_TAC[HIGHER_UNITS_AT_0]]);;

let IDELIC_NORM_OPEN_NEIGHBOURHOOD = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
   (v:adele_b->bool).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    open_in (idele_topology l) v /\ ring_1(adele_ring l) IN v
    ==> ?u. open_in (idele_topology k) u /\ ring_1(adele_ring k) IN u /\
            u SUBSET IMAGE (idelic_norm (k,l) h) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `v:adele_b->bool`] IDELE_TOPOLOGY_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wl:((B->complex)->complex)->bool`
   (X_CHOOSE_THEN `nl:(B->bool)->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nb")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `wl:((B->complex)->complex)->bool`]
   INFINITE_IDELIC_NORM_OPEN_NEIGHBOURHOOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wk:((A->complex)->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nl:(B->bool)->num`]
    FINITE_IDELIC_NORM_HIGHER_UNITS_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(A->bool)->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cb"))) THEN
  EXISTS_TAC
   `{x | x IN group_carrier(unit_group(adele_ring (k:A ring))) /\
         FST x IN (wk:((A->complex)->complex)->bool) /\
         !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND x P IN higher_units_at (ring_of_integers k) P
                             ((c:(A->bool)->num) P)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_TOPOLOGY_BOX_OPEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; adele_ring; PROD_RING;
                RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    ASM_REWRITE_TAC[FINITE_ADELE_RING] THEN
    ASM_SMT_TAC[RESTRICTION; RING_OF_INTEGERS; HIGHER_UNITS_AT_SUBGROUP;
      subgroup_of; UNIT_GROUP];
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x1:(A->complex)->complex`; `x2:finite_adele`] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `(wk:((A->complex)->complex)->bool) SUBSET
      IMAGE (infinite_idelic_norm (k,l) (h:A->B)) wl` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `x1:(A->complex)->complex`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(B->complex)->complex` STRIP_ASSUME_TAC) THEN
    USE_THEN "cb" (MP_TAC o SPEC `x2:finite_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:finite_adele_b` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_unit (infinite_adele_ring l) (z:(B->complex)->complex)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`infinite_idele_topology (l:B ring)`;
                     `wl:((B->complex)->complex)->bool`] OPEN_IN_SUBSET) THEN
      ASM_REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; SUBSET;
                      IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_PAIR_THM; idelic_norm; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC
     [`z:(B->complex)->complex`; `b:finite_adele_b`] THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING]]);;

(* For a Galois extension l/k of number fields the image of the idelic norm  *)
(* is open in the ideles of k: it is a subgroup containing an open           *)
(* neighbourhood of 1 (IDELIC_NORM_OPEN_NEIGHBOURHOOD,                       *)
(* OPEN_IN_SUBGROUP_NEIGHBOURHOOD).                                          *)
let IDELIC_NORM_IMAGE_OPEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> open_in (idele_topology k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `topspace(idele_topology(l:B ring))`]
    IDELIC_NORM_OPEN_NEIGHBOURHOOD) THEN
  ASM_SIMP_TAC[OPEN_IN_TOPSPACE; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               RING_UNIT_1] THEN
  ASM_SMT_TAC[OPEN_IN_SUBGROUP_NEIGHBOURHOOD; TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP;
    SUBGROUP_OF_HOMOMORPHIC_IMAGE; GROUP_HOMOMORPHISM_IDELIC_NORM;
    CARRIER_SUBGROUP_OF]);;
