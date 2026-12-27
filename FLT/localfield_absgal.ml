(* ========================================================================= *)
(* Local fields: towers of completions. The completed fields are functorial  *)
(* in the Dedekind extension: completion of a monomorphism is a monomorphism *)
(* (DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM), it induces a            *)
(* monomorphism of the completed fields                                      *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP), these maps compose in towers        *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE), and they commute with the   *)
(* embeddings of the fraction fields                                         *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING).                           *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 15 theorems of this file are kept.   *)

needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "FLT/localfield_galois.ml";;
needs "FLT/infgalois.ml";;
needs "ANT/valuation_residue.ml";;

(* ------------------------------------------------------------------------- *)
(* Towers of completions. For a monomorphism g : r -> s of Dedekind domains  *)
(* and a nonzero prime Q of s with nonzero contraction P, both primes are    *)
(* maximal and g maps P into Q (DEDEKIND_PRIME_IDEAL_CONTRACTION), and       *)
(* adic_completion_ring_hom s Q g is a monomorphism O_P -> O_Q, since every  *)
(* nonzero element of O_P is the image of a power of a uniformizer times a   *)
(* unit. So the induced map of fraction fields K_P -> L_Q is a monomorphism  *)
(* extending it, with K_P and L_Q fraction fields of O_P and O_Q             *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP). For r -> s -> t these maps compose  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE), and for fraction fields k0  *)
(* of r and k1 of s with a homomorphism k0 -> k1 extending g, the embeddings *)
(* k0 -> K_P and k1 -> L_Q commute with it and the induced map               *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING).                           *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_PRIME_IDEAL_CONTRACTION = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r})
        ==> ring_homomorphism(r,s) g /\
            prime_ideal r P /\ ring_ideal r P /\ ring_ideal s Q /\
            maximal_ideal r P /\ maximal_ideal s Q /\ IMAGE g P SUBSET Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL;
    PRIME_IDEAL_HOMOMORPHIC_PREIMAGE] THEN
  SET_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r})
        ==> ring_monomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gi")) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DEDEKIND_UNIFORMIZER_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `p:A`]
    ADIC_COMPLETION_UNIFORMIZER_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN];
    DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier r /\ ~(p = ring_0 r) /\
    (g:A->B) p IN ring_carrier s /\ ~(g p = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(p:A) IN P` THEN EXPAND_TAC "P" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_TAC] THEN
    ASM_SMT_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  ASM_SMT_TAC[RING_UNIT_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING;
    RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    RING_HOMOMORPHISM_MUL; RING_POW; RING_UNIT_IN_CARRIER; INTEGRAL_DOMAIN_MUL_EQ_0;
    RING_HOMOMORPHISM_POW; RING_MONOMORPHISM_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
    DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_UNIT_HOMOMORPHIC_IMAGE]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP = prove
 (`!r s (g:A->B) Q P k l h.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        k = fraction_ring(adic_completion_ring r P) /\
        l = fraction_ring(adic_completion_ring s Q) /\
        h = fraction_field_map (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) l
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} o
              adic_completion_ring_hom s Q g)
        ==> field_of_fractions (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) /\
            field_of_fractions (adic_completion_ring s Q,l)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a}) /\
            ring_monomorphism(k,l) h /\
            !x. x IN ring_carrier(adic_completion_ring r P)
                ==> h(ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a} x) =
                    ring_fractionate (adic_completion_ring s Q)
                     {a | ring_regular (adic_completion_ring s Q) a}
                     (adic_completion_ring_hom s Q g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && not(name_of(lhs(concl th)) = "P")))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
    DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a} o
     adic_completion_ring_hom s Q (g:A->B)`] FRACTION_FIELD_MAP) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `adic_completion_ring s (Q:B->bool)` THEN
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE = prove
 (`!r s t (g:A->B) (f:B->C) P Q R kp lq mr jp jq jr.
        dedekind_domain r /\ dedekind_domain s /\ dedekind_domain t /\
        ring_monomorphism(r,s) g /\ ring_monomorphism(s,t) f /\
        prime_ideal t R /\ ~(R = {ring_0 t}) /\
        Q = {y | y IN ring_carrier s /\ f y IN R} /\ ~(Q = {ring_0 s}) /\
        P = {y | y IN ring_carrier r /\ g y IN Q} /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        lq = fraction_ring(adic_completion_ring s Q) /\
        mr = fraction_ring(adic_completion_ring t R) /\
        jp = ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a} /\
        jq = ring_fractionate (adic_completion_ring s Q)
              {a | ring_regular (adic_completion_ring s Q) a} /\
        jr = ring_fractionate (adic_completion_ring t R)
              {a | ring_regular (adic_completion_ring t R) a}
        ==> !x. x IN ring_carrier kp
                ==> fraction_field_map (adic_completion_ring r P,kp) jp mr
                     (jr o adic_completion_ring_hom t R (f o g)) x =
                    fraction_field_map (adic_completion_ring s Q,lq) jq mr
                     (jr o adic_completion_ring_hom t R f)
                     (fraction_field_map (adic_completion_ring r P,kp) jp lq
                       (jq o adic_completion_ring_hom s Q g) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) &&
    not(mem (name_of(lhs(concl th))) ["P"; "Q"])))) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,t) ((f:B->C) o (g:A->B)) /\
    {y | y IN ring_carrier r /\ (f o g) y IN R} = P`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fgP")) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_COMPOSE];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (ASSUME `ring_monomorphism(r,s) (g:A->B)`))) THEN
    EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC[o_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `f:B->C`; `R:C->bool`; `Q:B->bool`]
    DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(REWRITE_RULE
     [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] th) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_MAP;
    ISPECL [`s:B ring`; `t:C ring`; `f:B->C`; `R:C->bool`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_MAP;
    ISPECL [`r:A ring`; `t:C ring`; `(f:B->C) o (g:A->B)`; `R:C->bool`;
            `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD_MAP] THEN
  REMOVE_THEN "fgP" (K ALL_TAC) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o CONJUNCT1) THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(RAND_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring t (R:C->bool))`] THEN
  ASM_SIMP_TAC[ETA_AX; o_THM; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    ADIC_COMPLETION_RING_HOM_COMPOSE]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING = prove
 (`!r s (g:A->B) Q P k0 (i0:A->C) k1 (i1:B->D) gt.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {y | y IN ring_carrier r /\ g y IN Q} /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k0) i0 /\ field_of_fractions (s,k1) i1 /\
        ring_homomorphism(k0,k1) gt /\
        (!a. a IN ring_carrier r ==> gt(i0 a) = i1(g a))
        ==> !x. x IN ring_carrier k0
                ==> fraction_field_map (s,k1) i1
                     (fraction_ring(adic_completion_ring s Q))
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o
                      adic_completion_ring_map s Q) (gt x) =
                    fraction_field_map
                     (adic_completion_ring r P,
                      fraction_ring(adic_completion_ring r P))
                     (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (fraction_ring(adic_completion_ring s Q))
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o
                      adic_completion_ring_hom s Q g)
                     (fraction_field_map (r,k0) i0
                       (fraction_ring(adic_completion_ring r P))
                       (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a} o
                        adic_completion_ring_map r P) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL DEDEKIND_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k0:C ring`; `i0:A->C`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPECL [`s:B ring`; `k1:D ring`; `i1:B->D`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
     `ring_monomorphism(r,adic_completion_ring r P)
                       (adic_completion_ring_map r (P:A->bool))`))) THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (ASSUME `ring_homomorphism(r,s) (g:A->B)`)) THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(BINOP_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `r:A ring` FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`i0:A->C`; `fraction_ring(adic_completion_ring s (Q:B->bool))`] THEN
  ASM_REWRITE_TAC[ETA_AX; o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;
