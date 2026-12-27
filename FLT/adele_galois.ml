(* ========================================================================= *)
(* The Galois action on the finite adeles. A ring isomorphism f : r -> s of  *)
(* Dedekind domains maps the nonzero primes P of r bijectively onto those of *)
(* s, P to f(P), with P the preimage of f(P)                                 *)
(* (RING_ISOMORPHISM_NONZERO_PRIME_IDEALS). For Q = f(P) the completion of f *)
(* is an isomorphism O_P -> O_Q (ADIC_COMPLETION_RING_ISOMORPHISM), and the  *)
(* induced map of completed fields, adic_completion_field_hom (r,s) f P Q of *)
(* FLT/adele_basechange.ml, is an isomorphism K_P -> K_Q taking O_P onto     *)
(* O_Q (ADIC_COMPLETION_FIELD_ISOMORPHISM). It depends only on the values of *)
(* f on r (ADIC_COMPLETION_FIELD_HOM_EQ), is the identity for f = I          *)
(* (ADIC_COMPLETION_FIELD_HOM_I) and respects composition                    *)
(* (ADIC_COMPLETION_FIELD_HOM_COMPOSE). ADIC_COMPLETION_RING_AUTOMORPHISM,   *)
(* ADIC_COMPLETION_FIELD_AUTOMORPHISM and                                    *)
(* ADIC_COMPLETION_FIELD_AUTOMORPHISM_COMPOSE (FLT/localfield_galois.ml)     *)
(* are the cases s = r, Q = P of the isomorphism and composition theorems.   *)
(*                                                                           *)
(* The transport of a finite adele x of r is finite_adele_transport (r,s) f  *)
(* x, whose component at f(P) is the transport of x P                        *)
(* (FINITE_ADELE_TRANSPORT_COMPONENT). It is a ring homomorphism of the      *)
(* finite adeles (RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT), compatible with *)
(* composition and the identity, so inverse isomorphisms f, g give inverse   *)
(* isomorphisms of the finite adeles, which preserve the integral adeles     *)
(* (FINITE_ADELE_TRANSPORT_ISOMORPHISMS). On the diagonal it is the map of   *)
(* fields of fractions extending f (FINITE_ADELE_TRANSPORT_MAP).             *)
(*                                                                           *)
(* For a number field l, each element f of the Galois group of l over k      *)
(* restricts to an automorphism of O_l                                       *)
(* (GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM), and the transports     *)
(* form a group action of the Galois group on the finite adeles of l by ring *)
(* automorphisms that preserve the integral adeles and extend the action on  *)
(* l (FINITE_ADELE_GALOIS_ACTION), with the explicit form                    *)
(* FINITE_ADELE_GALOIS_COMPONENT. The transports fix the completions K_p of  *)
(* k (ADIC_COMPLETION_FIELD_HOM_GALOIS), and for f in the decomposition      *)
(* group of Q the transport at Q is, on L_Q, the local automorphism d f of   *)
(* NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP, by definition.             *)
(* The action on primes is in ANT/decomposition.ml and                       *)
(* ANT/nf_decomposition.ml: f(P) lies over the same prime of                 *)
(* O_k (GALOIS_GROUP_PRIME_IDEAL_IMAGE), for a Galois extension the orbits   *)
(* are the sets of primes over a prime of O_k                                *)
(* (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) and the stabilizer of Q is its     *)
(* decomposition group (DECOMPOSITION_GROUP).                                *)
(*                                                                           *)
(* Sections 4 and 5 add the infinite places and continuity. The transport of *)
(* infinite adeles, in Neukirch's coordinates, is z |-> (g |-> z(g o f))     *)
(* (infinite_adele_transport), a continuous ring homomorphism, and the       *)
(* finite transport is continuous too                                        *)
(* (CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT). Together they give the action of *)
(* the Galois group on the adele ring by continuous ring automorphisms       *)
(* compatible with the diagonal (ADELE_GALOIS_ACTION). The action is defined *)
(* explicitly here, and downstream uses go through this explicit action.     *)
(*                                                                           *)
(* The file loads FLT/adele_basechange.ml first, since that file loads       *)
(* FLT/ideles.ml before the libraries that end in prioritize_num().          *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 37 theorems of this file are kept.  *)

needs "FLT/adele_basechange.ml";;
needs "FLT/localfield_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* Transport of completions along an isomorphism f : r -> s of Dedekind      *)
(* domains. The nonzero primes correspond, P to f(P) and Q to its preimage   *)
(* (RING_ISOMORPHISM_NONZERO_PRIME_IDEALS). For Q = f(P) the completions of  *)
(* f and of its inverse are inverse isomorphisms of O_P and O_Q              *)
(* (RING_ISOMORPHISMS_ADIC_COMPLETION_RING_HOM of                            *)
(* Algebra/ring_completion.ml):                                              *)
(* ADIC_COMPLETION_RING_ISOMORPHISM. Composed with O_Q -> K_Q, the           *)
(* completion makes K_Q a field of fractions of O_P                          *)
(* (FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT), so the induced map                 *)
(* adic_completion_field_hom (r,s) f P Q : K_P -> K_Q is an isomorphism (the *)
(* Library's FRACTION_FIELD_MAP_ISOMORPHISM) extending O_P -> O_Q, and it    *)
(* maps O_P onto O_Q (ADIC_COMPLETION_FIELD_ISOMORPHISM). The map depends    *)
(* only on the values of f on r (ADIC_COMPLETION_FIELD_HOM_EQ), is the       *)
(* identity for f = I (ADIC_COMPLETION_FIELD_HOM_I, by                       *)
(* FRACTION_FIELD_HOMOMORPHISM_EQ) and is compatible with composition        *)
(* (ADIC_COMPLETION_FIELD_HOM_COMPOSE, from                                  *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE).                              *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_NONZERO_PRIME_IDEALS = prove
 (`!r s (f:A->B).
        ring_isomorphism(r,s) f
        ==> (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                 ==> prime_ideal s (IMAGE f P) /\
                     ~(IMAGE f P = {ring_0 s}) /\
                     {a | a IN ring_carrier r /\ f a IN IMAGE f P} = P) /\
            (!Q. prime_ideal s Q /\ ~(Q = {ring_0 s})
                 ==> prime_ideal r {a | a IN ring_carrier r /\ f a IN Q} /\
                     ~({a | a IN ring_carrier r /\ f a IN Q} = {ring_0 r}) /\
                     IMAGE f {a | a IN ring_carrier r /\ f a IN Q} = Q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME t)) THEN
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (ASSUME t))))
   [`ring_homomorphism(r,s) (f:A->B)`; `ring_homomorphism(s,r) (g:B->A)`] THEN
  CONJ_TAC THENL [X_GEN_TAC `P:A->bool`; X_GEN_TAC `Q:B->bool`] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `(P:A->bool) SUBSET ring_carrier r /\ ring_0 r IN P`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                    IN_RING_IDEAL_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ] THEN
    CONJ_TAC THEN ASM SET_TAC[];
    SUBGOAL_THEN `(Q:B->bool) SUBSET ring_carrier s /\ ring_0 s IN Q`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                    IN_RING_IDEAL_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ r /\ (r ==> q) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE];
      ASM SET_TAC[];
      ASM SET_TAC[]]]);;

let ADIC_COMPLETION_RING_ISOMORPHISM = prove
 (`!r s (f:A->B) P Q.
        ring_isomorphism(r,s) f /\ ring_ideal r P /\ IMAGE f P = Q
        ==> ring_isomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  REWRITE_TAC[ring_isomorphism] THEN
  EXISTS_TAC `adic_completion_ring_hom r (P:A->bool) (g:B->A)` THEN
  MATCH_MP_TAC RING_ISOMORPHISMS_ADIC_COMPLETION_RING_HOM THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_IDEAL_ISOMORPHIC_IMAGE_EQ; SUBSET_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SET_TAC[]);;

let ADIC_COMPLETION_FIELD_HOM_EQ = prove
 (`!r s (f:A->B) g P Q.
        ring_ideal r P /\ (!a. a IN ring_carrier r ==> g a = f a)
        ==> adic_completion_field_hom (r,s) g P Q =
            adic_completion_field_hom (r,s) f P Q`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[adic_completion_field_hom; fraction_field_map; o_THM] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `g:A->B`; `P:A->bool`;
                 `Q:B->bool`] ADIC_COMPLETION_RING_HOM_EQ) THEN
  ASM_SIMP_TAC[]);;

let ADIC_COMPLETION_FIELD_ISOMORPHISM = prove
 (`!r s (f:A->B) P Q.
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) f /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\ IMAGE f P = Q
        ==> ring_isomorphism
             (fraction_ring(adic_completion_ring r P),
              fraction_ring(adic_completion_ring s Q))
             (adic_completion_field_hom (r,s) f P Q) /\
            (!y. y IN ring_carrier(adic_completion_ring r P)
                 ==> adic_completion_field_hom (r,s) f P Q
                      (ring_fractionate (adic_completion_ring r P)
                        {a | ring_regular (adic_completion_ring r P) a} y) =
                     ring_fractionate (adic_completion_ring s Q)
                      {a | ring_regular (adic_completion_ring s Q) a}
                      (adic_completion_ring_hom s Q f y)) /\
            IMAGE (adic_completion_field_hom (r,s) f P Q)
                  (IMAGE (ring_fractionate (adic_completion_ring r P)
                           {a | ring_regular (adic_completion_ring r P) a})
                         (ring_carrier(adic_completion_ring r P))) =
            IMAGE (ring_fractionate (adic_completion_ring s Q)
                    {a | ring_regular (adic_completion_ring s Q) a})
                  (ring_carrier(adic_completion_ring s Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADIC_COMPLETION_RING_ISOMORPHISM) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring s (Q:B->bool)`; `adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
       {a | ring_regular (adic_completion_ring s Q) a}`;
    `adic_completion_ring_hom s (Q:B->bool) (f:A->B)`]
   FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_of_fractions] th)) THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REWRITE_TAC[adic_completion_field_hom] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FRACTION_FIELD_MAP; o_THM];
    DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!h:A->B. (!y. y IN c ==> (w:C->D)((j:A->C) y) = (j':B->D)(h y)) /\
               IMAGE h c = c'
               ==> IMAGE w (IMAGE j c) = IMAGE j' c'`) THEN
    EXISTS_TAC `adic_completion_ring_hom s (Q:B->bool) (f:A->B)` THEN
    ASM_SMT_TAC[RING_ISOMORPHISM]]);;

let ADIC_COMPLETION_FIELD_HOM_I = prove
 (`!r (P:A->bool) x.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_completion_field_hom (r,r) I P P x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `I:A->A`; `P:A->bool`; `P:A->bool`]
    ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_SMT_TAC[RING_ISOMORPHISM_I; IMAGE_I; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    DEDEKIND_ADIC_COMPLETION; FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; FRACTION_FIELD_HOMOMORPHISM_EQ;
    I_THM; ADIC_COMPLETION_RING_HOM_I; PRIME_IMP_RING_IDEAL]);;

let ADIC_COMPLETION_FIELD_HOM_COMPOSE = prove
 (`!r s t (f:A->B) (g:B->C) P Q R x.
        dedekind_domain r /\ dedekind_domain s /\ dedekind_domain t /\
        ring_isomorphism(r,s) f /\ ring_isomorphism(s,t) g /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        IMAGE f P = Q /\ IMAGE g Q = R /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> adic_completion_field_hom (s,t) g Q R
             (adic_completion_field_hom (r,s) f P Q x) =
            adic_completion_field_hom (r,t) (g o f) P R x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`]
    RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `f:A->B`; `g:B->C`;
            `P:A->bool`; `Q:B->bool`; `R:C->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE)) THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM; adic_completion_field_hom]);;

(* ------------------------------------------------------------------------- *)
(* Transport of finite adeles. For an isomorphism f : r -> s of Dedekind     *)
(* domains, finite_adele_transport (r,s) f x is the family whose component   *)
(* at a nonzero prime Q of s is the transport of the component of x at the   *)
(* preimage of Q; so at f(P) it is the transport of x P                      *)
(* (FINITE_ADELE_TRANSPORT_COMPONENT). It depends only on the values of f on *)
(* r (FINITE_ADELE_TRANSPORT_EQ), is the identity for f = I                  *)
(* (FINITE_ADELE_TRANSPORT_I), respects composition                          *)
(* (FINITE_ADELE_TRANSPORT_COMPOSE) and takes integral adeles to integral    *)
(* adeles (FINITE_ADELE_TRANSPORT_INTEGRAL). It is a ring homomorphism of    *)
(* the finite adeles (RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT) by           *)
(* RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE: each component is a   *)
(* projection followed by a transport, and the primes Q where the transport  *)
(* is not integral are the images of the finitely many P where x is not      *)
(* integral. So inverse isomorphisms f, g give inverse isomorphisms of the   *)
(* finite adeles, which map the integral adeles onto each other              *)
(* (FINITE_ADELE_TRANSPORT_ISOMORPHISMS). For fields of fractions k of r and *)
(* k' of s and a homomorphism k -> k' extending f, the transport of the      *)
(* diagonal image of x is the diagonal image of its image in k'              *)
(* (FINITE_ADELE_TRANSPORT_MAP, from                                         *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING). The transport is           *)
(* continuous for the restricted product topologies                          *)
(* (CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT): it is a restricted product of    *)
(* the continuous maps K_P -> K_Q                                            *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS) along the bijection of    *)
(* index sets taking Q to its preimage, and such maps are continuous         *)
(* (CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX of FLT/adeles_topology.ml,     *)
(* the reindexed form of CONTINUOUS_MAP_RESTRICTED_PRODUCT_UNARY).           *)
(* ------------------------------------------------------------------------- *)

let finite_adele_transport = new_definition
 `finite_adele_transport (r:A ring,s:B ring) (f:A->B) x =
        RESTRICTION {Q | prime_ideal s Q /\ ~(Q = {ring_0 s})}
         (\Q. adic_completion_field_hom (r,s) f
               {a | a IN ring_carrier r /\ f a IN Q} Q
               (x {a | a IN ring_carrier r /\ f a IN Q}))`;;

let FINITE_ADELE_TRANSPORT_COMPONENT = prove
 (`!r s (f:A->B) x P Q.
        ring_isomorphism(r,s) f /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        IMAGE f P = Q
        ==> finite_adele_transport (r,s) f x Q =
            adic_completion_field_hom (r,s) f P Q (x P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
  ASM_SIMP_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM]);;

let FINITE_ADELE_TRANSPORT_EQ = prove
 (`!r s (f:A->B) g.
        ring_homomorphism(r,s) f /\ (!a. a IN ring_carrier r ==> g a = f a)
        ==> finite_adele_transport (r,s) g = finite_adele_transport (r,s) f`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ (g:A->B) a IN Q} =
    {a | a IN ring_carrier r /\ f a IN Q}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[ADIC_COMPLETION_FIELD_HOM_EQ; PRIME_IMP_RING_IDEAL;
    PRIME_IDEAL_HOMOMORPHIC_PREIMAGE]);;

let FINITE_ADELE_TRANSPORT_I = prove
 (`!r:A ring x.
        dedekind_domain r /\ x IN ring_carrier(finite_adele_ring r)
        ==> finite_adele_transport (r,r) I x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM]) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION; I_THM; IN_ELIM_THM] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
    MATCH_MP PRIME_IMP_RING_IDEAL o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o MP (SET_RULE
   `(P:A->bool) SUBSET ring_carrier r
    ==> {a | a IN ring_carrier r /\ a IN P} = P`)) THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN ASM_SIMP_TAC[]);;

let FINITE_ADELE_TRANSPORT_COMPOSE = prove
 (`!r s t (f:A->B) (g:B->C) x.
        dedekind_domain r /\ dedekind_domain s /\ dedekind_domain t /\
        ring_isomorphism(r,s) f /\ ring_isomorphism(s,t) g /\
        x IN ring_carrier(finite_adele_ring r)
        ==> finite_adele_transport (s,t) g (finite_adele_transport (r,s) f x) =
            finite_adele_transport (r,t) (g o f) x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `R:C->bool` THEN
  REWRITE_TAC[finite_adele_transport; RESTRICTION] THEN
  ASM_CASES_TAC `R IN {Q | prime_ideal t Q /\ ~(Q = {ring_0 t:C})}` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  ABBREV_TAC `Q = {b | b IN ring_carrier s /\ (g:B->C) b IN R}` THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `g:B->C`]
    RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `R:C->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier r /\ ((g:B->C) o (f:A->B)) a IN R} = P`
  SUBST1_TAC THENL
   [EXPAND_TAC "P" THEN
    UNDISCH_TAC `{b | b IN ring_carrier s /\ (g:B->C) b IN R} = Q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (MATCH_MP
      RING_ISOMORPHISM_IMP_HOMOMORPHISM (ASSUME `ring_isomorphism(r,s) (f:A->B)`))))
      THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `x IN ring_carrier(finite_adele_ring (r:A ring))` THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT]);;

let FINITE_ADELE_TRANSPORT_INTEGRAL = prove
 (`!r s (f:A->B) x.
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) f /\
        x IN integral_finite_adeles r
        ==> finite_adele_transport (r,s) f x IN integral_finite_adeles s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_finite_adeles; finite_adele_transport;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CARTESIAN_PRODUCT]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_SMT_TAC[FUN_IN_IMAGE]);;

let RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT = prove
 (`!r s (f:A->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) f
        ==> ring_homomorphism(finite_adele_ring r,finite_adele_ring s)
                             (finite_adele_transport (r,s) f)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV) [finite_adele_ring] THEN
  SIMP_TAC[RING_HOMOMORPHISM_RESTRICTED_PRODUCT_COMPONENTWISE;
    SUBRING_ADIC_COMPLETION_INTEGERS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; finite_adele_transport;
                RESTRICTION_IN_EXTENSIONAL];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`\P. fraction_ring(adic_completion_ring r (P:A->bool))`;
      `{P | prime_ideal r P /\ ~(P = {ring_0 r:A})}`;
      `\P. IMAGE (ring_fractionate (adic_completion_ring r (P:A->bool))
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P))`;
      `P:A->bool`] RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM finite_adele_ring; IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[o_THM; finite_adele_transport; RESTRICTION; IN_ELIM_THM];
    X_GEN_TAC `x:finite_adele` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ISPEC `IMAGE (f:A->B)` FINITE_IMAGE)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
    STRIP_TAC THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(finite_adele_transport (r,s) (f:A->B) x Q IN
        IMAGE (ring_fractionate (adic_completion_ring s Q)
                {a | ring_regular (adic_completion_ring s Q) a})
              (ring_carrier(adic_completion_ring s Q)))` THEN
    ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SMT_TAC[FUN_IN_IMAGE]]);;

let FINITE_ADELE_TRANSPORT_ISOMORPHISMS = prove
 (`!r s (f:A->B) g.
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphisms(r,s) (f,g)
        ==> ring_isomorphisms(finite_adele_ring r,finite_adele_ring s)
             (finite_adele_transport (r,s) f,finite_adele_transport (s,r) g) /\
            IMAGE (finite_adele_transport (r,s) f) (integral_finite_adeles r) =
            integral_finite_adeles s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism(r,s) (f:A->B) /\ ring_isomorphism(s,r) g`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM; RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(finite_adele_ring r)
         ==> finite_adele_transport (s,r) g
              (finite_adele_transport (r,s) (f:A->B) x) = x) /\
    (!y. y IN ring_carrier(finite_adele_ring s)
         ==> finite_adele_transport (r,s) f
              (finite_adele_transport (s,r) (g:B->A) y) = y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:finite_adele`;
      X_GEN_TAC `y:finite_adele_b`] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[FINITE_ADELE_TRANSPORT_COMPOSE] THENL
     [MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `I:A->A`; `(g:B->A) o (f:A->B)`]
        FINITE_ADELE_TRANSPORT_EQ);
      MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `I:B->B`; `(f:A->B) o (g:B->A)`]
        FINITE_ADELE_TRANSPORT_EQ)] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; o_THM; I_THM;
                 FINITE_ADELE_TRANSPORT_I];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_isomorphisms; RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
    FINITE_ADELE_TRANSPORT_INTEGRAL;
    IN_IMAGE; INTEGRAL_FINITE_ADELES_SUBRING; subring_of]);;

let FINITE_ADELE_TRANSPORT_MAP = prove
 (`!r s (f:A->B) k k' (u:A->C) (u':B->D) g x.
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) f /\
        field_of_fractions (r,k) u /\ field_of_fractions (s,k') u' /\
        ring_homomorphism(k,k') g /\
        (!a. a IN ring_carrier r ==> g(u a) = u'(f a)) /\
        x IN ring_carrier k
        ==> finite_adele_transport (r,s) f (finite_adele_map (r,k) u x) =
            finite_adele_map (s,k') u' (g x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_adele_transport; finite_adele_map; RESTRICTION_EXTENSION;
              IN_ELIM_THM; RESTRICTION] THEN
  X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `Q:B->bool`; `P:A->bool`;
                 `k:C ring`; `u:A->C`; `k':D ring`; `u':B->D`; `g:C->D`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING) THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM; adic_completion_field_hom]);;

let CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT = prove
 (`!r s (f:A->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) f
        ==> continuous_map (finite_adele_topology r,finite_adele_topology s)
                           (finite_adele_transport (r,s) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "pre")) THEN
  REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x. RESTRICTION {Q | prime_ideal s Q /\ ~(Q = {ring_0 s})}
         (\Q. (\Q. adic_completion_field_hom (r,s) (f:A->B)
                    {a | a IN ring_carrier r /\ f a IN Q} Q) Q
               (x ((\Q. {a | a IN ring_carrier r /\ f a IN Q}) Q)))` THEN
  CONJ_TAC THENL [REWRITE_TAC[finite_adele_transport]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_REINDEX THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "pre" (fun th -> SMT_TAC[th]);
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    USE_THEN "pre" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `P = {a | a IN ring_carrier r /\ (f:A->B) a IN Q}` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS;
        RING_ISOMORPHISM_IMP_MONOMORPHISM; adic_completion_field_hom];
      MP_TAC(SPEC_ALL ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
      ASM_SMT_TAC[FUN_IN_IMAGE]]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action. Let l be a number field and h : k -> l. An element f   *)
(* of the Galois group is an automorphism of O_l                             *)
(* (GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM), so section 2 applies   *)
(* with r = s = O_l. The transports form a group action of the Galois group  *)
(* on the finite adeles of l by ring automorphisms, which preserve the       *)
(* integral adeles and extend f on the diagonal image of l                   *)
(* (FINITE_ADELE_GALOIS_ACTION). At Q = f(P) the component of the transport  *)
(* of x is the transport of x P (FINITE_ADELE_GALOIS_COMPONENT).             *)
(* If P lies over the prime p of O_k, the transport from L_P to L_Q is the   *)
(* identity on K_p (ADIC_COMPLETION_FIELD_HOM_GALOIS): the transport after   *)
(* K_p -> L_P is the completion of f o h, and f o h agrees with h on O_k     *)
(* (ADIC_COMPLETION_FIELD_HOM_EQ).                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_GALOIS_ACTION = prove
 (`!k l (h:A->B).
        number_field l
        ==> group_action (galois_group(k,l) h)
             (ring_carrier(finite_adele_ring(ring_of_integers l)))
             (finite_adele_transport (ring_of_integers l,ring_of_integers l)) /\
            !f. f IN group_carrier(galois_group(k,l) h)
                ==> ring_automorphism (finite_adele_ring(ring_of_integers l))
                     (finite_adele_transport
                       (ring_of_integers l,ring_of_integers l) f) /\
                    IMAGE (finite_adele_transport
                            (ring_of_integers l,ring_of_integers l) f)
                          (integral_finite_adeles(ring_of_integers l)) =
                    integral_finite_adeles(ring_of_integers l) /\
                    !x. x IN ring_carrier l
                        ==> finite_adele_transport
                             (ring_of_integers l,ring_of_integers l) f
                             (finite_adele_map (ring_of_integers l,l) I x) =
                            finite_adele_map (ring_of_integers l,l) I (f x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (CONJUNCT2(ISPEC `l:B ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism;
                GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP; ring_automorphism] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->B`; `x:finite_adele_b`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                   `f:B->B`] RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[FINITE_ADELE_TRANSPORT_I];
    ASM_SIMP_TAC[FINITE_ADELE_TRANSPORT_COMPOSE];
    ASM_SMT_TAC[ring_isomorphism; FINITE_ADELE_TRANSPORT_ISOMORPHISMS;
      FINITE_ADELE_TRANSPORT_MAP; I_THM;
      GALOIS_GROUP_RING_HOMOMORPHISM]]);;

let FINITE_ADELE_GALOIS_COMPONENT = prove
 (`!k l (h:A->B) f x P Q.
        number_field l /\ f IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
        IMAGE f P = Q
        ==> finite_adele_transport (ring_of_integers l,ring_of_integers l) f x
             Q =
            adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
             f P Q (x P)`,
  ASM_SMT_TAC[FINITE_ADELE_TRANSPORT_COMPONENT; RING_OF_INTEGERS; ring_automorphism;
    GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM]);;

let ADIC_COMPLETION_FIELD_HOM_GALOIS = prove
 (`!k l (h:A->B) f p P Q y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        f IN group_carrier(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        IMAGE f P = Q /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        ==> adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
             f P Q
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
               h p P y) =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             h p Q y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers l,ring_of_integers l) (f:B->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS;
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
            `ring_of_integers l:B ring`; `h:A->B`; `f:B->B`;
            `p:A->bool`; `P:B->bool`; `Q:B->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_ISOMORPHISM_IMP_MONOMORPHISM;
    RING_OF_INTEGERS; GSYM adic_completion_field_hom] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  AP_THM_TAC THEN ASM_SMT_TAC[ADIC_COMPLETION_FIELD_HOM_EQ; PRIME_IMP_RING_IDEAL;
    o_THM; IN_GALOIS_GROUP; RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Transport of infinite adeles. In Neukirch's form of FLT/adele_ring.ml an  *)
(* infinite adele of k is a family z of complex numbers indexed by the       *)
(* complex embeddings of k, with z(cnj o g) = cnj(z g). A homomorphism f : k *)
(* -> l turns an embedding g of l into the embedding g o f of k              *)
(* (COMPLEX_EMBEDDINGS_COMPOSE), and infinite_adele_transport (k,l) f z is   *)
(* the family g |-> z(g o f): the place of g o f is carried to the place of  *)
(* g, and in these coordinates the transport between the two completions is  *)
(* the identity of C. It is a continuous ring homomorphism of the infinite   *)
(* adeles (RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT,                       *)
(* CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT, componentwise into the product   *)
(* topology). It depends only on the values of f on k                        *)
(* (INFINITE_ADELE_TRANSPORT_EQ), is the identity for f = I                  *)
(* (INFINITE_ADELE_TRANSPORT_I), respects composition                        *)
(* (INFINITE_ADELE_TRANSPORT_COMPOSE) and extends f on the diagonal          *)
(* (INFINITE_ADELE_TRANSPORT_MAP), so inverse isomorphisms give inverse      *)
(* isomorphisms (INFINITE_ADELE_TRANSPORT_ISOMORPHISMS).                     *)
(* ------------------------------------------------------------------------- *)

let infinite_adele_transport = new_definition
 `infinite_adele_transport (k:A ring,l:B ring) (f:A->B)
                           (z:(A->complex)->complex) =
        RESTRICTION (complex_embeddings l)
         (\g. z (RESTRICTION (ring_carrier k) (g o f)))`;;

let RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT = prove
 (`!k l (f:A->B).
        ring_homomorphism(k,l) f
        ==> ring_homomorphism(infinite_adele_ring k,infinite_adele_ring l)
                             (infinite_adele_transport (k,l) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[ring_homomorphism; INFINITE_ADELE_RING; SUBSET; FORALL_IN_IMAGE;
    IN_ELIM_THM; infinite_adele_transport; RESTRICTION_IN_CARTESIAN_PRODUCT;
    IN_UNIV; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; RESTRICTION_COMPOSE_LEFT;
    RESTRICTION_COMPOSE_RIGHT; o_ASSOC; COMPLEX_EMBEDDINGS_COMPOSE]);;

let INFINITE_ADELE_TRANSPORT_EQ = prove
 (`!k l (f:A->B) f'.
        (!x. x IN ring_carrier k ==> f' x = f x)
        ==> infinite_adele_transport (k,l) f' =
            infinite_adele_transport (k,l) f`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; o_THM]);;

let INFINITE_ADELE_TRANSPORT_I = prove
 (`!k:A ring z.
        z IN ring_carrier(infinite_adele_ring k)
        ==> infinite_adele_transport (k,k) I z = z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[infinite_adele_transport; I_O_ID;
    RESTRICTION_UNIQUE] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
  UNDISCH_TAC `(x:A->complex) IN complex_embeddings k` THEN
  SIMP_TAC[complex_embeddings; IN_ELIM_THM]);;

let INFINITE_ADELE_TRANSPORT_COMPOSE = prove
 (`!k l m (f:A->B) (f':B->C) z.
        ring_homomorphism(k,l) f /\ ring_homomorphism(l,m) f'
        ==> infinite_adele_transport (l,m) f'
             (infinite_adele_transport (k,l) f z) =
            infinite_adele_transport (k,m) (f' o f) z`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (ASSUME
    `ring_homomorphism(k,l) (f:A->B)`))) THEN
  REWRITE_TAC[infinite_adele_transport; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_COMPOSE; RESTRICTION; RESTRICTION_COMPOSE_LEFT;
    o_ASSOC]);;

let INFINITE_ADELE_TRANSPORT_MAP = prove
 (`!k l (f:A->B) x.
        ring_homomorphism(k,l) f /\ x IN ring_carrier k
        ==> infinite_adele_transport (k,l) f (infinite_adele_map k x) =
            infinite_adele_map l (f x)`,
  ASM_SIMP_TAC[infinite_adele_transport; infinite_adele_map; RESTRICTION_EXTENSION;
    COMPLEX_EMBEDDINGS_COMPOSE; RESTRICTION; o_THM]);;

let CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT = prove
 (`!k l (f:A->B).
        ring_homomorphism(k,l) f
        ==> continuous_map (infinite_adele_topology k,infinite_adele_topology l)
                           (infinite_adele_transport (k,l) f)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
   [infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      MATCH_MP RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
    REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
    SET_TAC[]] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPONENTWISE; infinite_adele_transport; SUBSET;
    FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
    infinite_adele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_PRODUCT_PROJECTION; COMPLEX_EMBEDDINGS_COMPOSE]);;

let INFINITE_ADELE_TRANSPORT_ISOMORPHISMS = prove
 (`!k l (f:A->B) g.
        ring_isomorphisms(k,l) (f,g)
        ==> ring_isomorphisms(infinite_adele_ring k,infinite_adele_ring l)
             (infinite_adele_transport (k,l) f,
              infinite_adele_transport (l,k) g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
               INFINITE_ADELE_TRANSPORT_COMPOSE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:(A->complex)->complex`;
    X_GEN_TAC `z:(B->complex)->complex`] THEN
  DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `(g:B->A) o (f:A->B)`]
      INFINITE_ADELE_TRANSPORT_EQ);
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `(f:A->B) o (g:B->A)`]
      INFINITE_ADELE_TRANSPORT_EQ)] THEN
  ASM_SIMP_TAC[o_THM; I_THM; INFINITE_ADELE_TRANSPORT_I]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on the adeles. adele_transport (k,l) f acts on the      *)
(* adele ring, the product of the infinite adeles and the finite adeles of   *)
(* the ring of integers, by the two transports (ADELE_TRANSPORT_PAIRED gives *)
(* it as a paired map). For a number field l the Galois group acts on the    *)
(* adeles of l by continuous ring automorphisms compatible with the diagonal *)
(* map adele_map (ADELE_GALOIS_ACTION).                                      *)
(* ------------------------------------------------------------------------- *)

let adele_transport = new_definition
 `adele_transport (k:A ring,l:B ring) (f:A->B) x =
        infinite_adele_transport (k,l) f (FST x),
        finite_adele_transport (ring_of_integers k,ring_of_integers l) f
         (SND x)`;;

let ADELE_TRANSPORT_PAIRED = prove
 (`!k l (f:A->B).
        adele_transport (k,l) f =
        \(z,x). infinite_adele_transport (k,l) f z,
                finite_adele_transport (ring_of_integers k,ring_of_integers l)
                 f x`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; adele_transport]);;

let ADELE_GALOIS_ACTION = prove
 (`!k l (h:A->B).
        number_field l
        ==> group_action (galois_group(k,l) h) (ring_carrier(adele_ring l))
             (adele_transport (l,l)) /\
            !f. f IN group_carrier(galois_group(k,l) h)
                ==> ring_automorphism (adele_ring l)
                     (adele_transport (l,l) f) /\
                    continuous_map (adele_topology l,adele_topology l)
                                   (adele_transport (l,l) f) /\
                    !x. x IN ring_carrier l
                        ==> adele_transport (l,l) f (adele_map l x) =
                            adele_map l (f x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
   (CONJUNCT2(ISPEC `l:B ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act") (LABEL_TAC "fin")) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_homomorphism(l,l) f /\
            ring_isomorphisms(l,l) (f,inverse f) /\
            ring_isomorphism(ring_of_integers l,ring_of_integers l) f`
  (LABEL_TAC "gal") THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_INVERSE;
     PERMUTES_INVERSES; GALOIS_GROUP_PERMUTES; ring_isomorphisms; ring_automorphism;
     GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP; adele_ring; PROD_RING;
              FORALL_PAIR_THM; IN_CROSS; adele_transport] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`f:B->B`; `z:(B->complex)->complex`; `x:finite_adele_b`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "gal" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism] o
        MATCH_MP RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT o CONJUNCT1 o
        C MATCH_MP (ASSUME
         `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
      ASM SET_TAC[];
      ASM_SMT_TAC[group_action]];
    ASM_SMT_TAC[INFINITE_ADELE_TRANSPORT_I; group_action; GALOIS_GROUP];
    ASM_SMT_TAC[INFINITE_ADELE_TRANSPORT_COMPOSE; group_action; GALOIS_GROUP];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "gal" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    USE_THEN "fin" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_automorphism; ADELE_TRANSPORT_PAIRED;
                  RING_ISOMORPHISM_PAIRED2; ETA_AX] THEN
      ASM_SMT_TAC[ring_automorphism; ring_isomorphism;
        INFINITE_ADELE_TRANSPORT_ISOMORPHISMS];
      REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRWISE] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `FST o adele_transport (l,l) (f:B->B) =
          infinite_adele_transport (l,l) f o FST`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; adele_transport]; ALL_TAC] THEN
        ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST;
          CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT];
        SUBGOAL_THEN
         `SND o adele_transport (l,l) (f:B->B) =
          finite_adele_transport (ring_of_integers l,ring_of_integers l) f o
          SND`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM; adele_transport]; ALL_TAC] THEN
        ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND;
          CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT]];
      ASM_SMT_TAC[adele_map; INFINITE_ADELE_TRANSPORT_MAP]]]);;
