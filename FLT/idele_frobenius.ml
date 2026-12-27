(* ========================================================================= *)
(* The Frobenius map on ideles outside a set of primes. For a Galois         *)
(* extension l/k of number fields through h and a set S of nonzero primes of *)
(* O_k, idele_frobenius_outside (k,l) h S x is the product over the nonzero  *)
(* primes P of O_k outside S of Frob_P^(v_P(x_P)) in Gal(l/k). Here v_P(x_P) *)
(* is the valuation of the P-component of the idele x                        *)
(* (finite_adele_valuation of FLT/adeles.ml), which vanishes at almost all   *)
(* P, and Frob_P is frobenius_element of ANT/decomposition.ml at a prime of  *)
(* O_l over P chosen by @. This is the map art_S of Artin's reciprocity law; *)
(* the cyclotomic case, the crossing argument and the reciprocity law are    *)
(* stated with it.                                                           *)
(*                                                                           *)
(* Section 1. For every nonzero prime Q of O_l, ramified or not, some        *)
(* element of D_Q induces the q-power map on the residue field               *)
(* (DECOMPOSITION_GROUP_FROBENIUS_EXISTS), and frobenius_element chooses     *)
(* one: the Frobenius element lies in the decomposition group of Q and       *)
(* Frob_Q x - x^N(p) is in Q for x in O_l                                    *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE, with                          *)
(* IDEAL_NORM_RESIDUE_IMAGE; its first part is                               *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP). If Gal(l/k) is       *)
(* abelian and the inertia group of Q is trivial, the Frobenius elements of  *)
(* all the primes over the same prime of O_k agree                           *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN), since they                      *)
(* are conjugate (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE,                      *)
(* FROBENIUS_ELEMENT_CONJUGATE). With trivial inertia at Q,                  *)
(* an element of D_Q is determined by its action modulo Q: an element of     *)
(* Gal(l/k) congruent to it on O_l is equal to it                            *)
(* (DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ).                                *)
(*                                                                           *)
(* For a ring homomorphism g from l into a field l', l/k normal and an       *)
(* automorphism s of l' fixing g(k), some t in Gal(l/k) has s o g = g o t on *)
(* l (GALOIS_GROUP_RESTRICT_EMBEDDING, an instance of                        *)
(* GALOIS_GROUP_RESTRICT_OVERFIELD of Library/galois.ml). If j               *)
(* maps k to k' with g o h = h' o j, this gives a homomorphism from          *)
(* Gal(l'/k') to Gal(l/k), and elements of Gal(l/k) that agree through g are *)
(* equal (GALOIS_GROUP_RESTRICTION_EMBEDDING). For number fields, a nonzero  *)
(* prime P of O_k' and a prime Q of O_l' over it, with trivial inertia at    *)
(* the contraction Q0 of Q to O_l, Frob_Q restricts to Frob_Q0^f, where f is *)
(* the residue degree of P over its contraction p                            *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT): both induce x |-> x^N(P)       *)
(* modulo Q0, and N(P) = N(p)^f (RING_OF_INTEGERS_IDEAL_NORM_PRIME).         *)
(*                                                                           *)
(* Section 2. For Gal(l/k) abelian, idele_frobenius_outside (k,l) h S is a   *)
(* homomorphism from the ideles of k to Gal(l/k)                             *)
(* (IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM): on ideles it is the projection to  *)
(* the finite ideles, followed by the content                                *)
(* (FINITE_IDELE_CONTENT_HOMOMORPHISM) and by the divisor symbol of the      *)
(* Frobenius elements, put to 1 on S (DIVISOR_SYMBOL_HOMOMORPHISM,           *)
(* FINITE_IDELE_CONTENT_SYMBOL of FLT/idele_content.ml). At a prime P        *)
(* with trivial inertia above it, the factor at P is the Frobenius of any    *)
(* prime over P (IDELE_FROBENIUS_OUTSIDE_PRIME), so the choice made by @     *)
(* does not matter there. If no prime outside S ramifies in l, the map kills *)
(* the idelic norms from l (IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM): v_P of the *)
(* norm of y is the sum over the Q over P of f(Q|P) v_Q(y)                   *)
(* (FINITE_IDELIC_NORM_VALUATION), and Frob_P has order f. The map is        *)
(* functorial (IDELE_FROBENIUS_OUTSIDE_RESTRICTION): for l'/k' abelian over  *)
(* l/k as in section 1 and S' the primes of k' whose contraction to k is in  *)
(* S, art_S'(u) restricted to l is art_S of the idelic norm of u. Prime by   *)
(* prime this is NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT; the two finitely   *)
(* supported products are compared over the fibres of the contraction map    *)
(* (GROUP_SUM_IMAGE_GEN), with ABELIAN_GROUP_ZPOW_ISUM for the powers. The   *)
(* map outside S equals the one outside S' when the nonzero primes of S' are *)
(* in S and the idele has valuation 0 at the nonzero primes of S outside S'  *)
(* (IDELE_FROBENIUS_OUTSIDE_SUPERSET, by GROUP_SUM_SUPERSET).                *)
(*                                                                           *)
(* The file loads FLT/adele_ring.ml, FLT/adele_basechange.ml (idelic_norm)   *)
(* and ANT/nf_decomposition.ml.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

needs "FLT/adele_ring.ml";;
needs "FLT/adele_basechange.ml";;
needs "ANT/nf_decomposition.ml";;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements at the primes of a Galois extension of number fields,  *)
(* and their restriction along embeddings                                    *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE,                               *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP,                       *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN,                                   *)
(* DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ, GALOIS_GROUP_RESTRICT_EMBEDDING, *)
(* GALOIS_GROUP_RESTRICTION_EMBEDDING,                                       *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT).                                 *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE = prove
 (`!(h:A->B) k l p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(decomposition_group(k,l) h Q) /\
            !x. x IN ring_carrier(ring_of_integers l)
                ==> ring_sub l (frobenius_element (k,l) h (ring_of_integers l)
                                 Q x)
                     (ring_pow l x (ideal_norm (ring_of_integers k) p)) IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[GSYM IDEAL_NORM_RESIDUE_IMAGE] THEN
  MATCH_MP_TAC FROBENIUS_ELEMENT_IN_DECOMPOSITION_GROUP THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; NUMBER_FIELD_PRIME_IDEAL_ABOVE] THEN
  MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP = prove
 (`!(h:A->B) k l p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(decomposition_group(k,l) h Q) /\
            frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o
    MATCH_MP NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN = prove
 (`!(h:A->B) k l p Q Q'.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        prime_ideal (ring_of_integers l) Q' /\ IMAGE h p SUBSET Q' /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> frobenius_element (k,l) h (ring_of_integers l) Q' =
            frobenius_element (k,l) h (ring_of_integers l) Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`; `f:B->B`] FROBENIUS_ELEMENT_CONJUGATE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; NUMBER_FIELD_PRIME_IDEAL_ABOVE] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `fr = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
  REWRITE_TAC[o_ASSOC] THEN
  UNDISCH_TAC `abelian_group(galois_group(k,l) (h:A->B))` THEN
  REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B->B`; `fr:B->B`]) THEN
  ASM_SMT_TAC[GALOIS_GROUP; o_ASSOC; GROUP_MUL_RINV; I_O_ID;
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP]);;

let IN_RING_IDEAL_SUB_CANCEL = prove
 (`!(r:A ring) j x y.
        ring_ideal r j /\ x IN ring_carrier r /\ y IN j /\ ring_sub r x y IN j
        ==> x IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:A = ring_add r (ring_sub r x y) y` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN RING_TAC THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]);;

let DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ = prove
 (`!(h:A->B) k l Q s t.
        ring_ideal (ring_of_integers l) Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I} /\
        s IN group_carrier(decomposition_group(k,l) h Q) /\
        t IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (s x) (t x) IN Q)
        ==> s = t`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `(s:B->B) permutes ring_carrier l /\ ring_homomorphism(l,l) s /\
    inverse s IN group_carrier(galois_group(k,l) (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; GALOIS_GROUP_RING_HOMOMORPHISM;
                  GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN `Q SUBSET ring_carrier(ring_of_integers(l:B ring)) /\
                ring_carrier(ring_of_integers l) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `u = inverse(s:B->B) o (t:B->B)` THEN
  SUBGOAL_THEN
   `(u:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    inverse u IN group_carrier(galois_group(k,l) h) /\
    u permutes ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE;
     GALOIS_GROUP_PERMUTES];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP PERMUTES_INVERSES (ASSUME
    `(u:B->B) permutes ring_carrier l`)) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers l)
        ==> (u:B->B) x IN ring_carrier(ring_of_integers l) /\
            inverse u x IN ring_carrier(ring_of_integers l) /\
            ring_sub l (u x) x IN Q`
  (LABEL_TAC "ux") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B->B) x IN ring_carrier(ring_of_integers l) /\
                  (s:B->B) x IN ring_carrier(ring_of_integers l) /\
                  (u:B->B) x IN ring_carrier(ring_of_integers l) /\
                  inverse u x IN ring_carrier(ring_of_integers l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(s:B->B)((u:B->B) x) = (t:B->B) x` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_NEG_SUB; RING_OF_INTEGERS;
      IN_RING_IDEAL_NEG; IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (u:B->B) Q = Q` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!v. (!x:B. u(v x) = x) /\ (!x. x IN Q ==> u x IN Q /\ v x IN Q)
          ==> IMAGE u Q = Q`) THEN
    EXISTS_TAC `inverse(u:B->B)` THEN ASM_SMT_TAC[RING_OF_INTEGERS;
      IN_RING_IDEAL_SUB_CANCEL; IN_RING_IDEAL_SUB_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B->B) = I` MP_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_of_integers l:B ring`; `Q:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP_RING_OF_INTEGERS;
      EXTENSION; IN_ELIM_THM; IN_SING];
    ALL_TAC] THEN
  EXPAND_TAC "u" THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN ASM_SMT_TAC[]);;

let GALOIS_GROUP_RESTRICT_EMBEDDING = prove
 (`!(f:A->C) (g:C->D) k l m s.
        normal_extension(k,l) f /\ field m /\ ring_homomorphism(l,m) g /\
        ring_automorphism m s /\
        (!a. a IN ring_carrier k ==> s(g(f a)) = g(f a))
        ==> ?t. t IN group_carrier(galois_group(k,l) f) /\
                !y. y IN ring_carrier l ==> s(g y) = g(t y)`,
  MATCH_ACCEPT_TAC GALOIS_GROUP_RESTRICT_OVERFIELD);;

let GALOIS_GROUP_RESTRICTION_EMBEDDING = prove
 (`!(h:A->B) (h':C->D) (j:A->C) (g:B->D) k l k' l'.
        normal_extension(k,l) h /\ field l' /\ ring_homomorphism(k,k') j /\
        ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a))
        ==> ?r. group_homomorphism
                  (galois_group(k',l') h',galois_group(k,l) h) r /\
                (!s y. s IN group_carrier(galois_group(k',l') h') /\
                       y IN ring_carrier l
                       ==> s(g y) = g(r s y)) /\
                (!t t'. t IN group_carrier(galois_group(k,l) h) /\
                        t' IN group_carrier(galois_group(k,l) h) /\
                        (!y. y IN ring_carrier l ==> g(t y) = g(t' y))
                        ==> t = t')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ (g:B->D) x = g y
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_HOMOMORPHISM_1;
     RING_1; FIELD_NONTRIVIAL; ring_monomorphism; NORMAL_IMP_FIELD_EXTENSION;
       field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t t'. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
           t' IN group_carrier(galois_group(k,l) h) /\
           (!y. y IN ring_carrier l ==> (g:B->D)(t y) = g(t' y))
           ==> t = t'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
   ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; permutes];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k',l') (h':C->D))
        ==> ?t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> s((g:B->D) y) = g(t y)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP_RESTRICT_OVERFIELD; IN_GALOIS_GROUP;
      RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `r:(D->D)->B->B` THEN DISCH_TAC THEN
  EXISTS_TAC `r:(D->D)->B->B` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  MAP_EVERY X_GEN_TAC [`s1:D->D`; `s2:D->D`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
  X_GEN_TAC `y:B` THEN ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE;
    GALOIS_GROUP_COMPOSE; o_THM]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT = prove
 (`!(h:A->B) (h':C->D) (j:A->C) (g:B->D) k l k' l' P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        number_field k' /\ number_field l' /\ ring_homomorphism(k',l') h' /\
        galois_extension(k',l') h' /\
        ring_homomorphism(k,k') j /\ ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a)) /\
        prime_ideal (ring_of_integers k') P /\ ~(P = {ring_0 k'}) /\
        prime_ideal (ring_of_integers l') Q /\ IMAGE h' P SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l)
                       {z | z IN ring_carrier(ring_of_integers l) /\
                            g z IN Q}) = {I}
        ==> !y. y IN ring_carrier l
                ==> frobenius_element (k',l') h' (ring_of_integers l') Q
                     (g y) =
                    g(group_pow (galois_group(k,l) h)
                       (frobenius_element (k,l) h (ring_of_integers l)
                         {z | z IN ring_carrier(ring_of_integers l) /\
                              g z IN Q})
                       (residue_degree
                         (ring_of_integers k,ring_of_integers k') j P) y)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Q0 = {z | z IN ring_carrier(ring_of_integers l) /\ (g:B->D) z IN Q}` THEN
  ABBREV_TAC
   `e = residue_degree (ring_of_integers k,ring_of_integers k') (j:A->C) P` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(k':C ring) /\ field(l':D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                 `Q:D->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`; `Q:D->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `P:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:A->B) p SUBSET Q0` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "Q0"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_HOMOMORPHISM_RING_OF_INTEGERS;
      RING_HOMOMORPHISM_IN_CARRIER;
      FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                 `Q:D->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = frobenius_element (k':C ring,l':D ring) h' (ring_of_integers l') Q` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q0:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fr = frobenius_element (k:A ring,l:B ring) h (ring_of_integers l) Q0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    (s:D->D) IN group_carrier(galois_group(k',l') (h':C->D))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`; `P:C->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q0:B->bool`; `fr:B->B`;
                 `ideal_norm (ring_of_integers k) (p:A->bool)`]
    DECOMPOSITION_GROUP_POW_CONGRUENCE) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; PRIME_IMP_RING_IDEAL] THEN
  ANTS_TAC THENL
   [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    DISCH_THEN(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->D`; `k:A ring`; `l:B ring`; `l':D ring`;
                 `s:D->D`] GALOIS_GROUP_RESTRICT_OVERFIELD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_NORMAL_EXTENSION; IN_GALOIS_GROUP;
     RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(ring_of_integers l)
        ==> ring_sub l ((t:B->B) y)
             (ring_pow l y (ideal_norm (ring_of_integers k') (P:C->bool)))
            IN Q0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:B) IN ring_carrier l /\
      (t:B->B) y IN ring_carrier(ring_of_integers l) /\
      t y IN ring_carrier l /\
      (g:B->D) y IN ring_carrier(ring_of_integers l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; GALOIS_GROUP_RING_OF_INTEGERS;
        FUN_IN_IMAGE; RING_HOMOMORPHISM_RING_OF_INTEGERS;
        RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    EXPAND_TAC "Q0" THEN ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB;
      RING_POW; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(k,l) (h:A->B)) fr e IN
    group_carrier(decomposition_group(k,l) h Q0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `Q0:B->bool`;
                 `group_pow (galois_group(k,l) (h:A->B)) fr e`; `t:B->B`]
    DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow (galois_group(k,l) (h:A->B)) fr e y IN
      ring_carrier(ring_of_integers l) /\
      (t:B->B) y IN ring_carrier(ring_of_integers l) /\
      ring_pow (l:B ring) y (ideal_norm (ring_of_integers k') (P:C->bool)) IN
      ring_carrier(ring_of_integers l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; FUN_IN_IMAGE; GROUP_POW;
                  RING_OF_INTEGERS; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l = ring_sub(ring_of_integers(l:B ring))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers l)
       (group_pow (galois_group(k,l) (h:A->B)) fr e y) ((t:B->B) y) =
      ring_sub (ring_of_integers l)
       (ring_sub (ring_of_integers l)
         (group_pow (galois_group(k,l) h) fr e y)
         (ring_pow l y (ideal_norm (ring_of_integers k') (P:C->bool))))
       (ring_sub (ring_of_integers l) (t y)
         (ring_pow l y (ideal_norm (ring_of_integers k') P)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_sub (r:A ring) (ring_sub r x z) (ring_sub r y z) =
        ring_sub r x y`];
      ASM_SIMP_TAC[IN_RING_IDEAL_SUB; PRIME_IMP_RING_IDEAL]];
    DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on ideles outside S (idele_frobenius_outside,           *)
(* IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM, IDELE_FROBENIUS_OUTSIDE_PRIME,      *)
(* IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM, ABELIAN_GROUP_ZPOW_ISUM,             *)
(* IDELE_FROBENIUS_OUTSIDE_RESTRICTION, IDELE_FROBENIUS_OUTSIDE_SUPERSET).   *)
(* ------------------------------------------------------------------------- *)

let idele_frobenius_outside = new_definition
 `idele_frobenius_outside (k:A ring,l:B ring) (h:A->B) S
    (x:adele) =
    group_sum (galois_group(k,l) h)
     {P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)}) /\ ~(P IN S)}
     (\P. group_zpow (galois_group(k,l) h)
           (frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
           (finite_adele_valuation (ring_of_integers k) P (SND x)))`;;

let IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
             (idele_frobenius_outside (k,l) h S)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `fb = \P. frobenius_element (k:A ring,l:B ring) (h:A->B)
              (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h
               P SUBSET Q)` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(k:A ring)) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> (fb:(A->bool)->B->B) P IN
            group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN EXPAND_TAC "fb" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP;
      NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `divisor_symbol (ring_of_integers k) (galois_group(k:A ring,l:B ring) h)
      (\P. if P IN S then group_id(galois_group(k,l) h)
           else (fb:(A->bool)->B->B) P) o
    finite_idele_content (ring_of_integers k) o
    (\x:adele. SND x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; FINITE_IDELE_CONTENT_HOMOMORPHISM;
      adele_ring; GROUP_HOMOMORPHISM_UNIT_GROUP; RING_HOMOMORPHISM_SND; ETA_AX;
      DIVISOR_SYMBOL_HOMOMORPHISM; GROUP_ID; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
              RING_UNIT_PROD_RING; o_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_IDELE_CONTENT_SYMBOL; idele_frobenius_outside;
    DEDEKIND_RING_OF_INTEGERS] THEN
  EXPAND_TAC "fb" THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MESON[GROUP_SUM_SUPERSET; GROUP_SUM_EQ]
   `t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = group_id G) /\
    (!x. x IN t ==> f x = g x)
    ==> group_sum (G:C group) s (f:K->C) = group_sum G t g`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[GROUP_ZPOW_ID]);;

let IDELE_FROBENIUS_OUTSIDE_PRIME = prove
 (`!k:A ring l:B ring h P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> frobenius_element (k,l) h (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q) =
            frobenius_element (k,l) h (ring_of_integers l) Q`,
  ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN; NUMBER_FIELD_IMP_FIELD]);;

let IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM = prove
 (`!k:A ring l:B ring h S y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        y IN group_carrier(unit_group(adele_ring l))
        ==> idele_frobenius_outside (k,l) h S (idelic_norm (k,l) h y) =
            group_id(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND o
    REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `~(extension_degree(k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; EXTENSION_DEGREE_EQ_0;
     finite_extension];
    ALL_TAC] THEN
  REWRITE_TAC[idelic_norm; idele_frobenius_outside] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ABBREV_TAC
   `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B)
    p SUBSET Q` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q0 /\ IMAGE (h:A->B) p SUBSET Q0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f0 = residue_degree (ring_of_integers k,ring_of_integers l)
    (h:A->B) Q0` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> residue_degree (ring_of_integers k,ring_of_integers l) h P = f0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q0:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SMT_TAC[EQ_MULT_LCANCEL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IDELIC_NORM_VALUATION; RING_OF_INTEGERS; ISUM_LMUL;
    GROUP_ZPOW_MUL; GROUP_ZPOW_POW;
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP] THEN
  ASM_SMT_TAC[GROUP_ZPOW_ID; GROUP_POW_EQ_ID;
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP;
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS; DIVIDES_REFL;
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP]);;

let ABELIAN_GROUP_ZPOW_ISUM = prove
 (`!G (x:A) (f:K->int) s.
        abelian_group G /\ x IN group_carrier G /\ FINITE s
        ==> group_zpow G x (isum s f) =
            group_sum G s (\i. group_zpow G x (f i))`,
  SIMP_TAC[GROUP_SUM_ZPOW_EXPONENTS]);;

let IDELE_FROBENIUS_OUTSIDE_RESTRICTION = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' j g S S'
    (u:((C->complex)->complex)#
       ((C->bool)->(num->C->bool)#(num->C->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        number_field k' /\ number_field l' /\ ring_homomorphism(k',l') h' /\
        galois_extension(k',l') h' /\ abelian_group(galois_group(k',l') h') /\
        ring_homomorphism(k,k') j /\ ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a)) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k') P /\ ~(P = {ring_0 k'})
             ==> (P IN S' <=>
                  {a | a IN ring_carrier(ring_of_integers k) /\ j a IN P} IN
                  S)) /\
        u IN group_carrier(unit_group(adele_ring k'))
        ==> !y. y IN ring_carrier l
                ==> idele_frobenius_outside (k',l') h' S' u (g y) =
                    g(idele_frobenius_outside (k,l) h S
                       (idelic_norm (k,k') j u) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(k':C ring) /\ field(l':D ring) /\
    dedekind_domain(ring_of_integers(k':C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(D->D)->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tinj")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND o
    REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `(r:(D->D)->B->B)
     (idele_frobenius_outside (k':C ring,l':D ring) h' S'
       (u:((C->complex)->complex)#
          ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) =
    idele_frobenius_outside (k:A ring,l:B ring) h S (idelic_norm (k,k') j u)`
  (fun th -> X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[GSYM th] THEN
             FIRST_X_ASSUM MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[idele_frobenius_outside; GROUP_SUM]) THEN
  ABBREV_TAC
   `fb' = \P. frobenius_element (k':C ring,l':D ring) (h':C->D)
               (ring_of_integers l')
               (@Q. prime_ideal (ring_of_integers l') Q /\ IMAGE h' P SUBSET Q)`
  THEN
  ABBREV_TAC
   `fb = \p. frobenius_element (k:A ring,l:B ring) (h:A->B)
              (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q)`
  THEN
  ABBREV_TAC
   `vx = \P. finite_adele_valuation (ring_of_integers k') P
              (SND(u:((C->complex)->complex)#
                     ((C->bool)->(num->C->bool)#(num->C->bool)->bool)))`
  THEN
  ABBREV_TAC
   `c = \P. {a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P}`
  THEN
  ABBREV_TAC
   `e = \P. residue_degree (ring_of_integers k,ring_of_integers k')
             (j:A->C) P`
  THEN
  ABBREV_TAC
   `F' = {P | prime_ideal (ring_of_integers k') P /\
              ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S') /\
              ~((vx:(C->bool)->int) P = &0)}` THEN
  SUBGOAL_THEN `FINITE(F':(C->bool)->bool)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["F'"; "vx"] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ADELE_VALUATION_FINITE o CONJ
     (ASSUME `dedekind_domain(ring_of_integers(k':C ring))`)) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k') P /\
        ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S')
        ==> prime_ideal (ring_of_integers k) ((c:(C->bool)->A->bool) P) /\
            ~(c P = {ring_0 k}) /\ ~(c P IN S) /\
            (fb':(C->bool)->D->D) P IN
            group_carrier(galois_group(k',l') (h':C->D)) /\
            (fb:(A->bool)->B->B) (c P) IN
            group_carrier(galois_group(k,l) (h:A->B)) /\
            (r:(D->D)->B->B) (fb' P) =
            group_pow (galois_group(k,l) h) (fb (c P))
             ((e:(C->bool)->num) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(k':C ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k':C ring))})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P} =
      (c:(C->bool)->A->bool) P`
    ASSUME_TAC THENL [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `P:C->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((c:(C->bool)->A->bool) P IN S)` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `P:C->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN
    ABBREV_TAC
     `Q' = @Q. prime_ideal (ring_of_integers l') Q /\
               IMAGE (h':C->D) P SUBSET Q` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(fb':(C->bool)->D->D) P =
      frobenius_element (k':C ring,l':D ring) h' (ring_of_integers l') Q'`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fb'"; "Q'"] THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`; `Q':D->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ABBREV_TAC
     `Q0 = {z | z IN ring_carrier(ring_of_integers l) /\ (g:B->D) z IN Q'}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (h:A->B) ((c:(C->bool)->A->bool) P) SUBSET Q0`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["c"; "Q0"] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_HOMOMORPHISM_RING_OF_INTEGERS;
        RING_HOMOMORPHISM_IN_CARRIER;
        FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `(c:(C->bool)->A->bool) P`; `Q0:B->bool`]
      IDELE_FROBENIUS_OUTSIDE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P) =
      frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `(c:(C->bool)->A->bool) P`; `Q0:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "tinj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `frobenius_element (k',l') (h':C->D) (ring_of_integers l') Q'
       ((g:B->D) y)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `h':C->D`; `j:A->C`; `g:B->D`; `k:A ring`;
                   `l:B ring`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tinj" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers(k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> (fb:(A->bool)->B->B) p IN
            group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN EXPAND_TAC "fb" THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN F'
        ==> prime_ideal (ring_of_integers k') P /\
            ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S') /\
            ~((vx:(C->bool)->int) P = &0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "F'" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN F'
        ==> group_zpow (galois_group(k,l) (h:A->B))
             ((fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P))
             (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P) IN
            group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k':C ring,l':D ring) h' S'
     (u:((C->complex)->complex)#
        ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) =
    group_sum (galois_group(k',l') (h':C->D)) F'
     (\P. group_zpow (galois_group(k',l') h') ((fb':(C->bool)->D->D) P)
           ((vx:(C->bool)->int) P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[idele_frobenius_outside] THEN
    MAP_EVERY EXPAND_TAC ["F'"; "fb'"; "vx"] THEN
    ASM_SMT_TAC[GROUP_SUM_SUPERSET; GROUP_ZPOW_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k',l') (h':C->D)`;
                 `galois_group(k,l) (h:A->B)`; `r:(D->D)->B->B`;
                 `F':(C->bool)->bool`;
                 `\P. group_zpow (galois_group(k',l') (h':C->D))
                       ((fb':(C->bool)->D->D) P) ((vx:(C->bool)->int) P)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B)) F'
     (\P. group_zpow (galois_group(k,l) h)
           ((fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P))
           (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[o_THM; GROUP_HOMOMORPHISM_ZPOW;
     GROUP_ZPOW_MUL; GROUP_ZPOW_POW];
    ALL_TAC] THEN
  REWRITE_TAC[idele_frobenius_outside; idelic_norm] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B))
     {p | prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN S)}
     (\p. group_sum (galois_group(k,l) h)
           {P | P IN F' /\ (c:(C->bool)->A->bool) P = p}
           (\P. group_zpow (galois_group(k,l) h)
                 ((fb:(A->bool)->B->B) (c P))
                 (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (galois_group(k,l) (h:A->B))
       (IMAGE (c:(C->bool)->A->bool) F')
       (\p. group_sum (galois_group(k,l) h)
             {P | P IN F' /\ c P = p}
             (\P. group_zpow (galois_group(k,l) h)
                   ((fb:(A->bool)->B->B) (c P))
                   (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_IMAGE_GEN THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ_ID; IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IDELIC_NORM_VALUATION] THEN
  SUBGOAL_THEN
   `frobenius_element (k,l) (h:A->B) (ring_of_integers l)
     (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q) =
    (fb:(A->bool)->B->B) p`
  SUBST1_TAC THENL [EXPAND_TAC "fb" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_ZPOW_ISUM o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B))
     {P | P IN F' /\ (c:(C->bool)->A->bool) P = p}
     (\P. group_zpow (galois_group(k,l) h) ((fb:(A->bool)->B->B) p)
           (&(residue_degree (ring_of_integers k,ring_of_integers k')
               (j:A->C) P) *
            finite_adele_valuation (ring_of_integers k') P
             (SND(u:((C->complex)->complex)#
                    ((C->bool)->(num->C->bool)#(num->C->bool)->bool)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_EQ];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "c" THEN
      SET_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `P:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->C`; `k:A ring`; `k':C ring`; `p:A->bool`;
                 `P:C->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`;
                 `P:C->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:(C->bool)->A->bool) P = p` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((P:C->bool) IN S')` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers k') P
     (SND(u:((C->complex)->complex)#
            ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `~((P:C->bool) IN F' /\ (c:(C->bool)->A->bool) P = p)` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["F'"; "vx"] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS];
    REWRITE_TAC[INT_MUL_RZERO; GROUP_ZPOW_0]]);;

let IDELE_FROBENIUS_OUTSIDE_SUPERSET = prove
 (`!(k:A ring) (l:B ring) h S S'
    (x:adele).
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN S'
             ==> P IN S) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN S /\ ~(P IN S')
             ==> finite_adele_valuation (ring_of_integers k) P (SND x) = &0)
        ==> idele_frobenius_outside (k,l) h S x =
            idele_frobenius_outside (k,l) h S' x`,
  ASM_SMT_TAC[idele_frobenius_outside; GROUP_SUM_SUPERSET; RING_OF_INTEGERS;
    GROUP_ZPOW_0]);;
