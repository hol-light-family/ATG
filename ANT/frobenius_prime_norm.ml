(* ========================================================================= *)
(* Primes of degree one in the Frobenius density theorem. Dirichlet density  *)
(* only sees the prime ideals of degree one (Neukirch, Algebraic Number      *)
(* Theory, VII.13, after Definition 13.1; Lang, Algebraic Number Theory,     *)
(* VIII.4): in a number field k the nonzero primes P whose norm N(P) is not  *)
(* a prime number have density zero, so a set of primes and its subset of    *)
(* the primes of prime norm have the same density. For a Galois extension    *)
(* l / k of number fields with group G this sharpens the Frobenius density   *)
(* theorem of ANT/frobenius_density.ml: every a in G generates the same      *)
(* cyclic subgroup of G as the Frobenius element at a prime Q of l above a   *)
(* prime p of k of prime norm that is unramified in l and lies outside any   *)
(* given finite set of primes; in particular a is a power of that Frobenius  *)
(* element.                                                                  *)
(*                                                                           *)
(* Main results, for a number field k with O = ring_of_integers k and the    *)
(* ideal norm N, a number field l with h : k -> l Galois,                    *)
(* G = galois_group(k,l) h, a in G, and Frob_Q the Frobenius element         *)
(* frobenius_element (k,l) h (ring_of_integers l) Q:                         *)
(*   FPN_NONPRIME_NORM_DENSITY: a set of nonzero primes of O whose norms are *)
(*     not prime numbers has Dirichlet density 0                             *)
(*   FPN_PRIME_NORM_DENSITY: a set S of nonzero primes of O has density d    *)
(*     iff the set of the P in S with N(P) a prime number has density d      *)
(*   FPN_FROBENIUS_DENSITY: the nonzero primes p of O of prime norm that are *)
(*     unramified in l with <Frob_Q> = g <a> g^-1 for some Q above p and g   *)
(*     in G have the Dirichlet density #{t in G : <t> conjugate to <a>} / #G *)
(*   FPN_FROBENIUS_INFINITE: this set of primes is infinite                  *)
(*   FPN_FROBENIUS_CONJUGATE: for a nonzero prime p of O unramified in l,    *)
(*     <Frob_Q> = g <a> g^-1 for some Q above p and g in G iff               *)
(*     <Frob_Q> = <a> for some Q above p                                     *)
(*   FPN_FROBENIUS_GENERATOR: for a finite set S of primes of O there are a  *)
(*     nonzero prime p of prime norm outside S, unramified in l, and a prime *)
(*     Q above p with <Frob_Q> = <a>                                         *)
(*   NUMBER_FIELD_FROBENIUS_PRIME_NORM: for a finite set S of primes of O    *)
(*     there are a prime p of prime norm outside S, a prime Q above p with   *)
(*     ramification index 1 and n with a = Frob_Q^n                          *)
(*                                                                           *)
(* The nonzero primes of prime norm are those of residue degree one over Z   *)
(* (NUMBER_FIELD_PRIME_IDEAL_DEGREE_ONE of ANT/prime_split.ml). The norm of  *)
(* the zero ideal, the cardinality of an infinite ring, has no specified     *)
(* value: the statements name the condition p <> 0 where they give it, and   *)
(* in NUMBER_FIELD_FROBENIUS_PRIME_NORM the prime p is nonzero as soon as S  *)
(* contains the zero ideal.                                                  *)
(*                                                                           *)
(* Routes. For s > 1 the sum of N(P)^-s over a set of nonzero primes of      *)
(* nonprime norm is at most 2 [k:Q] (NUMBER_FIELD_NONPRIME_NORM_SERIES of    *)
(* ANT/frobenius_density.ml), which gives the density 0 by                   *)
(* HAS_DIRICHLET_DENSITY_LOG of ANT/dedekind_zeta.ml; the laws of density    *)
(* for disjoint unions and differences pass between S and its part of prime  *)
(* norm. The set of NUMBER_FIELD_FROBENIUS_DENSITY keeps its density when it *)
(* is cut down to prime norm, and the density is not 0 since <a> is          *)
(* conjugate to itself, so the set is infinite and not contained in a finite *)
(* set. For Q above an unramified p and g in G the Frobenius element at      *)
(* g^-1(Q) is g^-1 Frob_Q g (NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIME of       *)
(* ANT/nf_decomposition.ml), which generates g^-1 <Frob_Q> g; so             *)
(* <Frob_Q> = g <a> g^-1 gives the prime g^-1(Q) above p with the group <a>. *)
(* The elements of a finite cyclic group <x> are the powers x^n, n >= 0      *)
(* (FINITE_CYCLIC_SUBGROUP_EXPLICIT of Library/grouptheory.ml).              *)
(*                                                                           *)
(* Uses: Library/ringtheory.ml, Library/fieldtheory.ml (field extensions),   *)
(* Library/grouptheory.ml (cyclic subgroups, conjugation), Library/galois.ml *)
(* (Galois groups, FINITE_GALOIS_GROUP), Multivariate/realanalysis.ml (real  *)
(* series), ANT/ideal_norm.ml, ANT/numfield.ml, ANT/prime_split.ml           *)
(* (ramification_index), ANT/relative_split.ml (NUMBER_FIELD_TOWER_LAW,      *)
(* NUMBER_FIELD_HOMOMORPHIC_PREIMAGE), ANT/splitting_types.ml (unramified),  *)
(* ANT/decomposition.ml and ANT/nf_decomposition.ml (decomposition groups,   *)
(* Frobenius elements), ANT/dedekind_zeta.ml (Dirichlet densities and their  *)
(* laws) and ANT/frobenius_density.ml. Also Multivariate/transcendentals.ml  *)
(* (rpow).                                                                   *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/galois.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/numfield.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "Multivariate/transcendentals.ml";;

(* ------------------------------------------------------------------------- *)
(* The primes of nonprime norm have density zero.                            *)
(* ------------------------------------------------------------------------- *)

let FPN_NONPRIME_NORM_DENSITY = prove
 (`!(k:A ring) S.
        number_field k /\
        (!p. p IN S
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~prime(ideal_norm (ring_of_integers k) p))
        ==> has_dirichlet_density k S (&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DIRICHLET_DENSITY_LOG THEN
  EXISTS_TAC
   `&2 * &(extension_degree (subfield_generated k {},k) (I:A->A)):real` THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_NONPRIME_NORM_SERIES) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. &(if prime m then 0
           else CARD {p | p IN S /\
                          ideal_norm (ring_of_integers (k:A ring)) p = m}) /
         &m rpow s) =
    (\m. &(CARD {p | p IN S /\ ideal_norm (ring_of_integers k) p = m}) /
         &m rpow s)`
  SUBST1_TAC THENL
   [ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MESON[CARD_CLAUSES]
     `(s:(A->bool)->bool) = {} ==> CARD s = 0`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[]]);;

let FPN_PRIME_NORM_DENSITY = prove
 (`!(k:A ring) S d.
        number_field k /\
        S SUBSET
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
        ==> (has_dirichlet_density k
              {P | P IN S /\ prime(ideal_norm (ring_of_integers k) P)} d <=>
             has_dirichlet_density k S d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{P | P IN S /\ ~prime(ideal_norm (ring_of_integers (k:A ring)) P)}`]
   FPN_NONPRIME_NORM_DENSITY) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `{P | P IN S /\ prime(ideal_norm (ring_of_integers (k:A ring)) P)}`;
      `{P | P IN S /\ ~prime(ideal_norm (ring_of_integers (k:A ring)) P)}`;
      `d:real`; `&0:real`] HAS_DIRICHLET_DENSITY_DISJOINT_UNION) THEN
    ASM_REWRITE_TAC[REAL_ADD_RID] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `S:(A->bool)->bool`;
      `{P | P IN S /\ ~prime(ideal_norm (ring_of_integers (k:A ring)) P)}`;
      `d:real`; `&0:real`] HAS_DIRICHLET_DENSITY_DIFF_SUBSET) THEN
    ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
    ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius density theorem for the primes of prime norm.               *)
(* ------------------------------------------------------------------------- *)

let FPN_FROBENIUS_DENSITY = prove
 (`!(h:A->B) k l a.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h)
        ==> has_dirichlet_density k
             {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime(ideal_norm (ring_of_integers k) p) /\
                  unramified (ring_of_integers k,ring_of_integers l) h p /\
                  ?Q g. prime_ideal (ring_of_integers l) Q /\
                        IMAGE h p SUBSET Q /\
                        g IN group_carrier(galois_group(k,l) h) /\
                        group_carrier
                         (subgroup_generated (galois_group(k,l) h)
                          {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                        IMAGE (group_conjugation (galois_group(k,l) h) g)
                         (group_carrier
                          (subgroup_generated (galois_group(k,l) h) {a}))}
             (&(CARD {t | t IN group_carrier(galois_group(k,l) h) /\
                          ?g. g IN group_carrier(galois_group(k,l) h) /\
                              group_carrier
                               (subgroup_generated (galois_group(k,l) h)
                                {t}) =
                              IMAGE (group_conjugation (galois_group(k,l) h) g)
                               (group_carrier
                                (subgroup_generated (galois_group(k,l) h)
                                 {a}))}) /
              &(CARD(group_carrier(galois_group(k,l) h))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE;
                  GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_FROBENIUS_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) FPN_PRIME_NORM_DENSITY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

let FPN_FROBENIUS_INFINITE = prove
 (`!(h:A->B) k l a.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h)
        ==> INFINITE
             {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime(ideal_norm (ring_of_integers k) p) /\
                  unramified (ring_of_integers k,ring_of_integers l) h p /\
                  ?Q g. prime_ideal (ring_of_integers l) Q /\
                        IMAGE h p SUBSET Q /\
                        g IN group_carrier(galois_group(k,l) h) /\
                        group_carrier
                         (subgroup_generated (galois_group(k,l) h)
                          {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                        IMAGE (group_conjugation (galois_group(k,l) h) g)
                         (group_carrier
                          (subgroup_generated (galois_group(k,l) h) {a}))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field k /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FPN_FROBENIUS_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] HAS_DIRICHLET_DENSITY_INFINITE)) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:(B->B)group))` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_OF_NUM_EQ; CARD_EQ_0;
    FINITE_RESTRICT; GROUP_CARRIER_NONEMPTY; GSYM MEMBER_NOT_EMPTY;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[GROUP_ID; IMAGE_GROUP_CONJUGATION_BY_ID;
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A prime above p at which the Frobenius element generates <a>.             *)
(* ------------------------------------------------------------------------- *)

let FPN_FROBENIUS_CONJUGATE = prove
 (`!(h:A->B) k l a p.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        unramified (ring_of_integers k,ring_of_integers l) h p
        ==> ((?Q g. prime_ideal (ring_of_integers l) Q /\
                    IMAGE h p SUBSET Q /\
                    g IN group_carrier(galois_group(k,l) h) /\
                    group_carrier
                     (subgroup_generated (galois_group(k,l) h)
                       {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                    IMAGE (group_conjugation (galois_group(k,l) h) g)
                     (group_carrier
                       (subgroup_generated (galois_group(k,l) h) {a}))) <=>
             (?Q. prime_ideal (ring_of_integers l) Q /\
                  IMAGE h p SUBSET Q /\
                  group_carrier
                   (subgroup_generated (galois_group(k,l) h)
                     {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                  group_carrier
                   (subgroup_generated (galois_group(k,l) h) {a})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  SUBGOAL_THEN
   `!z:B->B. group_carrier(subgroup_generated G {z}) SUBSET group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]; ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[GROUP_ID; IMAGE_GROUP_CONJUGATION_BY_ID]] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` (X_CHOOSE_THEN `g:B->B`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `group_carrier(G:(B->B)group)`;
    `p:A->bool`; `Q:B->bool`; `group_inv G (g:B->B)`]
   NUMBER_FIELD_FROBENIUS_CONJUGATE_PRIME) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; GROUP_INV] THEN STRIP_TAC THEN
  EXISTS_TAC `IMAGE (group_inv G (g:B->B)) Q` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q IN
    group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
    ASM_SMT_TAC[unramified];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_SUBGROUP_GENERATED_SING; GROUP_INV;
               IMAGE_GROUP_CONJUGATION_BY_INV;
               IMAGE_GROUP_CONJUGATION_SUBSET]);;

let FPN_FROBENIUS_GENERATOR = prove
 (`!(h:A->B) k l a S.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h) /\ FINITE S
        ==> ?p Q. prime_ideal (ring_of_integers k) p /\
                  ~(p = {ring_0 k}) /\ ~(p IN S) /\
                  prime(ideal_norm (ring_of_integers k) p) /\
                  unramified (ring_of_integers k,ring_of_integers l) h p /\
                  prime_ideal (ring_of_integers l) Q /\
                  IMAGE h p SUBSET Q /\
                  group_carrier
                   (subgroup_generated (galois_group(k,l) h)
                     {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                  group_carrier
                   (subgroup_generated (galois_group(k,l) h) {a})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FPN_FROBENIUS_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(A->bool)->bool` o MATCH_MP
   (MESON[INFINITE; FINITE_SUBSET; SUBSET]
     `INFINITE s ==> !t:(A->bool)->bool. FINITE t
                     ==> ?x. x IN s /\ ~(x IN t)`)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL FPN_FROBENIUS_CONJUGATE) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the Galois group is a power of the Frobenius element at  *)
(* a prime above a prime of prime norm outside a given finite set.           *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FROBENIUS_PRIME_NORM = prove
 (`!(h:A->B) k l a S.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h) /\ FINITE S
        ==> ?p Q n. prime_ideal (ring_of_integers k) p /\ ~(p IN S) /\
                    prime(ideal_norm (ring_of_integers k) p) /\
                    prime_ideal (ring_of_integers l) Q /\
                    IMAGE h p SUBSET Q /\
                    ramification_index
                      (ring_of_integers k,ring_of_integers l) h Q = 1 /\
                    a = group_pow (galois_group(k,l) h)
                          (frobenius_element (k,l) h (ring_of_integers l) Q)
                          n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FPN_FROBENIUS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (X_CHOOSE_THEN `Q:B->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B) Q = 1`
  ASSUME_TAC THENL [ASM_MESON_TAC[unramified]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  ABBREV_TAC `G = galois_group(k,l) (h:A->B)` THEN
  ABBREV_TAC
   `fr = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
  SUBGOAL_THEN `(a:B->B) IN group_carrier(subgroup_generated G {fr})`
  MP_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GENERATED_INC];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_CYCLIC_SUBGROUP_EXPLICIT; FINITE_SUBSET;
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; FINITE_GALOIS_GROUP;
      NUMBER_FIELD_TOWER_LAW; GALOIS_IMP_FIELD_EXTENSION; field_extension;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;
