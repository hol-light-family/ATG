(* ========================================================================= *)
(* Local reciprocity for the carry classes of a cyclic extension of number   *)
(* fields.                                                                   *)
(*                                                                           *)
(* Let l/k be a Galois extension of number fields whose group G is cyclic    *)
(* with generator s, a(p) a prime of l chosen above each nonzero prime p of  *)
(* k, and u p classes in H^2 of the completion of l at a(p) over its         *)
(* decomposition group, each described in an algebraic closure of that       *)
(* completion by the carry class of a Frobenius coset and a uniformizer.     *)
(* IDELE_CARRY_LOCAL_RECIPROCITY: every Artin map art of l/k satisfies local *)
(* reciprocity for carry classes: when the coordinate at a(p) of the carry   *)
(* class of b in k^x is (u p)^m, then art of the idele (b at p, 1 elsewhere) *)
(* is s^((|G| DIV |D_(a p)|) m). The coordinate of a carry class is the      *)
(* carry class of a power sg of s that generates D_W, at the component       *)
(* (IDELE_COHOMOLOGY_CARRY_COORDINATE); the class u p with the data of the   *)
(* antecedent is the class of H^2(D_W,L_W^x) that corresponds to the         *)
(* fundamental class of the completion L_W over K_p (LOCU_BRIDGE); and when  *)
(* the carry class of sg and b is the m-th power of that class, the Artin    *)
(* element of the idele (b at p, 1 elsewhere) is sg^m                        *)
(* (IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS, FLT/idelic_artin_local.ml). For on   *)
(* the ideles concentrated at p the Artin map is the Artin map of the        *)
(* completions (IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP, by the uniqueness of the   *)
(* local Artin map of an abelian extension,                                  *)
(* LOCAL_EXTENSION_ARTIN_MAP_UNIQUE, at the completion of the cyclotomic     *)
(* enlargement l(z) of CYCLOTOMIC_ENLARGEMENT_SETUP), and the Artin map of a *)
(* cyclic extension of local fields is given by carry classes                *)
(* (LOCAL_EXTENSION_ARTIN_MAP_CARRY).                                        *)
(*                                                                           *)
(* The local theory enters as theorems: the description of the classes u p   *)
(* by the fundamental class of the extension of the completions              *)
(* (LOCU_BRIDGE), and the Artin map of an extension of local fields          *)
(* (ANT/local_extension_reciprocity.ml).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 25 theorems of this file are kept.   *)

let idele_invariant_cyclic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ideleclass_reciprocity.ml";;
type_invention_error := false;;
needs "FLT/idelic_compositum.ml";;
type_invention_error := false;;
type_invention_error := idele_invariant_cyclic_saved_tie;;

let idele_invariant_cyclic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* Before the needs line of FLT/idelic_artin_local.ml stand the older files
   that it needs and that no earlier line loads, each behind the priority
   calls and the flag under which it is to be read; behind them the
   priorities and the flag are set back to those of this place. *)
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "ANT/local_reciprocity.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/idelic_artin_local.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cyclic groups: the power of a generator that generates a subgroup.        *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_POWER_GENERATOR = prove
 (`!G (s:K) H.
        FINITE(group_carrier G) /\ s IN group_carrier G /\
        subgroup_generated G {s} = G /\ H subgroup_of G
        ==> ~(CARD H = 0) /\
            (CARD(group_carrier G) DIV CARD H) * CARD H =
              CARD(group_carrier G) /\
            subgroup_generated G
             {group_pow G s (CARD(group_carrier G) DIV CARD H)} =
            subgroup_generated G H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = CARD(group_carrier(G:K group))` THEN
  MP_TAC(ISPECL [`G:K group`; `H:K->bool`; `s:K`]
    SUBGROUP_OF_FINITE_CYCLIC_GROUP) THEN
  ASM_SMT_TAC[CARD_CYCLIC_POWER_SUBGROUP; DIVIDES_DIV_MULT; DIV_MULT;
    SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED; CARD_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements in decomposition groups.                               *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ARITHMETIC_FROBENIUS_EXISTS = prove
 (`!(h:A->B) k l P W.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> ?ph. ph IN group_carrier(decomposition_group(k,l) h W) /\
                 !x. x IN ring_carrier(ring_of_integers l)
                     ==> ring_sub l (ph x)
                          (ring_pow l x (ideal_norm (ring_of_integers k) P))
                         IN W`,
  ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE]);;

(* ------------------------------------------------------------------------- *)
(* Local reciprocity for the carry classes: the coordinate of a carry class  *)
(* and the reciprocity statement.                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_COHOMOLOGY_CARRY_COORDINATE = prove
 (`!k l (h:A->B) W s b.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier (galois_group(k,l) (h:A->B)) /\ subgroup_generated
          (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
        prime_ideal (ring_of_integers l) W /\ ~(W = {ring_0 l}) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> (group_compatible_cohomology_map
             (decomposition_group(k,l) (h:A->B) W)
             (unit_group (fraction_ring(adic_completion_ring
                                        (ring_of_integers (l:B ring)) W)),\n
              x. group_zpow (unit_group
                             (fraction_ring(adic_completion_ring
                                            (ring_of_integers (l:B ring)) W)))
                                              x
              n) (\f y. adic_completion_field_hom
                  (ring_of_integers (l:B ring),ring_of_integers l) f W W y) 2
              (\f:B->B. f) (\y:adele_b. SND y W)
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l)
              (right_coset
                (subgroup_generated
                 (FST(group_cochains (galois_group(k,l) (h:A->B))
                      (unit_group (l:B ring),\n x. group_zpow
                       (unit_group l) x n) 2))
                  (group_cocycles (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2))
                (group_coboundaries (galois_group(k,l) (h:A->B))
                 (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                 (\f:B->B y. f y) 2)
                (group_carry_cocycle (galois_group(k,l) (h:A->B))
                 (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                 s (h b))))) =
            right_coset
             (subgroup_generated
              (FST(group_cochains (decomposition_group(k,l) (h:A->B) W)
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)),
                    \n x. group_zpow
                    (unit_group (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W))) x n) 2))
               (group_cocycles (decomposition_group(k,l) (h:A->B) W)
                (unit_group (fraction_ring(adic_completion_ring
                                           (ring_of_integers (l:B ring)) W)),\n
                 x. group_zpow (unit_group
                                (fraction_ring(adic_completion_ring
                                               (ring_of_integers (l:B ring))
                                               W))) x n)
                (\f y. adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l) f W W y) 2))
             (group_coboundaries (decomposition_group(k,l) (h:A->B) W)
              (unit_group (fraction_ring(adic_completion_ring
                                         (ring_of_integers (l:B ring)) W)),\n
               x. group_zpow (unit_group
                              (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)))
               x n) (\f y. adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers
                      l) f W W y) 2)
             (group_carry_cocycle (decomposition_group(k,l) (h:A->B) W)
              (unit_group (fraction_ring(adic_completion_ring
                                         (ring_of_integers (l:B ring)) W)),\n
               x. group_zpow (unit_group
                              (fraction_ring(adic_completion_ring
                                             (ring_of_integers
                                              (l:B ring)) W))) x n)
               (group_pow (galois_group(k,l) (h:A->B)) s
                (CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                                   CARD(group_carrier
                                        (decomposition_group(k,l) (h:A->B)
                                          W))))
               (SND (adele_map l (h b)) W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier (galois_group(k,l) (h:A->B))) = 0)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_IDELES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_GALOIS_UNIT_GROUP) THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n)) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_INTEGER_RING; GROUP_MODULE_ACTION;
     GROUP_HOMOMORPHISM_UNIT_GROUP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring (galois_group(k,l) (h:A->B))
    ((unit_group (l:B ring),\n x. group_zpow (unit_group l) x n),
     (unit_group(adele_ring (l:B ring)),\n x. group_zpow
      (unit_group(adele_ring l)) x n))
     ((\f:B->B y. f y),(adele_transport (l:B ring,l))) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_module_homomorphism; UNIT_GROUP; IN_ELIM_THM; ADELE_GALOIS_ACTION;
      RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the invariant unit h b and its carry cocycle *)
  SUBGOAL_THEN
   `(h:A->B) b IN group_invariants (galois_group(k,l) (h:A->B))
    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
    (\f:B->B y. f y)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`; `s:B->B`;
                 `(h:A->B) b`] GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)`;
                 `(\f:B->B y. f y)`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`; `adele_map (l:B ring)`; `2`]
                   GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
    (ASSUME `group_carry_cocycle (galois_group(k,l) (h:A->B))
             (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n) s
             ((h:A->B) b) IN
             group_cocycles (galois_group(k,l) (h:A->B))
               (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
               (\f:B->B y. f y) 2`)]) THEN
  (* the image cocycle is the carry cocycle of adele_map l (h b) *)
  SUBGOAL_THEN
   `group_cochain_map (galois_group(k,l) (h:A->B)) 2 (adele_map (l:B ring))
     (group_carry_cocycle (galois_group(k,l) (h:A->B))
      (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n) s
      ((h:A->B) b)) =
    group_carry_cocycle (galois_group(k,l) (h:A->B))
      (unit_group(adele_ring (l:B ring)),\n x. group_zpow
       (unit_group(adele_ring l)) x n) s (adele_map l (h b))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_cochain_map; group_carry_cocycle] THEN
    ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; UNIT_GROUP; RING_HOMOMORPHISM_1;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 -> ASSUME_TAC
   (MATCH_MP GROUP_MODULE_HOMOMORPHISM_INVARIANTS (CONJ th1 th2)))) THEN
  MP_TAC(ISPECL [`integer_ring`; `(galois_group(k,l) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`; `s:B->B`;
                 `adele_map l ((h:A->B) b)`] GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the coordinate map on the class *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `2`]
    LOCAL_COORDINATE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(decomposition_group(k,l) (h:A->B) W)`;
                 `(galois_group(k,l) (h:A->B))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(adele_transport (l:B ring,l))`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)))
                   x n)`; `(\f y. adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers l) f
                              W
                            W y)`; `\f:B->B. f`; `\y:adele_b. SND y W`;
                 `2`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
    (ASSUME `group_carry_cocycle (galois_group(k,l) (h:A->B))
             (unit_group(adele_ring (l:B ring)),\n x. group_zpow
              (unit_group(adele_ring l)) x n) s (adele_map l ((h:A->B) b)) IN
             group_cocycles (galois_group(k,l) (h:A->B))
               (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                (unit_group(adele_ring l)) x n)
               (adele_transport (l:B ring,l)) 2`)]) THEN
  AP_TERM_TAC THEN
  (* D_W is generated by s^t *)
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `group_carrier (decomposition_group(k,l) (h:A->B) W)`]
    CYCLIC_SUBGROUP_POWER_GENERATOR) THEN
  ASM_SIMP_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
                  CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))`;
                 `(unit_group(adele_ring (l:B ring)),\n x. group_zpow
                   (unit_group(adele_ring l)) x n)`;
                 `(unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring)) W)),
                   \n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                                W)))
                   x n)`; `\y:adele_b. SND y W`; `adele_map l ((h:A->B) b)`]
                   GROUP_CARRY_COCYCLE_POWER_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[decomposition_group] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[divides];
      ASM_SIMP_TAC[UNIT_GROUP; adele_ring; PROD_RING; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM;
        RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[decomposition_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED]);;

let IDELE_CARRY_LOCAL_RECIPROCITY = prove
 (`!k:A ring l:B ring h (a:(A->bool)->(B->bool))
   (art:adele->B->B) s
    (c:(A->bool)->(adic_number_b#num)ring) phi u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        s IN group_carrier (galois_group(k,l) (h:A->B)) /\ subgroup_generated
          (galois_group(k,l) (h:A->B)) {s} = (galois_group(k,l) (h:A->B)) /\
        group_homomorphism(unit_group(adele_ring k),
                           (galois_group(k,l) (h:A->B))) art /\
        (!x. x IN principal_ideles k ==> art x = group_id
         (galois_group(k,l) (h:A->B))) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                  ==> group_carrier(inertia_group(k,l) h
                                     (ring_of_integers l) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,l) h S x) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
               p SUBSET a p) /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  prime_ideal (ring_of_integers l) (a p) /\ IMAGE h
                    p SUBSET (a p) /\
                  algebraically_closed_field (c p) /\
                  ring_monomorphism((fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) (a
                                                     p))),
                                    (c p)) (phi p) /\
                  algebraic_extension((fraction_ring(adic_completion_ring
                                                     (ring_of_integers k) p)),
                                      (c p)) ((phi p) o
                                              (adic_completion_field_hom
                                               (ring_of_integers k,
                                                ring_of_integers l) h
                                               p (a p))) /\
                  (u p) IN group_carrier(FST(group_cohomology
                                             (decomposition_group(k,l) h (a p))
                                             (unit_group
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p))),\n x.
                                      group_zpow (unit_group
                                      (fraction_ring(adic_completion_ring
                                      (ring_of_integers l) (a p)))) x n) (\f y.
                                      adic_completion_field_hom
                                      (ring_of_integers l,ring_of_integers l) f
                                      (a p) (a p) y) 2)) /\
                  (?s t. s IN group_carrier
                   (quotient_group
                    (galois_group((fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) p)),(c
                                                   p))
                     ((phi p) o (adic_completion_field_hom
                                 (ring_of_integers k,ring_of_integers l) h p
                                 (a p))))
                    (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))) /\
                         (!g x. g IN s /\ x IN ring_carrier (c p) /\
                                ring_pow (c p) x
                                  ((CARD(ring_carrier(quotient_ring
                                                      (ring_of_integers k) p)))
                                   EXP CARD(group_carrier
                                            (decomposition_group(k,l) h
                                             (a p))) - 1) =
                                ring_1 (c p)
                                ==> g x = ring_pow (c p) x
                                  (CARD(ring_carrier(quotient_ring
                                                     (ring_of_integers k)
                                                     p)))) /\
                         t IN p /\
                         ideal_valuation (ring_of_integers k) p
                          (ideal_generated (ring_of_integers k) {t}) = 1 /\
                         group_continuous_compatible_cohomology_map
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p)))) (unit_group
                             (c p),\n x. group_zpow (unit_group (c p)) x n)
                           (\f x. f x) 2 (\g. @f. f IN group_carrier
                                          (decomposition_group(k,l) h (a p)) /\
                      !y. y IN ring_carrier
                        (fraction_ring(adic_completion_ring
                                       (ring_of_integers l) (a p)))
                          ==> (phi p)(adic_completion_field_hom
                                   (ring_of_integers l,ring_of_integers l) f
                                     (a p) (a p) y) =
                              g((phi p) y)) (phi p) (u p) =
                         group_continuous_inflation
                           (galois_group((fraction_ring(adic_completion_ring
                                                        (ring_of_integers k)
                                                        p)),(c p)) ((phi p) o
                           (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                            (krull_topology((fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)),(c p)) ((phi p) o
                             (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers l) h p (a p))))
                           (group_carrier(galois_group((subfield_generated (c
                             p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I))
                         (unit_group (c p),\n x. group_zpow (unit_group (c p))
                           x
                          n) (\f x. f x) 2
                           (right_coset
                             (subgroup_generated
                              (FST(group_cochains
                                   (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) 2))
                               (group_cocycles (quotient_group
                             (galois_group((fraction_ring(adic_completion_ring
                               (ring_of_integers k) p)),(c p)) ((phi p) o
                               (adic_completion_field_hom (ring_of_integers
                               k,ring_of_integers l) h p (a p))))
                               (group_carrier(galois_group((subfield_generated
                               (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                                 (group_quotient_action (\f x. f x)) 2))
                             (group_coboundaries
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n)
                               (group_quotient_action (\f x. f x)) 2)
                             (group_carry_cocycle
                              (quotient_group
                              (galois_group((fraction_ring(adic_completion_ring
                                                            (ring_of_integers
                                                              k)
                                                            p)),(c p)) ((phi
                                                                         p) o
                               (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers l) h p (a p))))
                                (group_carrier(galois_group((subfield_generated
                                 (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                         (subgroup_generated (unit_group (c p))
                (group_invariants
                  (subgroup_generated
                   (galois_group((fraction_ring(adic_completion_ring
                                                (ring_of_integers k) p)),(c p))
                    ((phi p) o (adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h p
                                (a p))))
                   (group_carrier(galois_group((subfield_generated (c p)
                 (IMAGE ((phi p) o
                         (adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p)))
                  (ring_carrier (fraction_ring(adic_completion_ring
                                               (ring_of_integers k) p))) UNION
                  {x | x IN ring_carrier (c p) /\
                       ring_pow (c p) x
                         ((CARD(ring_carrier(quotient_ring (ring_of_integers k)
                                             p))) EXP CARD(group_carrier
                                    (decomposition_group(k,l) h (a p))) - 1) =
                       ring_1 (c p)})),(c p)) I)))
                  (unit_group (c p),\n x. group_zpow (unit_group (c p)) x n)
                    (\f x. f x)),
              \n x. group_zpow (unit_group (c p)) x n) s
                ((phi p)((adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h p (a p))
                         (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) p) a}
                (adic_completion_ring_map (ring_of_integers k) p t))))))))
        ==> !b p m. b IN ring_carrier k /\ ~(b = ring_0 k) /\ p IN
          {p | prime_ideal (ring_of_integers (k:A ring)) p /\
           ~(p = {ring_0 k})} /\
                 (group_compatible_cohomology_map
                  (decomposition_group(k,l) (h:A->B) (a p))
                  (unit_group (fraction_ring(adic_completion_ring
                                             (ring_of_integers (l:B ring))
                                             (a p))),\n x. group_zpow
                   (unit_group (fraction_ring(adic_completion_ring
                                              (ring_of_integers (l:B ring))
                                              (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2
              (\f:B->B. f) (\y:adele_b. SND y (a p))
                (group_cohomology_map (galois_group(k,l) (h:A->B))
                 (unit_group(adele_ring (l:B ring)),\n x. group_zpow
                  (unit_group(adele_ring l)) x n) (adele_transport (l:B
                    ring,l))
                 2 (adele_map l) (right_coset
                                  (subgroup_generated
                                   (FST(group_cochains
                                        (galois_group(k,l) (h:A->B))
                                        (unit_group (l:B ring),\n x. group_zpow
                                         (unit_group l) x n) 2))
                   (group_cocycles (galois_group(k,l) (h:A->B))
                    (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                    (\f:B->B y. f y) 2))
                  (group_coboundaries (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                   (\f:B->B y. f y) 2)
                  (group_carry_cocycle (galois_group(k,l) (h:A->B))
                   (unit_group (l:B ring),\n x. group_zpow (unit_group l) x n)
                     s
                   ((h:A->B) b))))) =
                 group_zpow (FST (group_cohomology
                                  (decomposition_group(k,l) (h:A->B) (a p))
                                  (unit_group
                                   (fraction_ring(adic_completion_ring
                                                  (ring_of_integers (l:B ring))
                                                  (a p))),\n x. group_zpow
                                   (unit_group
                                    (fraction_ring(adic_completion_ring
                                                   (ring_of_integers (l:B
                                                     ring))
                                                   (a p)))) x n) (\f
                                    y. adic_completion_field_hom
                                      (ring_of_integers
                                      (l:B ring),ring_of_integers l) f (a p)
                                      (a p) y) 2)) (u p) m
                 ==> art (ring_1(infinite_adele_ring k),
              RESTRICTION {p | prime_ideal (ring_of_integers (k:A ring)) p /\
                           ~(p = {ring_0 k})}
               (\Q. if Q = p then SND(adele_map k b) p
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q)))) =
                                                group_zpow (galois_group(k,l)
                                                            (h:A->B)) s
                                                (&(CARD(group_carrier
                                                        (galois_group(k,l)
                                                         (h:A->B))) DIV
                                                   CARD(group_carrier
                                                        (decomposition_group(k,
                                                                             l)
                                                         (h:A->B) (a p)))) *
                                                 m)`,
  (* phi is a constant (Euler's function): the bound phi is renamed phl *)
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:(A->bool)->(B->bool)`;
    `art:adele->B->B`; `s:B->B`; `c:(A->bool)->(adic_number_b#num)ring`;
    `phl:(A->bool)->adic_number_b-> adic_number_b#num`;
    `u:(A->bool)->((num->B->B)-> adic_number_b)->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `FINITE(group_carrier (galois_group(k,l) (h:A->B)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[cyclic_group] THEN EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  (* the local data at W = a p *)
  FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check
              (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "algebraically_closed_field")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "LOCW")] THEN
  ABBREV_TAC `W = (a:(A->bool)->(B->bool)) p` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers l) W /\ IMAGE (h:A->B) p SUBSET
    W`
  STRIP_ASSUME_TAC THENL
  [USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the coordinate of the carry class is the local carry class of
     s^(|G|/|D_W|); the abbreviations t and sg below fold it *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`; `s:B->B`;
    `b:A`]
    IDELE_COHOMOLOGY_CARRY_COORDINATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  (* sg = s^t generates D_W *)
  SUBGOAL_THEN `group_carrier (decomposition_group(k,l) (h:A->B) W) subgroup_of
                (galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`(galois_group(k,l) (h:A->B))`; `s:B->B`;
                 `group_carrier (decomposition_group(k,l) (h:A->B) W)`]
    CYCLIC_SUBGROUP_POWER_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k,l) (h:A->B))
    (group_carrier (decomposition_group(k,l) (h:A->B) W)) =
    (decomposition_group(k,l) (h:A->B) W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `t = CARD(group_carrier (galois_group(k,l) (h:A->B))) DIV
              CARD(group_carrier (decomposition_group(k,l) (h:A->B) W))` THEN
  ABBREV_TAC `sg = group_pow (galois_group(k,l) (h:A->B)) s t` THEN
  SUBGOAL_THEN
   `sg IN group_carrier (decomposition_group(k,l) (h:A->B) W) /\
    subgroup_generated (decomposition_group(k,l) (h:A->B) W) {sg} =
    (decomposition_group(k,l) (h:A->B) W)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(decomposition_group(k,l) (h:A->B) W) = subgroup_generated
                  (galois_group(k,l) (h:A->B)) {sg}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SUBSET_REFL] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[IN_SING; SING_SUBSET] THEN EXPAND_TAC "sg" THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  (* the class u p is the class that corresponds to the fundamental class
     of the completion of l at W over the completion of k at p *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `W:B->bool`;
    `(c:(A->bool)->(adic_number_b#num)ring) p`;
    `(phl:(A->bool)->adic_number_b-> adic_number_b#num) p`;
    `(u:(A->bool)->((num->B->B)-> adic_number_b)->bool) p`] LOCU_BRIDGE) THEN
  REWRITE_TAC[locu_h2; locu_carry; locu_data; locu_class_eq] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]);
    USE_THEN "LOCW" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "adele_map")) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carry_cocycle")) (concl th))) THEN
  ASM_REWRITE_TAC[locu_class] THEN DISCH_TAC THEN
  (* the Artin element of the idele b at p from the carry class at W *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `art:adele->B->B`;
    `p:A->bool`; `W:B->bool`; `sg:B->B`; `b:A`; `m:int`]
   IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[decomposition_group; GROUP_ZPOW_SUBGROUP_GENERATED; GROUP_ZPOW_MUL;
    GROUP_ZPOW_POW]);;

the_interface := idele_invariant_cyclic_saved_interface;;
type_invention_error := idele_invariant_cyclic_saved_tie;;
