(* ========================================================================= *)
(* The idelic Artin map of a cyclic extension of number fields at a prime is *)
(* the Artin map of the completions.                                         *)
(*                                                                           *)
(* Let l/k be a cyclic extension of number fields with an idelic Artin map   *)
(* art (a homomorphism of the ideles of k to the Galois group that is        *)
(* trivial on the principal ideles and is the Frobenius map on the ideles    *)
(* adjusted for a modulus), P a nonzero prime of k, W a prime of l over P,   *)
(* K_P and L_W the completions. IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP: for a in   *)
(* K_P^x the Artin element of the idele (a at P, 1 elsewhere) lies in the    *)
(* decomposition group of W, and its map of completions is the Artin element *)
(* of a for the extension L_W of the local field K_P                         *)
(* (local_extension_artin_map, ANT/local_extension_reciprocity.ml).          *)
(*                                                                           *)
(* The proof is by the uniqueness of the local Artin map of an abelian       *)
(* extension (LOCAL_EXTENSION_ARTIN_MAP_UNIQUE): a homomorphism f of the     *)
(* units of the local field into the Galois group is the Artin map if, for a *)
(* root of unity z of order r prime to the residue cardinality q with        *)
(* s^m = 1 whenever q^m == 1 (mod r), every uniformizer acts on z by         *)
(* z |-> z^q and the norms from every intermediate field act trivially on    *)
(* that field. IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP states this for an *)
(* abelian extension N/k and the map c |-> art(c at P): the norm condition   *)
(* holds always (IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE: a norm from an    *)
(* intermediate field m of the completion is the product of the conjugates   *)
(* over the cosets of the subgroup of the decomposition group that fixes m,  *)
(* and the Artin map sends such products into that subgroup). The cyclotomic *)
(* enlargement N = l(z) of l (CYCLOTOMIC_ENLARGEMENT_SETUP) has the other    *)
(* two properties (IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT): k(z) is    *)
(* cyclic and unramified over P, so a uniformizer is sent to the Frobenius   *)
(* element, which raises z to the power N(P)                                 *)
(* (IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY), and the order of the  *)
(* decomposition group of k(z) is the order of N(P) modulo r and kills the   *)
(* decomposition group of N. The tower rule of the local Artin map           *)
(* (LOCAL_EXTENSION_ARTIN_MAP_TOWER) brings the result from the completion   *)
(* of N down to L_W.                                                         *)
(*                                                                           *)
(* IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS is the form for carry classes: for a   *)
(* generator sg of the decomposition group D of W and b in k^x, if the carry *)
(* class of sg and of the image of b in L_W, in H^2(D,L_W^x), is the m-th    *)
(* power of the class that corresponds to the fundamental class of L_W over  *)
(* K_P, then art of the idele (b at P, 1 elsewhere) is sg^m (the carry       *)
(* formula LOCAL_EXTENSION_ARTIN_MAP_CARRY, transported along the            *)
(* isomorphism of D with the Galois group of L_W over K_P).                  *)
(*                                                                           *)
(* At the top: a uniformizer of the field of fractions of a complete         *)
(* discrete valuation ring with finite residue field has valuation 1         *)
(* (LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION); the images under a group     *)
(* isomorphism of chosen representatives of the left cosets of the preimage  *)
(* of a subgroup form a left transversal of the subgroup                     *)
(* (GROUP_ISOMORPHISM_COSET_TRANSVERSAL); the carry cocycle and the carry    *)
(* class of a generator of a finite cyclic group pull back along an          *)
(* isomorphism to those of the preimage (GROUP_CARRY_COCYCLE_ISOMORPHISM,    *)
(* GROUP_CARRY_CLASS_ISOMORPHISM).                                           *)
(* ========================================================================= *)

let idelic_artin_local_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/idelic_local_norms.ml";;
type_invention_error := false;;
needs "ANT/local_extension_reciprocity.ml";;
type_invention_error := idelic_artin_local_saved_tie;;

let idelic_artin_local_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Names for the types of the elements of the completions: of a field of     *)
(* type A, B, D and of a subfield of the complex numbers. They are removed   *)
(* at the end of the file.                                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ncpl",`:(num->D->bool)#(num->D->bool)->bool`);;
new_type_abbrev("ccpl",`:(num->complex->bool)#(num->complex->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* In the field of fractions of a complete discrete valuation ring r with    *)
(* finite residue field, a uniformizer of the local field has valuation 1 at *)
(* the maximal ideal of r.                                                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION = prove
 (`!(r:A ring) m t.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        local_uniformizer (fraction_ring r) t
        ==> dedekind_valuation (r,fraction_ring r)
              (ring_fractionate r {a | ring_regular r a}) m t = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_FIELD_FRACTION_RING_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(SPEC_ALL FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC `fr = ring_fractionate (r:A ring) {a | ring_regular r a}` THEN
  SUBGOAL_THEN
   `prime_ideal r (m:A->bool) /\ ~(m = {ring_0 r}) /\
    m SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_MAXIMAL_IDEAL_NONZERO;
                  PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [local_uniformizer]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `?a:A. a IN ring_carrier r /\ (t:A#A->bool) = (fr:A->A#A->bool) a`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ideal_generated r {a:A} = m` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `local_integers(fraction_ring (r:A ring))`;
      `fr:A->(A#A->bool)`; `{a:A}`] IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; SING_SUBSET;
                 IMAGE_CLAUSES] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ideal_generated r {a:A} SUBSET ring_carrier r`
    ASSUME_TAC THENL
     [MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fr:A->A#A->bool`; `ring_carrier (r:A ring)`]
      INJECTIVE_ON_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IDEAL_GENERATED_EQ_0; DEDEKIND_VALUATION_IMAGE;
    IDEAL_VALUATION_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* For an isomorphism d of D onto G and a subgroup H of G, the images under  *)
(* d of chosen representatives of the left cosets of the preimage of H form  *)
(* a left transversal of H in G.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISM_COSET_TRANSVERSAL = prove
 (`!(D:A group) (G:B group) d H.
        group_isomorphism (D,G) d /\ H subgroup_of G
        ==> {g | g IN group_carrier D /\ d g IN H} subgroup_of D /\
            IMAGE (\X. d(@g. g IN X))
              (IMAGE (\g. left_coset D g
                            {g | g IN group_carrier D /\ d g IN H})
                     (group_carrier D))
            SUBSET group_carrier G /\
            (!X X'. X IN IMAGE (\g. left_coset D g
                                  {g | g IN group_carrier D /\ d g IN H})
                           (group_carrier D) /\
                    X' IN IMAGE (\g. left_coset D g
                                  {g | g IN group_carrier D /\ d g IN H})
                           (group_carrier D) /\
                    d(@g. g IN X) = d(@g. g IN X')
                    ==> X = X') /\
            (!x y x' y'.
                x IN IMAGE (\X. d(@g. g IN X))
                      (IMAGE (\g. left_coset D g
                                    {g | g IN group_carrier D /\ d g IN H})
                             (group_carrier D)) /\
                y IN H /\
                x' IN IMAGE (\X. d(@g. g IN X))
                      (IMAGE (\g. left_coset D g
                                    {g | g IN group_carrier D /\ d g IN H})
                             (group_carrier D)) /\
                y' IN H /\
                group_mul G x y = group_mul G x' y'
                ==> x = x' /\ y = y') /\
            (!s. s IN group_carrier G
                 ==> ?x y. x IN IMAGE (\X. d(@g. g IN X))
                              (IMAGE (\g. left_coset D g
                                       {g | g IN group_carrier D /\
                                            d g IN H})
                                     (group_carrier D)) /\
                           y IN H /\ s = group_mul G x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `H1 = {g:A | g IN group_carrier D /\ (d:A->B) g IN H}` THEN
  ABBREV_TAC
   `CS = IMAGE (\g:A. left_coset D g H1) (group_carrier D)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(H1:A->bool) subgroup_of D` ASSUME_TAC THENL
   [EXPAND_TAC "H1" THEN ASM_SIMP_TAC[SUBGROUP_OF_HOMOMORPHIC_PREIMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier D ==> (d:A->B) x IN group_carrier G) /\
    (!x y. x IN group_carrier D /\ y IN group_carrier D
           ==> d(group_mul D x y) = group_mul G (d x) (d y)) /\
    (!x y. x IN group_carrier D /\ y IN group_carrier D /\ d x = d y
           ==> x = y) /\
    (!s. s IN group_carrier G ==> ?x. x IN group_carrier D /\ d x = s) /\
    (!g. g IN H1 <=> g IN group_carrier D /\ d g IN H)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `group_isomorphism (D,G) (d:A->B)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN H ==> ?x. x IN group_carrier D /\ (d:A->B) x = y`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`D:A group`; `H1:A->bool`] LEFT_COSET_TRANSVERSAL_FACTS) THEN
  ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
    RIGHT_EXISTS_AND_THM; EXISTS_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    (* uniqueness of the decomposition *)
    X_GEN_TAC `X:A->bool` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    X_GEN_TAC `X':A->bool` THEN DISCH_TAC THEN X_GEN_TAC `y':B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `?h h':A. h IN group_carrier D /\ (d:A->B) h = y /\
               h' IN group_carrier D /\ d h' = y'`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t -> UNDISCH_THEN t (SUBST_ALL_TAC o SYM))
     [`(d:A->B) h = y`; `(d:A->B) h' = y'`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul D (@g. g IN X) (h:A) = group_mul D (@g. g IN X') h'`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `X:A->bool = X'` SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    (* existence of the decomposition *)
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism maps a generator of a finite cyclic group to a generator.  *)
(* The carry cocycle of a generator of a finite cyclic group pulls back      *)
(* along an isomorphism to the carry cocycle of the preimage of the          *)
(* generator, and so do the classes, for two actions on one module that      *)
(* correspond along the isomorphism.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ISOMORPHISM_CYCLIC_GENERATOR = prove
 (`!(G':A group) (G:B group) d s.
        group_isomorphism (G',G) d /\ FINITE(group_carrier G') /\
        s IN group_carrier G' /\ subgroup_generated G' {s} = G'
        ==> FINITE(group_carrier G) /\ d s IN group_carrier G /\
            subgroup_generated G {d s} = G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_GROUP_FINITENESS; isomorphic_group];
    ASM_MESON_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM;
                  GROUP_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[SET_RULE `{(f:X->Y) x} = IMAGE f {x}`] THEN
    ASM_SMT_TAC[SUBGROUP_GENERATED_BY_EPIMORPHIC_IMAGE;
      GROUP_ISOMORPHISM_IMP_EPIMORPHISM]]);;

let GROUP_CARRY_COCYCLE_ISOMORPHISM = prove
 (`!(G':L group) (G:K group) (M:B group#(A->B->B)) (d:L->K) s' m.
        group_isomorphism (G',G) d /\ FINITE(group_carrier G') /\
        s' IN group_carrier G' /\ subgroup_generated G' {s'} = G'
        ==> group_compatible_cochain_map G' 2 d (\x:B. x)
              (group_carry_cocycle G M (d s') m) =
            group_carry_cocycle G' M s' m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_CARRY_COCYCLE_COMPATIBLE_INDEX; group_carry_cocycle;
    RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->L` THEN REWRITE_TAC[group_tuples; IN_ELIM_THM] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISM; CARD_IMAGE_INJ;
    GROUP_DISCRETE_LOG_ISOMORPHISM]);;


let GROUP_CARRY_CLASS_ISOMORPHISM = prove
 (`!(G':L group) (G:K group) (M:B group#(int->B->B)) act' act (d:L->K) s' b.
        group_module integer_ring G' M act' /\
        group_module integer_ring G M act /\
        group_isomorphism (G',G) d /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> act (d g) x = act' g x) /\
        FINITE(group_carrier G') /\
        s' IN group_carrier G' /\ subgroup_generated G' {s'} = G' /\
        b IN group_invariants G M act
        ==> group_compatible_cohomology_map G' M act' 2 d (\x. x)
              (group_cohomology_class G M act 2
                (group_carry_cocycle G M (d s') b)) =
            group_cohomology_class G' M act' 2
              (group_carry_cocycle G' M s' b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`G':L group`; `G:K group`; `d:L->K`; `s':L`]
    GROUP_ISOMORPHISM_CYCLIC_GENERATOR) THEN
  ASM_SIMP_TAC[GROUP_COMPATIBLE_COHOMOLOGY_MAP; MODULE_HOMOMORPHISM_ID;
    GROUP_CARRY_COCYCLE; GROUP_CARRY_COCYCLE_ISOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map of a cyclic extension e of k that is unramified over P, on  *)
(* the idele that is a uniformizer of the completion at P and 1 elsewhere,   *)
(* raises a root of unity of order prime to P to the power N(P).             *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY = prove
 (`!k:A ring e:C ring f
   (art2:adele->C->C) P z n t.
        number_field k /\ number_field e /\ ring_homomorphism(k,e) f /\
        galois_extension(k,e) f /\ cyclic_group(galois_group(k,e) f) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,e) f)
         art2 /\
        (!x. x IN principal_ideles k
             ==> art2 x = group_id(galois_group(k,e) f)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers e) Q /\ IMAGE f P SUBSET Q
                  ==> group_carrier(inertia_group(k,e) f
                                     (ring_of_integers e) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art2 x = idele_frobenius_outside (k,e) f S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        weakly_unramified (ring_of_integers k,ring_of_integers e) f P /\
        z IN ring_carrier e /\ ~(n = 0) /\ ring_pow e z n = ring_1 e /\
        ~(ring_of_num k n IN P) /\
        local_uniformizer
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) t
        ==> art2 (ring_1(infinite_adele_ring k),
                  RESTRICTION
                   {Q | prime_ideal (ring_of_integers k) Q /\
                        ~(Q = {ring_0 k})}
                   (\Q. if Q = P then t
                        else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) Q)))) z =
            ring_pow e z (ideal_norm (ring_of_integers k) P)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(MATCH_MP NUMBER_FIELD_IMP_FIELD (ASSUME `number_field(k:A ring)`))
    THEN
  (* a prime of e over P *)
  MP_TAC(ISPECL [`k:A ring`; `e:C ring`; `f:A->C`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':C->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* the completion is a local field and t a unit of valuation 1 *)
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:adic_number)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT]; ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP DEDEKIND_RING_OF_INTEGERS (ASSUME
    `number_field(k:A ring)`)) THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation
     (adic_completion_ring (ring_of_integers k) P,
      fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
     (t:adic_number) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_UNIFORMIZER_FRACTION_RING_VALUATION;
     DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE; RING_OF_INTEGERS_FINITE_QUOTIENT;
     PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  (* the Artin element is the Frobenius element at w' *)
  MP_TAC(ISPECL
   [`k:A ring`; `e:C ring`; `f:A->C`; `art2:adele->C->C`;
    `P:A->bool`; `w':C->bool`; `t:adic_number`]
    IDELIC_ARTIN_MAP_LOCAL_UNRAMIFIED_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_LOCAL_IDELE] THEN
  MP_TAC(ISPECL [`f:A->C`; `k:A ring`; `e:C ring`; `P:A->bool`;
                 `w':C->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; GROUP_ZPOW_1;
    NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY]);;

(* ------------------------------------------------------------------------- *)
(* Norms from an intermediate field of the completion. Let K/k be abelian    *)
(* with an Artin map art that maps the ideles concentrated at P into the     *)
(* decomposition group D of a prime W over P. If a in k_P is a norm from a   *)
(* field m between k_P and K_W, then art of the idele (a at P, 1 elsewhere)  *)
(* acts trivially on m: the norm is the product of the conjugates over the   *)
(* left cosets of the subgroup of D that fixes m.                            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE = prove
 (`!k:A ring N:D ring hN
   (art:adele->D->D) P WK m a.
        number_field k /\ number_field N /\ ring_homomorphism(k,N) hN /\
        galois_extension(k,N) hN /\ abelian_group(galois_group(k,N) hN) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,N) hN)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,N) hN)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers N) Q /\ IMAGE hN P SUBSET Q
                  ==> group_carrier(inertia_group(k,N) hN
                                     (ring_of_integers N) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,N) hN S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers N) WK /\ IMAGE hN P SUBSET WK /\
        (!c. ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) c
             ==> art (ring_1(infinite_adele_ring k),
                      RESTRICTION
                       {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
                       (\Q. if Q = P then c
                            else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) IN
                 group_carrier(decomposition_group(k,N) hN WK)) /\
        m subfield_of
          fraction_ring(adic_completion_ring (ring_of_integers N) WK) /\
        IMAGE (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers N) hN P WK)
              (ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        SUBSET m /\
        a IN norm_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               subfield_generated
                (fraction_ring(adic_completion_ring (ring_of_integers N) WK))
                m)
              (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers N) hN P WK)
        ==> !y. y IN m
                ==> adic_completion_field_hom
                     (ring_of_integers N,ring_of_integers N)
                     (art (ring_1(infinite_adele_ring k),
                           RESTRICTION
                            {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})}
                            (\Q. if Q = P then a
                                 else ring_1(fraction_ring
                                        (adic_completion_ring
                                          (ring_of_integers k) Q)))))
                     WK WK y = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring (ring_of_integers (N:D ring)) WK)`
  THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:D ring))
          hN P WK` THEN
  ABBREV_TAC `DK = decomposition_group(k:A ring,N:D ring) hN WK` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier (M:ncpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:D ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (M:ncpl ring)
          ==> (dN:(D->D)->ncpl->ncpl) g y =
              adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) g WK WK y`
  (LABEL_TAC "dN") THENL
   [EXPAND_TAC "dN" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(K:adic_number ring) /\ field(M:ncpl ring) /\
    field_extension (K,M) (iN:adic_number->ncpl)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated M m) = (m:ncpl->bool) /\
    m SUBSET ring_carrier M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  (* a is the norm of a unit y0 of m *)
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[norm_group; IN_ELIM_THM] o check
   (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "norm_group"))
        (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:ncpl`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `(y0:ncpl) IN m /\ ~(y0 = ring_0 M)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y0:ncpl) IN ring_carrier M /\ ring_unit M y0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (a:adic_number)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`K:adic_number ring`; `subfield_generated M (m:ncpl->bool)`;
       `iN:adic_number->ncpl`] NORM_GROUP_SUBGROUP) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`iN:adic_number->ncpl`; `I:ncpl->ncpl`; `K:adic_number ring`;
        `subfield_generated M (m:ncpl->bool)`; `M:ncpl ring`]
       FINITE_EXTENSION_TRANS_EQ) THEN
      ASM_SMT_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
        FIELD_EXTENSION_INTO_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the subgroup that fixes m and its preimage in the decomposition group *)
  ABBREV_TAC
   `Hm = group_carrier
          (galois_group (subfield_generated M (m:ncpl->bool),M) I)` THEN
  SUBGOAL_THEN
   `(Hm:(ncpl->ncpl)->bool) subgroup_of galois_group (K,M)
     (iN:adic_number->ncpl)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_INTERMEDIATE_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN (Hm:(ncpl->ncpl)->bool) ==> !y. y IN m ==> s y = y`
  (LABEL_TAC "Hm") THENL
   [EXPAND_TAC "Hm" THEN GEN_TAC THEN
    MP_TAC(ISPECL
     [`iN:adic_number->ncpl`; `s:ncpl->ncpl`; `K:adic_number ring`; `M:ncpl
       ring`; `m:ncpl->bool`] IN_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`DK:(D->D)group`; `galois_group (K,M) (iN:adic_number->ncpl)`;
    `dN:(D->D)->ncpl->ncpl`; `Hm:(ncpl->ncpl)->bool`]
   GROUP_ISOMORPHISM_COSET_TRANSVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H1 = {g | g IN group_carrier (DK:(D->D)group) /\
              (dN:(D->D)->ncpl->ncpl) g IN Hm}` THEN
  ABBREV_TAC
   `CS = IMAGE (\g. left_coset (DK:(D->D)group) g H1) (group_carrier DK)`
  THEN
  ABBREV_TAC
   `R = IMAGE (\X. (dN:(D->D)->ncpl->ncpl) (@g. g IN X))
              (CS:((D->D)->bool)->bool)` THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  STRIP_TAC THEN
  (* the norm of y0 as the product over the transversal *)
  MP_TAC(ISPECL
   [`iN:adic_number->ncpl`; `K:adic_number ring`; `M:ncpl ring`;
     `m:ncpl->bool`; `R:(ncpl->ncpl)->bool`; `y0:ncpl`]
   ALGEBRA_NORM_GALOIS_TRANSVERSAL) THEN
  UNDISCH_THEN
   `!x y x' y'.
        x IN (R:(ncpl->ncpl)->bool) /\ y IN (Hm:(ncpl->ncpl)->bool) /\
        x' IN R /\ y' IN Hm /\ x o y = x' o y'
        ==> x = x' /\ y = y'`
   (fun th -> ASM_REWRITE_TAC[th]) THEN DISCH_TAC THEN
  (* the Artin element lies in H1 *)
  MP_TAC(ISPECL
   [`k:A ring`; `N:D ring`; `hN:A->D`; `art:adele->D->D`;
    `P:A->bool`; `WK:D->bool`; `H1:(D->D)->bool`; `a:adic_number`]
   IDELIC_ARTIN_MAP_LOCAL_COSET_NORM_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    EXISTS_TAC `y0:ncpl` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "H1" THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_PRODUCT_IMAGE; RING_PRODUCT_EQ; o_THM]];
    REWRITE_TAC[] THEN EXPAND_TAC "H1" THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Artin map of the completions by uniqueness. Let N/k be abelian with   *)
(* an Artin map art, W a prime of N over P, and suppose that c |-> art(c at  *)
(* P, 1 elsewhere) is a homomorphism of k_P^x into the decomposition group D *)
(* of W. If z in N has order prime to N(P), the uniformizers of k_P act on z *)
(* by z |-> z^N(P), and g^m = 1 on D whenever N(P)^m == 1 modulo the order   *)
(* of z, then that homomorphism, read in the Galois group of N_W over k_P,   *)
(* is the Artin map of the extension N_W of the local field k_P.             *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP = prove
 (`!k:A ring N:D ring hN
   (art:adele->D->D) P WK z i'.
        number_field k /\ number_field N /\ ring_homomorphism(k,N) hN /\
        galois_extension(k,N) hN /\ abelian_group(galois_group(k,N) hN) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,N) hN)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,N) hN)) /\
        (?S m0.
           FINITE S /\
           (!P. P IN S
                ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
           (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN S) /\
                  prime_ideal (ring_of_integers N) Q /\ IMAGE hN P SUBSET Q
                  ==> group_carrier(inertia_group(k,N) hN
                                     (ring_of_integers N) Q) = {I}) /\
           ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                m0 SUBSET P
                ==> P IN S) /\
           !x. idele_adjuster k m0 x (ring_1 k)
               ==> art x = idele_frobenius_outside (k,N) hN S x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers N) WK /\ IMAGE hN P SUBSET WK /\
        group_homomorphism
         (unit_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)),
          decomposition_group(k,N) hN WK)
         (\c. art (ring_1(infinite_adele_ring k),
                   RESTRICTION
                    {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0 k})}
                    (\Q. if Q = P then c
                         else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q))))) /\
        z IN ring_carrier N /\
        coprime(ring_order N z,ideal_norm (ring_of_integers k) P) /\
        (!t. local_uniformizer
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) t
             ==> art (ring_1(infinite_adele_ring k),
                      RESTRICTION
                       {Q | prime_ideal (ring_of_integers k) Q /\
                            ~(Q = {ring_0 k})}
                       (\Q. if Q = P then t
                            else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) z =
                 ring_pow N z (ideal_norm (ring_of_integers k) P)) /\
        (!m g. (ideal_norm (ring_of_integers k) P EXP m == 1)
               (mod (ring_order N z)) /\
               g IN group_carrier(decomposition_group(k,N) hN WK)
               ==> group_pow (decomposition_group(k,N) hN WK) g m =
                   group_id(decomposition_group(k,N) hN WK)) /\
        (!x. x IN ring_carrier
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P))
             ==> i' x =
                 adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers N) hN P WK x)
        ==> !a. ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 a
                ==> local_extension_artin_map
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P),
                      fraction_ring(adic_completion_ring
                        (ring_of_integers N) WK))
                     i' a =
                    {\x. if x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers N) WK))
                         then adic_completion_field_hom
                               (ring_of_integers N,ring_of_integers N)
                               (art (ring_1(infinite_adele_ring k),
                                     RESTRICTION
                                      {Q | prime_ideal
                                            (ring_of_integers k) Q /\
                                           ~(Q = {ring_0 k})}
                                      (\Q. if Q = P then a
                                           else ring_1(fraction_ring
                                                  (adic_completion_ring
                                                    (ring_of_integers k) Q)))))
                               WK WK x
                         else x}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `?al. !c. al c =
             (art:adele->D->D)
             (ring_1(infinite_adele_ring k),
              RESTRICTION
               {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
               (\Q. if Q = P then c
                    else ring_1(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) Q))))`
  (X_CHOOSE_THEN `al:adic_number->D->D` (ASSUME_TAC o GSYM)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(N:D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* k_P is a local field with N(P) residue classes *)
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[GSYM ideal_norm] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o CONJUNCT1)))) THEN
  (* N_W is finite Galois over k_P *)
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  (* the decomposition group is its Galois group, compatibly with N -> N_W *)
  MP_TAC(ISPECL [`k:A ring`; `N:D ring`; `hN:A->D`; `P:A->bool`;
                 `WK:D->bool`] NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP)
  THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  (* N -> N_W is a monomorphism *)
  MP_TAC(ISPECL [`ring_of_integers (N:D ring)`; `N:D ring`; `I:D->D`;
                 `WK:D->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS;
               RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring (ring_of_integers (N:D ring)) WK)`
  THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:D ring))
          hN P WK` THEN
  ABBREV_TAC `DK = decomposition_group(k:A ring,N:D ring) hN WK` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier (M:ncpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:D ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  ABBREV_TAC
   `io = fraction_field_map (ring_of_integers (N:D ring),N) I
          (M:ncpl ring)
          (ring_fractionate (adic_completion_ring (ring_of_integers N) WK)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers N) WK) a} o
           adic_completion_ring_map (ring_of_integers N) WK)` THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers (k:A ring)) P` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "io0")) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier N ==> (io:D->ncpl) x IN ring_carrier M`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (M:ncpl ring)
          ==> (dN:(D->D)->ncpl->ncpl) g y =
              adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) g WK WK y`
  (LABEL_TAC "dN") THENL
   [EXPAND_TAC "dN" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier (DK:(D->D)group) /\ x IN ring_carrier N
          ==> adic_completion_field_hom
               (ring_of_integers (N:D ring),ring_of_integers N) f WK WK
               ((io:D->ncpl) x) =
              io (f x)`
  (LABEL_TAC "io") THENL
   [ASM_SMT_TAC[];
    REMOVE_THEN "io0" (K ALL_TAC)] THEN
  (* the local ideles at P go into the decomposition group *)
  SUBGOAL_THEN
   `!c. ring_unit K (c:adic_number)
        ==> (al:adic_number->D->D) c IN group_carrier (DK:(D->D)group)`
  (LABEL_TAC "a") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `unit_group (K:adic_number ring)` THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the hypotheses of the uniqueness theorem *)
  SUBGOAL_THEN `abelian_group(galois_group (K,M) (iN:adic_number->ncpl))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
     decomposition_group; ABELIAN_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:D->ncpl) z IN ring_carrier M /\
    ring_order M (io z) = ring_order N z`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ORDER_MONOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m s. (q EXP m == 1) (mod (ring_order N (z:D))) /\
          s IN group_carrier(galois_group (K,M) (iN:adic_number->ncpl))
          ==> group_pow (galois_group (K,M) iN) s m =
              group_id(galois_group (K,M) iN)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `s:ncpl->ncpl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?g:D->D. g IN group_carrier DK /\ (dN:(D->D)->ncpl->ncpl) g = s`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_isomorphism (DK,galois_group (K,M) (iN:adic_number->ncpl))
         (dN:(D->D)->ncpl->ncpl)` THEN
      REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_ISOMORPHISM_IMP_HOMOMORPHISM;
      GROUP_HOMOMORPHISM_OF_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group K,galois_group (K,M) (iN:adic_number->ncpl))
     ((dN:(D->D)->ncpl->ncpl) o (al:adic_number->D->D))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. local_uniformizer K (t:adic_number)
        ==> (dN:(D->D)->ncpl->ncpl) ((al:adic_number->D->D) t) ((io:D->ncpl)
          z) = ring_pow M (io z) q` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_UNIFORMIZER_UNIT; RING_HOMOMORPHISM_POW;
     RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* a map i' that agrees with iN on k_P; norms from intermediate fields *)
  SUBGOAL_THEN
   `IMAGE (i':adic_number->ncpl) (ring_carrier K) =
    IMAGE (iN:adic_number->ncpl) (ring_carrier K)` ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (K,M) (iN:adic_number->ncpl) /\
    field_extension (K,M) (i':adic_number->ncpl)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`iN:adic_number->ncpl`; `i':adic_number->ncpl`; `K:adic_number ring`;
     `K:adic_number ring`; `M:ncpl ring`] GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `galois_group (K,M) (i':adic_number->ncpl) = galois_group (K,M)
     (iN:adic_number->ncpl)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m a. m subfield_of (M:ncpl ring) /\
          IMAGE (iN:adic_number->ncpl) (ring_carrier K) SUBSET m /\
          a IN norm_group (K,subfield_generated M m) (i':adic_number->ncpl)
          ==> !y. y IN m
                  ==> (dN:(D->D)->ncpl->ncpl) ((al:adic_number->D->D) a) y = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `y:ncpl` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:ncpl) IN ring_carrier M` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
    USE_THEN "dN" (fun th -> ASM_SIMP_TAC[]) THEN
    MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_NORM_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `(a:adic_number) IN norm_group (K,subfield_generated M (m:ncpl->bool))
                               (i':adic_number->ncpl)` THEN
      REWRITE_TAC[norm_group; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ALGEBRA_NORM_EQ_ON_CARRIER;
        FIELD_EXTENSION_INTO_SUBFIELD_GENERATED; field_extension;
        RING_UNIT_IN_CARRIER];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the uniqueness theorem *)
  MP_TAC(ISPECL
   [`K:adic_number ring`; `M:ncpl ring`; `i':adic_number->ncpl`; `(io:D->ncpl)
     z`; `(dN:(D->D)->ncpl->ncpl) o (al:adic_number->D->D)`]
   LOCAL_EXTENSION_ARTIN_MAP_UNIQUE) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  EXPAND_TAC "dN" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic enlargement of a cyclic extension l/k at a prime W over P  *)
(* has an Artin map artK that restricts to the given Artin map of l, and at  *)
(* a prime WK of l(z) over W the local ideles at P are mapped by artK to the *)
(* Artin map of the completion of l(z) at WK over k_P: the hypotheses of the *)
(* uniqueness theorem hold there (the Frobenius of k(z) on z, the norms from *)
(* intermediate fields, the exponent of the decomposition group).            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT = prove
 (`!k:A ring l:B ring h
   (art:adele->B->B) P W.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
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
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> ?j z
             (artK:adele->
                   complex->complex) WK.
              number_field
               (subfield_generated complex_ring
                 (z INSERT IMAGE j (ring_carrier l))) /\
              ring_homomorphism
               (l,subfield_generated complex_ring
                    (z INSERT IMAGE j (ring_carrier l))) j /\
              galois_extension
               (k,subfield_generated complex_ring
                    (z INSERT IMAGE j (ring_carrier l))) (j o h) /\
              abelian_group
               (galois_group
                 (k,subfield_generated complex_ring
                      (z INSERT IMAGE j (ring_carrier l))) (j o h)) /\
              (!x y. x IN group_carrier(unit_group(adele_ring k)) /\
                     y IN ring_carrier l
                     ==> artK x (j y) = j(art x y)) /\
              prime_ideal
               (ring_of_integers
                 (subfield_generated complex_ring
                   (z INSERT IMAGE j (ring_carrier l)))) WK /\
              IMAGE j W SUBSET WK /\
              !a. ring_unit
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P)) a
                  ==> artK (ring_1(infinite_adele_ring k),
                            RESTRICTION
                             {Q | prime_ideal (ring_of_integers k) Q /\
                                  ~(Q = {ring_0 k})}
                             (\Q. if Q = P then a
                                  else ring_1(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers k) Q)))) IN
                      group_carrier
                       (decomposition_group
                         (k,subfield_generated complex_ring
                              (z INSERT IMAGE j (ring_carrier l)))
                         (j o h) WK) /\
                      !i'. (!x. x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P))
                                ==> i' x =
                                    adic_completion_field_hom
                                     (ring_of_integers k,
                                      ring_of_integers
                                       (subfield_generated complex_ring
                                         (z INSERT IMAGE j
                                            (ring_carrier l))))
                                     (j o h) P WK x)
                      ==>
                      local_extension_artin_map
                       (fraction_ring(adic_completion_ring
                          (ring_of_integers k) P),
                        fraction_ring(adic_completion_ring
                          (ring_of_integers
                            (subfield_generated complex_ring
                              (z INSERT IMAGE j (ring_carrier l)))) WK))
                       i' a =
                      {\x. if x IN ring_carrier
                                    (fraction_ring(adic_completion_ring
                                      (ring_of_integers
                                        (subfield_generated complex_ring
                                          (z INSERT IMAGE j
                                             (ring_carrier l)))) WK))
                           then adic_completion_field_hom
                                 (ring_of_integers
                                   (subfield_generated complex_ring
                                     (z INSERT IMAGE j (ring_carrier l))),
                                  ring_of_integers
                                   (subfield_generated complex_ring
                                     (z INSERT IMAGE j (ring_carrier l))))
                                 (artK (ring_1(infinite_adele_ring k),
                                        RESTRICTION
                                         {Q | prime_ideal
                                               (ring_of_integers k) Q /\
                                              ~(Q = {ring_0 k})}
                                         (\Q. if Q = P then a
                                              else ring_1(fraction_ring
                                                    (adic_completion_ring
                                                      (ring_of_integers k)
                                                      Q)))))
                                 WK WK x
                           else x}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the cyclotomic enlargement N = l(z) with its Artin map *)
  MP_TAC(SPEC_ALL CYCLOTOMIC_ENLARGEMENT_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B->complex` (X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `art2:adele->complex->complex`
   (X_CHOOSE_THEN `artK:adele->complex->complex`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`j:B->complex`; `z:complex`; `artK:adele->complex->complex`]
  THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,complex_ring) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `(j:B->complex) o (h:A->B)`;
                 `z:complex`; `p:num`] CYCLOTOMIC_PRIME_SUBFIELD_FACTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `complex_ring`; `j:B->complex`;
                 `z:complex`; `p:num`] CYCLOTOMIC_PRIME_SUBFIELD_FACTS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  ABBREV_TAC
   `E = subfield_generated complex_ring
         (z INSERT IMAGE ((j:B->complex) o (h:A->B)) (ring_carrier k))` THEN
  ABBREV_TAC
   `N = subfield_generated complex_ring
         (z INSERT IMAGE (j:B->complex) (ring_carrier l))` THEN
  SUBGOAL_THEN `ring_homomorphism(k,N) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  (* the restrictions to l and E *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
                 `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
                 `I:complex->complex`] GALOIS_COMPOSITUM_RESTRICTIONS) THEN
  ASM_REWRITE_TAC[o_THM; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(complex->complex)->B->B`
   (X_CHOOSE_THEN `r2:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC)) THEN
  (* a prime WK of N above W *)
  MP_TAC(ISPECL [`l:B ring`; `N:complex ring`; `j:B->complex`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `WK:complex->bool` STRIP_ASSUME_TAC o CONJUNCT2)
    THEN
  EXISTS_TAC `WK:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                 `N:complex ring`; `j:B->complex`; `WK:complex->bool`]
    LOCAL_TOWER_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`E:complex ring`; `N:complex ring`; `I:complex->complex`;
                 `WK:complex->bool`] FINITE_ADELE_BASECHANGE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w' = {x | x IN ring_carrier(ring_of_integers (E:complex ring)) /\
              I x IN (WK:complex->bool)}` THEN
  SUBGOAL_THEN `IMAGE ((j:B->complex) o (h:A->B)) P SUBSET w'`
  ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN ASM_SIMP_TAC[PRIME_IDEAL_IMAGE_SUBSET_CONTRACTION;
     I_O_ID];
    ALL_TAC] THEN
  (* ramification: E unramified at P, N/l unramified at WK *)
  SUBGOAL_THEN `galois_extension(l,N) (j:B->complex)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `weakly_unramified (ring_of_integers k,ring_of_integers E)
                 ((j:B->complex) o (h:A->B)) P`
  ASSUME_TAC THENL
   [REWRITE_TAC[weakly_unramified] THEN X_GEN_TAC `Q:complex->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`(j:B->complex) o (h:A->B)`; `k:A ring`; `E:complex ring`;
                   `P:A->bool`; `Q:complex->bool`]
                     NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SMT_TAC[CARD_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers l,ring_of_integers N)
    (j:B->complex) WK = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->complex`; `l:B ring`; `N:complex ring`; `W:B->bool`;
                   `WK:complex->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SMT_TAC[CARD_SING];
    ALL_TAC] THEN
  (* the order of the decomposition group of l divides that of E *)
  SUBGOAL_THEN
   `CARD(group_carrier (decomposition_group(k,l) (h:A->B) W)) divides
    CARD(group_carrier(decomposition_group(k,E) ((j:B->complex) o (h:A->B))
      w'))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the Frobenius element at WK *)
  MP_TAC(ISPECL [`(j:B->complex) o (h:A->B)`; `k:A ring`; `N:complex ring`;
                 `P:A->bool`; `WK:complex->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph = frobenius_element (k:A ring,N:complex ring)
          ((j:B->complex) o (h:A->B)) (ring_of_integers N) WK` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DECOMPOSITION_GROUP_IMP_GALOIS_GROUP) THEN
  (* the local ideles at P map homomorphically into the decomposition group *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
                 `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
                 `I:complex->complex`; `artK:adele->complex->complex`;
                 `art:adele->B->B`; `art2:adele->complex->complex`;
                 `P:A->bool`; `WK:complex->bool`; `ph:complex->complex`]
    IDELIC_ARTIN_MAP_LOCAL_HOMOMORPHISM_COMPOSITUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM; I_THM];
    DISCH_THEN(LABEL_TAC "hom")] THEN
  (* finiteness and the exponent of the decomposition group of N *)
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    FINITE(group_carrier(galois_group(k,E) ((j:B->complex) o (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW]; ALL_TAC] THEN
  ABBREV_TAC
   `n = CARD(group_carrier(decomposition_group(k:A ring,E:complex ring)
              ((j:B->complex) o (h:A->B)) w'))` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_DECOMPOSITION_INERTIA_GROUPS;
                 NUMBER_FIELD_TOWER_LAW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `E:complex ring`; `(j:B->complex) o (h:A->B)`;
                 `z:complex`; `p:num`; `P:A->bool`; `w':complex->bool`]
    CYCLOTOMIC_FROBENIUS_DECOMPOSITION_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2) THEN
  ABBREV_TAC `q = ideal_norm (ring_of_integers (k:A ring)) P` THEN
  SUBGOAL_THEN `coprime(p:num,q)` ASSUME_TAC THENL
   [USE_THEN "ord" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN REWRITE_TAC[ASSUME `~(n = 0)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `n':num` SUBST1_TAC) THEN
    REWRITE_TAC[EXP] THEN SPEC_TAC(`q EXP n'`,`x:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m g. (q EXP m == 1) (mod p) /\
          g IN group_carrier
                (decomposition_group(k:A ring,N:complex ring)
                  ((j:B->complex) o (h:A->B)) WK)
          ==> group_pow (decomposition_group(k,N) (j o h) WK) g m =
              group_id(decomposition_group(k,N) (j o h) WK)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "ord" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num` SUBST1_TAC)
     (fun th -> ASSUME_TAC th THEN
        ASSUME_TAC(MATCH_MP DECOMPOSITION_GROUP_IMP_GALOIS_GROUP th))) THEN
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `E:complex ring`; `N:complex ring`;
      `h:A->B`; `(j:B->complex) o (h:A->B)`; `j:B->complex`;
      `I:complex->complex`; `r1:(complex->complex)->B->B`;
      `r2:(complex->complex)->complex->complex`; `WK:complex->bool`;
      `g:complex->complex`] DECOMPOSITION_GROUP_COMPOSITUM_EXPONENT) THEN
    ASM_SMT_TAC[I_THM; GROUP_POW_ID; GALOIS_GROUP];
    ALL_TAC] THEN
  REMOVE_THEN "ord" (K ALL_TAC) THEN
  (* the uniformizers of k_P act on z through the Frobenius of E *)
  SUBGOAL_THEN
   `!t. local_uniformizer
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
         t
        ==> (artK:adele->
             complex->complex)
            (ring_1(infinite_adele_ring k),
             RESTRICTION
              {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                 (ring_of_integers k) Q)))) z =
            ring_pow N z q`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:adic_number` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `E:complex ring`; `(j:B->complex) o (h:A->B)`;
      `art2:adele->complex->complex`;
      `P:A->bool`; `z:complex`; `p:num`; `t:adic_number`]
     IDELIC_ARTIN_MAP_LOCAL_UNIFORMIZER_ROOT_OF_UNITY) THEN
    ASM_SMT_TAC[PRIME_IMP_NZ; RING_POW_RING_ORDER; I_THM;
      RING_POW_SUBFIELD_GENERATED; LOCAL_IDELES_UNIT; LOCAL_UNIFORMIZER_UNIT];
    ALL_TAC] THEN
  (* the Artin map of the completions by uniqueness *)
  X_GEN_TAC `a:adic_number` THEN DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "hom" (MP_TAC o SPEC `a:adic_number` o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    X_GEN_TAC
      `i':adic_number->(num->complex->bool)#(num->complex->bool)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:complex ring`; `(j:B->complex) o (h:A->B)`;
      `artK:adele->complex->complex`;
      `P:A->bool`; `WK:complex->bool`; `z:complex`;
      `i':adic_number->(num->complex->bool)#(num->complex->bool)->bool`]
     IDELIC_ARTIN_MAP_LOCAL_EXTENSION_ARTIN_MAP) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The idelic Artin map of a cyclic extension of number fields, on the       *)
(* ideles concentrated at a prime P, is the Artin map of the completions:    *)
(* the Artin element of the idele (a at P, 1 elsewhere) lies in the          *)
(* decomposition group of W, and its map of completions is the Artin element *)
(* of a for the extension L_W of K_P. Proof: the Artin map of the completion *)
(* of the cyclotomic enlargement, and the tower rule down to L_W.            *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP = prove
 (`!k:A ring l:B ring h
   (art:adele->B->B) P W.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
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
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W
        ==> !a. ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 a
                ==> art (ring_1(infinite_adele_ring k),
                         RESTRICTION
                          {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
                          (\Q. if Q = P then a
                               else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q)))) IN
                    group_carrier(decomposition_group(k,l) h W) /\
                    local_extension_artin_map
                     (fraction_ring(adic_completion_ring
                        (ring_of_integers k) P),
                      fraction_ring(adic_completion_ring
                        (ring_of_integers l) W))
                     (adic_completion_field_hom
                       (ring_of_integers k,ring_of_integers l) h P W) a =
                    {\x. if x IN ring_carrier
                                  (fraction_ring(adic_completion_ring
                                    (ring_of_integers l) W))
                         then adic_completion_field_hom
                               (ring_of_integers l,ring_of_integers l)
                               (art (ring_1(infinite_adele_ring k),
                                     RESTRICTION
                                      {Q | prime_ideal
                                            (ring_of_integers k) Q /\
                                           ~(Q = {ring_0 k})}
                                      (\Q. if Q = P then a
                                           else ring_1(fraction_ring
                                                  (adic_completion_ring
                                                    (ring_of_integers k) Q)))))
                               W W x
                         else x}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the cyclotomic enlargement and the Artin map of its completion *)
  MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP_ENLARGEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:B->complex` (X_CHOOSE_THEN `z:complex`
   (X_CHOOSE_THEN `artK:adele->complex->complex`
    (X_CHOOSE_THEN `WK:complex->bool` MP_TAC)))) THEN
  ABBREV_TAC
   `N = subfield_generated complex_ring
         (z INSERT IMAGE (j:B->complex) (ring_carrier l))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(N:complex ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,N) ((j:B->complex) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                 `N:complex ring`; `j:B->complex`; `WK:complex->bool`]
    LOCAL_TOWER_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the restriction of the Galois group of N to l, on decomposition groups *)
  MP_TAC(ISPECL [`h:A->B`; `(j:B->complex) o (h:A->B)`; `I:A->A`;
                 `j:B->complex`; `k:A ring`; `l:B ring`; `k:A ring`;
                 `N:complex ring`] GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; RING_HOMOMORPHISM_I; o_THM;
               I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(complex->complex)->B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r1")
     (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                 `N:complex ring`; `j:B->complex`; `WK:complex->bool`;
                 `r1:(complex->complex)->B->B`]
    LOCAL_TOWER_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw"))] THEN
  (* the completions *)
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:complex ring`; `(j:B->complex) o (h:A->B)`;
                 `P:A->bool`; `WK:complex->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
  THEN
  ABBREV_TAC
   `M = fraction_ring(adic_completion_ring
          (ring_of_integers (N:complex ring)) WK)` THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`
  THEN
  ABBREV_TAC
   `jW = adic_completion_field_hom
          (ring_of_integers (l:B ring),ring_of_integers (N:complex ring))
          j W WK` THEN
  ABBREV_TAC
   `iN = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (N:complex ring))
          ((j:B->complex) o (h:A->B)) P WK` THEN
  ABBREV_TAC `DW = decomposition_group(k:A ring,l:B ring) h W` THEN
  ABBREV_TAC
   `DK = decomposition_group(k:A ring,N:complex ring)
          ((j:B->complex) o (h:A->B)) WK` THEN
  ABBREV_TAC
   `dW = \f x. if x IN ring_carrier (L:adic_number_b ring)
               then adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l)
                     f W W x
               else x` THEN
  ABBREV_TAC
   `dN = \f x. if x IN ring_carrier (M:ccpl ring)
               then adic_completion_field_hom
                     (ring_of_integers (N:complex ring),ring_of_integers N)
                     f WK WK x
               else x` THEN
  SUBGOAL_THEN
   `(!f y. y IN ring_carrier (L:adic_number_b ring)
           ==> (dW:(B->B)->adic_number_b->adic_number_b) f y =
               adic_completion_field_hom
                (ring_of_integers (l:B ring),ring_of_integers l) f W W y) /\
    (!g y. y IN ring_carrier (M:ccpl ring)
           ==> (dN:(complex->complex)->ccpl->ccpl) g y =
               adic_completion_field_hom
                (ring_of_integers (N:complex ring),ring_of_integers N)
                g WK WK y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dW") (LABEL_TAC "dN")) THENL
   [MAP_EVERY EXPAND_TAC ["dW"; "dN"] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (L,M) (jW:adic_number_b->ccpl) /\
    (!y. y IN ring_carrier L ==> jW y IN ring_carrier M) /\
    field(L:adic_number_b ring) /\ field(M:ccpl ring)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `L:adic_number_b ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension];
      ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]];
    ALL_TAC] THEN
  (* the maps of completions of restricted elements commute with L -> M *)
  SUBGOAL_THEN
   `!g. g IN group_carrier (DK:(complex->complex)group)
        ==> (r1:(complex->complex)->B->B) g IN
            group_carrier (DW:(B->B)group) /\
            (dW:(B->B)->adic_number_b->adic_number_b) (r1 g) IN
            group_carrier(galois_group (K,L) (i:adic_number->adic_number_b)) /\
            !y. y IN ring_carrier L
                ==> (dN:(complex->complex)->ccpl->ccpl) g
                    ((jW:adic_number_b->ccpl) y) = jW (dW (r1 g) y)`
  (LABEL_TAC "tow") THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER;
      GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* jW o i is the map of completions of k_P into M *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier (K:adic_number ring)
        ==> ((jW:adic_number_b->ccpl) o (i:adic_number->adic_number_b)) x =
          (iN:adic_number->ccpl) x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((jW:adic_number_b->ccpl) o (i:adic_number->adic_number_b))
     (ring_carrier K) = IMAGE (iN:adic_number->ccpl) (ring_carrier K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (K,M) (iN:adic_number->ccpl) /\
    field_extension (K,M) ((jW:adic_number_b->ccpl) o
      (i:adic_number->adic_number_b))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`iN:adic_number->ccpl`; `(jW:adic_number_b->ccpl) o
     (i:adic_number->adic_number_b)`; `K:adic_number ring`;
    `K:adic_number ring`; `M:ccpl ring`] GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `galois_group (K,M) ((jW:adic_number_b->ccpl) o
     (i:adic_number->adic_number_b)) =
    galois_group (K,M) (iN:adic_number->ccpl)` ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the Galois groups of the completions are abelian *)
  SUBGOAL_THEN
   `abelian_group(galois_group (K,M) (iN:adic_number->ccpl)) /\
    abelian_group(galois_group (K,L) (i:adic_number->adic_number_b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
     decomposition_group; ABELIAN_SUBGROUP_GENERATED; CYCLIC_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier(galois_group (K,M) (iN:adic_number->ccpl))
         ==> right_coset (galois_group (K,M) iN)
               (derived_subgroup(galois_group (K,M) iN)) s = {s}) /\
    (!s. s IN group_carrier(galois_group (K,L) (i:adic_number->adic_number_b))
         ==> right_coset (galois_group (K,L) i)
               (derived_subgroup(galois_group (K,L) i)) s = {s})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DERIVED_SUBGROUP_EQ_TRIVIAL; RIGHT_COSET_TRIVIAL];
    ALL_TAC] THEN
  (* the restriction of the Galois group of M over K to L *)
  MP_TAC(ISPECL
   [`i:adic_number->adic_number_b`; `(jW:adic_number_b->ccpl) o
     (i:adic_number->adic_number_b)`; `I:adic_number->adic_number`;
    `jW:adic_number_b->ccpl`; `K:adic_number ring`; `L:adic_number_b ring`;
      `K:adic_number ring`;
    `M:ccpl ring`] GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; RING_HOMOMORPHISM_I; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(ccpl->ccpl)->adic_number_b->adic_number_b`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rr")
     (K ALL_TAC)))) THEN
  (* the Artin element at P *)
  X_GEN_TAC `a:adic_number` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:adic_number`] LOCAL_IDELES_UNIT)
    THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `xa = (ring_1(infinite_adele_ring (k:A ring)),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = P then (a:adic_number)
                else ring_1(fraction_ring(adic_completion_ring
                              (ring_of_integers k) Q))))` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:adic_number` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "local_extension_artin_map")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `(jW:adic_number_b->ccpl) o
     (i:adic_number->adic_number_b)`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g = (artK:adele->complex->complex) xa` THEN
  ABBREV_TAC `s = (art:adele->B->B) xa` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:complex->complex) IN group_carrier
     (galois_group(k:A ring,N:complex ring) ((j:B->complex) o (h:A->B))) /\
    (s:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(g:complex->complex) IN group_carrier DK` THEN
      EXPAND_TAC "DK" THEN SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      EXPAND_TAC "s" THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  (* the Artin element of l is the restriction of that of N *)
  SUBGOAL_THEN `(r1:(complex->complex)->B->B) g = s` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_EQ_OVERFIELD; GROUP_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "tow" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(g:complex->complex) IN group_carrier DK`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(dN:(complex->complex)->ccpl->ccpl) g IN
    group_carrier(galois_group (K,M) (iN:adic_number->ccpl))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER;
      GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the tower rule *)
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`; `M:ccpl ring`;
     `i:adic_number->adic_number_b`;
    `jW:adic_number_b->ccpl`; `rr:(ccpl->ccpl)->adic_number_b->adic_number_b`;
      `a:adic_number`; `(dN:(complex->complex)->ccpl->ccpl) g`]
   LOCAL_EXTENSION_ARTIN_MAP_TOWER) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  (* the restricted element is the map of completions of the Artin element *)
  ASM_SMT_TAC[GALOIS_GROUP_EQ_OVERFIELD; GROUP_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The Artin element from a carry class. Let l/k be cyclic with an Artin map *)
(* art, W over P, sg a generator of the decomposition group D of W, and b a  *)
(* nonzero element of k. If the carry class of sg and of the image of b in   *)
(* L_W, in H^2(D,L_W^x), is the m-th power of the class that corresponds to  *)
(* the fundamental class of L_W over K_P, then art of the idele (b at P, 1   *)
(* elsewhere) is sg^m.                                                       *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_LOCAL_CARRY_CLASS = prove
 (`!k:A ring l:B ring h
   (art:adele->B->B) P W sg b m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
          art /\
        (!x. x IN principal_ideles k
             ==> art x = group_id(galois_group(k,l) h)) /\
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
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        sg IN group_carrier(decomposition_group(k,l) h W) /\
        subgroup_generated (decomposition_group(k,l) h W) {sg} =
        decomposition_group(k,l) h W /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        right_coset
         (subgroup_generated
           (FST(group_cochains (decomposition_group(k,l) h W)
                 (unit_group
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers l) W)),
                  \n x. group_zpow
                         (unit_group
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) W))) x n) 2))
           (group_cocycles (decomposition_group(k,l) h W)
             (unit_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
              \n x. group_zpow
                     (unit_group
                       (fraction_ring(adic_completion_ring
                         (ring_of_integers l) W))) x n)
             (\f y. adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y) 2))
         (group_coboundaries (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y) 2)
         (group_carry_cocycle (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           sg (SND (adele_map l (h b)) W)) =
        group_zpow
         (FST(group_cohomology (decomposition_group(k,l) h W)
               (unit_group
                 (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
                \n x. group_zpow
                       (unit_group
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))) x n)
               (\f y. adic_completion_field_hom
                       (ring_of_integers l,ring_of_integers l) f W W y) 2))
         (group_compatible_cohomology_map (decomposition_group(k,l) h W)
           (unit_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
            \n x. group_zpow
                   (unit_group
                     (fraction_ring(adic_completion_ring
                       (ring_of_integers l) W))) x n)
           (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y)
           2
           (\f x. if x IN ring_carrier
                           (fraction_ring(adic_completion_ring
                             (ring_of_integers l) W))
                  then adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) f W W x
                  else x)
           (\x. x)
           (local_extension_fundamental_class
             (fraction_ring(adic_completion_ring (ring_of_integers k) P),
              fraction_ring(adic_completion_ring (ring_of_integers l) W))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))) m
        ==> art (ring_1(infinite_adele_ring k),
                 RESTRICTION
                  {Q | prime_ideal (ring_of_integers k) Q /\
                       ~(Q = {ring_0 k})}
                  (\Q. if Q = P then SND(adele_map k b) P
                       else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))) =
            group_zpow (decomposition_group(k,l) h W) sg m`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring) h W))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS; NUMBER_FIELD_TOWER_LAW];
    ALL_TAC] THEN
  (* the component of b at P is a unit, and its image in L_W *)
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) P))
              (SND(adele_map k b) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `adele_map (k:A ring) b`]
      IDELE_COMPONENT_UNIT) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_ADELE_MAP; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `b:A` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers (k:A ring),k) I b P =
    SND(adele_map k b) P /\
    finite_adele_map (ring_of_integers (l:B ring),l) I ((h:A->B) b) W =
    SND(adele_map l (h b)) W`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[adele_map]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  (* the claim at the component of b *)
  MP_TAC(SPEC_ALL IDELIC_ARTIN_MAP_LOCAL_ARTIN_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `SND(adele_map (k:A ring) b) P`) THEN
  ASM_REWRITE_TAC[] THEN
  (* the local extension *)
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[discrete_group_module] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`]
   GROUP_MODULE_ZMODULE_UNIT_GROUP) THEN
  REWRITE_TAC[zmodule] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`]
   LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC
   `(sg:B->B) IN group_carrier(decomposition_group(k:A ring,l:B ring) h W)`
  THEN
  UNDISCH_TAC
   `subgroup_generated (decomposition_group(k:A ring,l:B ring) h W) {sg} =
    decomposition_group(k,l) h W` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_carry_cocycle")) (concl th))) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
  THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
  THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h P W`
  THEN
  ABBREV_TAC `DW = decomposition_group(k:A ring,l:B ring) h W` THEN
  ABBREV_TAC
   `dW = \f x. if x IN ring_carrier (L:adic_number_b ring)
               then adic_completion_field_hom
                     (ring_of_integers (l:B ring),ring_of_integers l)
                     f W W x
               else x` THEN
  ABBREV_TAC
   `acW = \f y. adic_completion_field_hom
                 (ring_of_integers (l:B ring),ring_of_integers l)
                 f W W (y:adic_number_b)` THEN
  ABBREV_TAC
   `Mz = (unit_group (L:adic_number_b ring),
          \n x. group_zpow (unit_group (L:adic_number_b ring)) x n)` THEN
  ABBREV_TAC `G = galois_group (K:adic_number ring,L:adic_number_b ring) i`
    THEN
  ABBREV_TAC `a = SND(adele_map (k:A ring) b) P` THEN
  ABBREV_TAC
   `xa = (ring_1(infinite_adele_ring (k:A ring)),
          RESTRICTION
           {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}
           (\Q. if Q = P then (a:adic_number)
                else ring_1(fraction_ring(adic_completion_ring
                              (ring_of_integers k) Q))))` THEN
  REWRITE_TAC[GSYM GROUP_COHOMOLOGY_CLASS_ALT] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g y. y IN ring_carrier (L:adic_number_b ring)
          ==> (dW:(B->B)->adic_number_b->adic_number_b) g y =
            (acW:(B->B)->adic_number_b->adic_number_b) g y`
  (LABEL_TAC "dW") THENL
   [MAP_EVERY EXPAND_TAC ["dW"; "acW"] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (K,L) (i:adic_number->adic_number_b) /\
     field(L:adic_number_b ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the image of a is an invariant unit of L_W *)
  SUBGOAL_THEN
   `(i:adic_number->adic_number_b) a IN
    group_invariants (G:(adic_number_b->adic_number_b)group)
                     (Mz:adic_number_b
                       group#(int->adic_number_b->adic_number_b)) (\f x. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Mz" THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM; UNIT_GROUP] THEN
    ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; GALOIS_GROUP_FIXES;
      RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (DW:(B->B)group) /\
          x IN group_carrier(FST(Mz:adic_number_b
            group#(int->adic_number_b->adic_number_b)))
          ==> (\f x. f x) ((dW:(B->B)->adic_number_b->adic_number_b) g) x =
              (acW:(B->B)->adic_number_b->adic_number_b) g x` ASSUME_TAC THENL
   [EXPAND_TAC "Mz" THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the carry class of the generator dW sg of the Galois group *)
  MP_TAC(ISPECL [`DW:(B->B)group`; `G:(adic_number_b->adic_number_b)group`;
    `Mz:adic_number_b group#(int->adic_number_b->adic_number_b)`;
      `acW:(B->B)->adic_number_b->adic_number_b`;
    `\(f:adic_number_b->adic_number_b) (x:adic_number_b). f x`;
      `dW:(B->B)->adic_number_b->adic_number_b`; `sg:B->B`;
    `(i:adic_number->adic_number_b) a`] GROUP_CARRY_CLASS_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E1") THEN
  (* the pull-back along dW is an isomorphism of the cohomology groups *)
  FIRST_ASSUM(X_CHOOSE_TAC `d_inv:(adic_number_b->adic_number_b)->B->B` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  MP_TAC(ISPECL [`DW:(B->B)group`; `G:(adic_number_b->adic_number_b)group`;
    `Mz:adic_number_b group#(int->adic_number_b->adic_number_b)`;
      `acW:(B->B)->adic_number_b->adic_number_b`;
    `\(f:adic_number_b->adic_number_b) (x:adic_number_b). f x`;
      `dW:(B->B)->adic_number_b->adic_number_b`;
    `d_inv:(adic_number_b->adic_number_b)->B->B`; `2`]
   GROUP_COHOMOLOGY_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     (K ALL_TAC)))) THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[]
     (CONJ (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)
           (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT2) THEN
  ABBREV_TAC
   `Phi = group_compatible_cohomology_map (DW:(B->B)group)
           (Mz:adic_number_b group#(int->adic_number_b->adic_number_b))
             (acW:(B->B)->adic_number_b->adic_number_b) 2
           (dW:(B->B)->adic_number_b->adic_number_b) (\x:adic_number_b. x)`
             THEN
  ABBREV_TAC
   `Psi = group_compatible_cohomology_map
     (G:(adic_number_b->adic_number_b)group)
           (Mz:adic_number_b group#(int->adic_number_b->adic_number_b))
             (\(f:adic_number_b->adic_number_b) (x:adic_number_b). f x)
           2 (d_inv:(adic_number_b->adic_number_b)->B->B) (\x:adic_number_b.
             x)` THEN
  ABBREV_TAC
   `u0 = local_extension_fundamental_class (K:adic_number ring,L:adic_number_b
     ring) i` THEN
  ABBREV_TAC
   `cl = group_cohomology_class (G:(adic_number_b->adic_number_b)group)
          (Mz:adic_number_b group#(int->adic_number_b->adic_number_b)) (\f x.
            f x) 2
          (group_carry_cocycle G Mz ((dW:(B->B)->adic_number_b->adic_number_b)
            sg) ((i:adic_number->adic_number_b) a))` THEN
  (* dW sg generates the Galois group *)
  MP_TAC(ISPECL [`DW:(B->B)group`; `G:(adic_number_b->adic_number_b)group`;
                 `dW:(B->B)->adic_number_b->adic_number_b`; `sg:B->B`]
    GROUP_ISOMORPHISM_CYCLIC_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the class cl is the m-th power of the fundamental class *)
  ABBREV_TAC
   `H2G = FST(group_cohomology (G:(adic_number_b->adic_number_b)group)
               (Mz:adic_number_b group#(int->adic_number_b->adic_number_b))
                 (\f x. f x) 2)` THEN
  ABBREV_TAC
   `H2D = FST(group_cohomology (DW:(B->B)group)
               (Mz:adic_number_b group#(int->adic_number_b->adic_number_b))
               (acW:(B->B)->adic_number_b->adic_number_b) 2)` THEN
  SUBGOAL_THEN
   `(cl:((num->adic_number_b->adic_number_b)->adic_number_b)->bool) IN
     group_carrier H2G` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cl"; "H2G"] THEN
    ASM_SIMP_TAC[GROUP_COHOMOLOGY_CLASS_IN_CARRIER; GROUP_CARRY_COCYCLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow H2G
     (u0:((num->adic_number_b->adic_number_b)->adic_number_b)->bool) m IN
    group_carrier H2G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Phi:(((num->adic_number_b->adic_number_b)->adic_number_b)->bool)->((num->
     B->B)->adic_number_b)->bool) cl = Phi (group_zpow H2G u0 m)`
  (LABEL_TAC "PP") THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cl:((num->adic_number_b->adic_number_b)->adic_number_b)->bool) =
     group_zpow H2G u0 m` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the carry formula of the local Artin map *)
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`;
     `i:adic_number->adic_number_b`;
    `(dW:(B->B)->adic_number_b->adic_number_b) sg`; `a:adic_number`; `m:int`]
   LOCAL_EXTENSION_ARTIN_MAP_CARRY) THEN
  ASM_REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule;
    SET_RULE `{a:X} = {b} <=> a = b`] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW; GROUP_ISOMORPHISM; GROUP_ZPOW]);;

remove_type_abbrev "ncpl";;
remove_type_abbrev "ccpl";;

the_interface := idelic_artin_local_saved_interface;;
type_invention_error := idelic_artin_local_saved_tie;;
