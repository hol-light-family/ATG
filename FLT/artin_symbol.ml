(* ========================================================================= *)
(* Artin symbols on ideles: the norm and Frobenius indices on the ideles     *)
(* congruent to 1. Let l/k be a cyclic Galois extension of number fields     *)
(* through h, unramified outside a finite set S of nonzero primes of O_k,    *)
(* and let m be a nonzero modulus of O_k supported on S. Write J_m for the   *)
(* group of ideles x with idele_adjuster k m x (ring_1 k)                    *)
(* (FLT/idele_adjusters.ml): the unit ideles that are congruent to 1         *)
(* modulo m at the primes containing m and positive at the real places. The  *)
(* idele Frobenius map art_S (idele_frobenius_outside of                     *)
(* FLT/idele_frobenius.ml) maps J_m onto Gal(l/k), so J_m/(J_m INTER ker     *)
(* art_S) has [l:k] elements, and J_m/(J_m INTER k^x N(I_l)) has [l:k]       *)
(* elements too. Moreover a unit idele that is congruent to 1 to the         *)
(* admissible depth at S and positive at the real places is an idelic norm   *)
(* from l (in the adjuster form). FLT/cyclotomic_reciprocity.ml combines     *)
(* these with the cyclotomic case into the reciprocity law.                  *)
(*                                                                           *)
(* The file loads FLT/idele_frobenius.ml, FLT/second_inequality.ml,          *)
(* FLT/ideleclass_cohomology.ml, FLT/localfield_normdepth.ml,                *)
(* FLT/localfield_galois.ml and FLT/idele_adjusters.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "FLT/idele_frobenius.ml";;
needs "FLT/second_inequality.ml";;
needs "FLT/ideleclass_cohomology.ml";;
needs "FLT/localfield_normdepth.ml";;
needs "FLT/localfield_galois.ml";;
needs "FLT/idele_adjusters.ml";;

(* ------------------------------------------------------------------------- *)
(* Prime ideles (PRIME_IDELE_EXISTS, IDELIC_NORM_PRIME_IDELE,                *)
(* IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE).                                     *)
(*                                                                           *)
(* For a nonzero prime P of O_k there is a prime idele: a unit idele with    *)
(* infinite part 1, components exactly 1 at the nonzero primes Q <> P and    *)
(* v_P = 1 (PRIME_IDELE_EXISTS, from FINITE_IDELE_UNIFORMIZER of             *)
(* FLT/ideles.ml). If Q over P has residue degree 1, the idelic norm of a    *)
(* prime idele at Q is a prime idele at P (IDELIC_NORM_PRIME_IDELE): away    *)
(* from P it is a product of norms of 1, and v_P comes from                  *)
(* FINITE_IDELIC_NORM_VALUATION of FLT/adele_basechange.ml. An idele with    *)
(* v_P = 1 at a nonzero prime P outside S and v = 0 at the other nonzero     *)
(* primes has art_S equal to Frob_P (IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE).   *)
(* ------------------------------------------------------------------------- *)

let PRIME_IDELE_EXISTS = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?x. x IN group_carrier(unit_group(adele_ring k)) /\
                FST x = ring_1(infinite_adele_ring k) /\
                (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
                     ~(Q = P)
                     ==> SND x Q =
                         ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q))) /\
                finite_adele_valuation (ring_of_integers k) P (SND x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
    FINITE_IDELE_UNIFORMIZER) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:finite_adele` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `b = RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                         ~(Q = {ring_0(ring_of_integers k)})}
         (\Q. if Q = P then (a:finite_adele) P
              else ring_1(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) Q)))` THEN
  EXISTS_TAC `ring_1(infinite_adele_ring (k:A ring)), (b:finite_adele)` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0(k:A ring)})
        ==> (b:finite_adele) Q =
            if Q = P then a P
            else ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING;
                RING_UNIT_1] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING]) THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL];
      ASM_SMT_TAC[RING_UNIT_1; RING_OF_INTEGERS];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) &&
        can (find_term
          ((=) `b:finite_adele`)) (concl th))) THEN
      EXPAND_TAC "b" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_1; SUBRING_GENERATED]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[finite_adele_valuation]]);;

let IDELIC_NORM_PRIME_IDELE = prove
 (`!k:A ring l:B ring h P Q y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers l) h Q = 1 /\
        y IN group_carrier(unit_group(adele_ring l)) /\
        FST y = ring_1(infinite_adele_ring l) /\
        (!Q'. prime_ideal (ring_of_integers l) Q' /\ ~(Q' = {ring_0 l}) /\
              ~(Q' = Q)
              ==> SND y Q' =
                  ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q'))) /\
        finite_adele_valuation (ring_of_integers l) Q (SND y) = &1
        ==> idelic_norm (k,l) h y IN group_carrier(unit_group(adele_ring k)) /\
            FST(idelic_norm (k,l) h y) = ring_1(infinite_adele_ring k) /\
            (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
                  ~(P' = P)
                  ==> SND(idelic_norm (k,l) h y) P' =
                      ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))) /\
            finite_adele_valuation (ring_of_integers k) P
             (SND(idelic_norm (k,l) h y)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (l:B ring)))
      (SND(y:adele_b))` ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; IDELE_FINITE_PART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers l) Q' /\ IMAGE (h:A->B) P SUBSET Q'
         ==> ~(Q' = {ring_0 l})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEAL_ABOVE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_SIMP_TAC[idelic_norm; infinite_idelic_norm; INFINITE_ADELE_RING;
      RESTRICTION; CPRODUCT_EQ_1; ring_homomorphism_extensions;
      IN_ELIM_THM; complex_embeddings];
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[idelic_norm; finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
      RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q':B->bool = Q)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':A->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[ALGEBRA_NORM_1;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION];
    ASM_SIMP_TAC[idelic_norm; FINITE_IDELIC_NORM_VALUATION;
      RING_OF_INTEGERS] THEN
    TRANS_TAC EQ_TRANS
     `isum {Q' | prime_ideal (ring_of_integers l) Q' /\
                 IMAGE (h:A->B) P SUBSET Q'}
           (\Q'. if Q' = Q then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `Q':B->bool = Q` THEN ASM_REWRITE_TAC[] THENL
       [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN
       `finite_adele_valuation (ring_of_integers l) Q' (SND(y:adele_b)) = &0`
      (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q':B->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS; finite_adele_valuation; FINITE_ADELE_RING;
        RESTRICTION; IN_ELIM_THM];
      ASM_REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM]]]);;

(* For an idele whose only finite place of nonzero valuation is P, outside   *)
(* S: art_S is the power of Frob_P by the valuation at P.                    *)

let IDELE_FROBENIUS_OUTSIDE_LOCAL = prove
 (`!k:A ring l:B ring h S P
   (x:adele).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> finite_adele_valuation (ring_of_integers k) Q (SND x) = &0)
        ==> idele_frobenius_outside (k,l) h S x =
            group_zpow (galois_group(k,l) h)
             (frobenius_element (k,l) h (ring_of_integers l)
               (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
             (finite_adele_valuation (ring_of_integers k) P (SND x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_frobenius_outside] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B)) {P}
     (\P. group_zpow (galois_group(k,l) h)
           (frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
           (finite_adele_valuation (ring_of_integers k) P
            (SND(x:adele))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_SUPERSET; SING_SUBSET; RING_OF_INTEGERS;
     GROUP_ZPOW_0];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_SUM_SING] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD;
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP; GROUP_ZPOW]);;

let IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE = prove
 (`!k:A ring l:B ring h S P
    (x:adele).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> finite_adele_valuation (ring_of_integers k) Q (SND x) = &0) /\
        finite_adele_valuation (ring_of_integers k) P (SND x) = &1
        ==> idele_frobenius_outside (k,l) h S x =
            frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD;
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP; GROUP_ZPOW_1]);;

(* ------------------------------------------------------------------------- *)
(* The group J_m and admissible moduli (DEDEKIND_VALUATION_INV_CONGRUENT_1,  *)
(* IDELE_MUL_INV_COMPONENTS, IDELE_ADJUSTER_ONE, PRIME_IDELE_ADJUSTER_ONE,   *)
(* IDELE_ADJUSTER_ONE_SUBGROUP, IDELE_ADJUSTER_RATIO_ONE,                    *)
(* ADMISSIBLE_MODULUS_EXISTS).                                               *)
(*                                                                           *)
(* An idele x is an adjuster for m over 1 iff it is a unit idele whose       *)
(* component at each nonzero prime P containing m has valuation 0 and is 1   *)
(* or congruent to 1 to depth v_P(m), and whose real components have         *)
(* positive real part (IDELE_ADJUSTER_ONE). So a prime idele at a nonzero    *)
(* prime P not containing m (1 at infinity and at the primes other than P)   *)
(* is an adjuster for m over 1 (PRIME_IDELE_ADJUSTER_ONE). The finite        *)
(* components of a unit idele are nonzero elements of the completions        *)
(* (IDELE_COMPONENT_NONZERO of FLT/ideles.ml), products and inverses of      *)
(* unit ideles are taken componentwise (IDELE_MUL_INV_COMPONENTS), and       *)
(* congruence to 1 passes to inverses (DEDEKIND_VALUATION_INV_CONGRUENT_1,   *)
(* the companion of DEDEKIND_VALUATION_MUL_CONGRUENT_1 of                    *)
(* FLT/idele_adjusters.ml). Hence J_m is a subgroup of the ideles            *)
(* (IDELE_ADJUSTER_ONE_SUBGROUP), and u/a lies in J_m when u is an adjuster  *)
(* for m over a (IDELE_ADJUSTER_RATIO_ONE). For a finite set S of nonzero    *)
(* primes and any n there is a nonzero ideal m contained in exactly the      *)
(* primes of S with v_P(m) at least the depth 1 + (index p n + 1) v_P(p) at  *)
(* each P in S, where p is the residue characteristic                        *)
(* (ADMISSIBLE_MODULUS_EXISTS, by DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS).     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_VALUATION_INV_CONGRUENT_1 = prove
 (`!r k (h:A->B) P n x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (r,k) h P x = &0 /\
        (x = ring_1 k \/
         &n <= dedekind_valuation (r,k) h P (ring_sub k x (ring_1 k)))
        ==> ~(ring_inv k x = ring_0 k) /\
            dedekind_valuation (r,k) h P (ring_inv k x) = &0 /\
            (ring_inv k x = ring_1 k \/
             &n <= dedekind_valuation (r,k) h P
                     (ring_sub k (ring_inv k x) (ring_1 k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  SUBGOAL_THEN `~(ring_inv k x = ring_0 k:B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_RZERO; FIELD_NONTRIVIAL; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_INV; INT_NEG_0] THEN
  ASM_CASES_TAC `x = ring_1 k:B` THENL
   [ASM_SIMP_TAC[RING_INV_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_inv k x) (ring_1 k) =
    ring_mul k (ring_neg k (ring_sub k x (ring_1 k))) (ring_inv k x):B`
  SUBST1_TAC THENL
   [MP_TAC(INST [`ring_inv k x:B`,`y:B`] (RING_RULE
     `ring_mul k x y = ring_1 k
      ==> ring_sub k y (ring_1 k) =
          ring_mul k (ring_neg k (ring_sub k x (ring_1 k))) (y:B)`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_NEG_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0;
    DEDEKIND_VALUATION_MUL; RING_NEG; DEDEKIND_VALUATION_INV;
    field_of_fractions; DEDEKIND_VALUATION_NEG;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_INV]);;

let IDELE_MUL_INV_COMPONENTS = prove
 (`!k:A ring x y.
        ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
        ==> (!g. g IN complex_embeddings k
                 ==> FST(ring_mul (adele_ring k) x y) g = FST x g * FST y g /\
                     FST(ring_inv (adele_ring k) x) g = inv(FST x g)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> SND(ring_mul (adele_ring k) x y) P =
                     ring_mul (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                      (SND x P) (SND y P) /\
                     SND(ring_inv (adele_ring k) x) P =
                     ring_inv (fraction_ring(adic_completion_ring
                                              (ring_of_integers k) P))
                      (SND x P))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p:(A->complex)->complex`; `q:finite_adele`; `p':(A->complex)->complex`;
    `q':finite_adele`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (prod_ring (infinite_adele_ring k)
                        (finite_adele_ring (ring_of_integers k))) (p,q) =
    (ring_inv (infinite_adele_ring k) (p:(A->complex)->complex),
     ring_inv (finite_adele_ring (ring_of_integers k))
      (q:finite_adele))` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[PROD_RING; IN_CROSS; RING_UNIT_IN_CARRIER; RING_INV;
      RING_MUL_RINV];
    ALL_TAC] THEN
  REWRITE_TAC[PROD_RING] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_INV_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
      RESTRICTION];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k):A})}`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `\P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
                 (P:A->bool))
                 {a | ring_regular (adic_completion_ring
                        (ring_of_integers k) P) a})
               (ring_carrier(adic_completion_ring (ring_of_integers k) P))`;
    `q:finite_adele`] RING_INV_RESTRICTED_PRODUCT_RING) THEN
  ASM_SIMP_TAC[GSYM finite_adele_ring; RING_OF_INTEGERS; RESTRICTION;
    IN_ELIM_THM]);;

let IDELE_ADJUSTER_ONE = prove
 (`!k:A ring m x.
        number_field k
        ==> (idele_adjuster k m x (ring_1 k) <=>
             ring_unit (adele_ring k) x /\
             (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  m SUBSET P
                  ==> dedekind_valuation
                       (adic_completion_ring (ring_of_integers k) P,
                        fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P))
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               a})
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) P)
                         (IMAGE (adic_completion_ring_map
                                  (ring_of_integers k) P) P))
                       (SND x P) = &0 /\
                      (SND x P =
                       ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) P)) \/
                       &(if m = {ring_0 k} then 0
                         else ideal_valuation (ring_of_integers k) P m) <=
                       dedekind_valuation
                        (adic_completion_ring (ring_of_integers k) P,
                         fraction_ring(adic_completion_ring
                                        (ring_of_integers k) P))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                a})
                        (ideal_generated
                          (adic_completion_ring (ring_of_integers k) P)
                          (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) P) P))
                        (ring_sub (fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) P))
                          (SND x P)
                          (ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k)
                                                 P)))))) /\
             (!g. g IN real_embeddings k ==> &0 < Re(FST x g)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_adjuster; RING_1] THEN
  ASM_CASES_TAC `ring_unit (adele_ring k) (x:adele)` THEN
  ASM_SIMP_TAC[IDELE_ADJUSTER_DIV_ONE; NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL;
    finite_adele_valuation; FINITE_ADELE_RING_SUB; FINITE_ADELE_RING;
    RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]);;

let PRIME_IDELE_ADJUSTER_ONE = prove
 (`!k:A ring m P pv.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(m SUBSET P) /\
        pv IN group_carrier(unit_group(adele_ring k)) /\
        FST pv = ring_1(infinite_adele_ring k) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> SND pv Q =
                 ring_1(fraction_ring(adic_completion_ring
                                       (ring_of_integers k) Q)))
        ==> idele_adjuster k m pv (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(pv:adele) IN group_carrier(unit_group(adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ASM_SMT_TAC[DEDEKIND_VALUATION_1; DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; field_of_fractions];
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; real_embeddings; IN_ELIM_THM;
      RE_CX; REAL_LT_01]]);;

let IDELE_ADJUSTER_ONE_SUBGROUP = prove
 (`!k:A ring m.
        number_field k
        ==> {x | idele_adjuster k m x (ring_1 k)} subgroup_of
            unit_group(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE
   (ASSUME `number_field(k:A ring)`)] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_UNIT_1; adele_ring; PROD_RING; FINITE_ADELE_RING;
      INFINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS;
      real_embeddings; RE_CX; REAL_LT_01] THEN
    ASM_SMT_TAC[DEDEKIND_VALUATION_1; DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:adele g.
      ring_unit (adele_ring k) x /\ g IN real_embeddings (k:A ring)
      ==> real(FST x g) /\ ~(FST x g = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING;
                RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_EMBEDDINGS_CNJ; REAL_CNJ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:adele` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_INV; IDELE_MUL_INV_COMPONENTS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_INV_CONGRUENT_1;
       DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; DEDEKIND_RING_OF_INTEGERS;
       RING_OF_INTEGERS];
      ASM_SIMP_TAC[real_embeddings; IN_ELIM_THM; RE_COMPLEX_INV_GT_0;
        IDELE_MUL_INV_COMPONENTS]];
    REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; IDELE_MUL_INV_COMPONENTS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_MUL_CONGRUENT_1;
       DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; DEDEKIND_RING_OF_INTEGERS;
       RING_OF_INTEGERS];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN real_embeddings k` THEN
    SIMP_TAC[real_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[real; complex_mul; RE; REAL_LT_MUL; IDELE_MUL_INV_COMPONENTS]]]);;

let IDELE_ADJUSTER_RATIO_ONE = prove
 (`!k:A ring m u a.
        number_field k /\ idele_adjuster k m u a
        ==> idele_adjuster k m (ring_div (adele_ring k) u (adele_map k a))
                           (ring_1 k)`,
  ASM_SMT_TAC[idele_adjuster; ring_div; RING_UNIT_MUL; RING_UNIT_INV;
    RING_UNIT_ADELE_MAP; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
    IDELE_ADJUSTER_DIV_ONE; RING_1; FIELD_NONTRIVIAL]);;

let ADMISSIBLE_MODULUS_EXISTS = prove
 (`!k:A ring n S.
        number_field k /\ FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> ?m. ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k}) /\
                (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                     ==> (m SUBSET P <=> P IN S)) /\
                (!P. P IN S
                     ==> !p. prime p /\ ring_of_num k p IN P
                             ==> 1 + (index p n + 1) *
                                     ideal_valuation (ring_of_integers k) P
                                      (ideal_generated (ring_of_integers k)
                                        {ring_of_num k p})
                                 <= ideal_valuation (ring_of_integers k) P m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `\P. if P IN S
         then 1 + (index (ring_char(quotient_ring (ring_of_integers k) P)) n +
                   1) *
                  ideal_valuation (ring_of_integers k) P
                   (ideal_generated (ring_of_integers k)
                     {ring_of_num (k:A ring)
                       (ring_char(quotient_ring (ring_of_integers k) P))})
         else 0`]
   DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; IDEAL_VALUATION_EQ_0;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_NUM_IN_PRIME_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Norms of deep units (NUMBER_FIELD_COMPLETION_NORM_DEPTH,                  *)
(* IDELIC_NORM_ADMISSIBLE_UNITS).                                            *)
(*                                                                           *)
(* Let l/k be Galois and let Q be a prime of O_l over a nonzero prime p of   *)
(* O_k. If d is at least the depth for n = [l:k], every z in the completion  *)
(* k_p with z = 1 or v_p(z - 1) >= d is the norm of an element of l_Q        *)
(* (NUMBER_FIELD_COMPLETION_NORM_DEPTH). This is DVR_UNIT_NORM_DEPTH of      *)
(* FLT/localfield_normdepth.ml for the complete discrete valuation ring of   *)
(* k_p. The local Galois group Gal(l_Q/k_p) is isomorphic to D_Q             *)
(* (NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP of                         *)
(* FLT/localfield_galois.ml), so its order divides [l:k]. The ramification   *)
(* of the residue prime comes from NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM *)
(* of FLT/second_inequality.ml, and ALGEBRA_TRACE_NORM_GALOIS turns the      *)
(* Galois product into algebra_norm. Suppose l/k is unramified outside S and *)
(* m is contained in each P in S with v_P(m) of at least the depth. Then     *)
(* every u in J_m with valuation 0 at the nonzero primes outside S is an     *)
(* idelic norm from l (IDELIC_NORM_ADMISSIBLE_UNITS). At the primes of S the *)
(* local norms come from NUMBER_FIELD_COMPLETION_NORM_DEPTH. Outside S they  *)
(* are the unramified norms of units                                         *)
(* (NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM of FLT/sidele_cohomology.ml).    *)
(* At the real places u is positive, and IDELIC_NORM_LOCAL_NORMS of          *)
(* FLT/adele_basechange.ml assembles the local norms.                        *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_COMPLETION_NORM_DEPTH = prove
 (`!k:A ring l:B ring h p Q z d.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        (!q. prime q /\ ring_of_num k q IN p
             ==> 1 + (index q (extension_degree(k,l) h) + 1) *
                     ideal_valuation (ring_of_integers k) p
                      (ideal_generated (ring_of_integers k) {ring_of_num k q})
                 <= d) /\
        z IN ring_carrier(fraction_ring(adic_completion_ring
                                         (ring_of_integers k) p)) /\
        (z = ring_1(fraction_ring(adic_completion_ring
                                   (ring_of_integers k) p)) \/
         &d <= dedekind_valuation
                (adic_completion_ring (ring_of_integers k) p,
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                  {a | ring_regular (adic_completion_ring
                                      (ring_of_integers k) p) a})
                (ideal_generated (adic_completion_ring (ring_of_integers k) p)
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
                (ring_sub (fraction_ring(adic_completion_ring
                                          (ring_of_integers k) p))
                  z (ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) p)))))
        ==> ?y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                 (ring_of_integers l) Q)) /\
                algebra_norm
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                  fraction_ring(adic_completion_ring (ring_of_integers l) Q))
                 (adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) h p Q) y = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `R = adic_completion_ring (ring_of_integers (k:A ring)) p` THEN
  ABBREV_TAC `kp = fraction_ring(R:(num->A->bool) ring)` THEN
  ABBREV_TAC
   `lq = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
                                            Q)` THEN
  ABBREV_TAC
   `hq = adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
          (h:A->B) p Q` THEN
  ABBREV_TAC
   `g = ring_fractionate (R:(num->A->bool) ring) {a | ring_regular R a}` THEN
  ABBREV_TAC
   `M = ideal_generated (R:(num->A->bool) ring)
         (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) p)
                p)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_1 (kp:adic_number ring)` THENL
   [EXISTS_TAC `ring_1 (lq:adic_number_b ring)` THEN
    ASM_SMT_TAC[RING_1; ALGEBRA_NORM_1; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_char(quotient_ring R (M:(num->A->bool)->bool)) = q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD;
     DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; ISOMORPHIC_RING_CHAR;
     RING_OF_NUM_IN_PRIME_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `q:num`]
    NUMBER_FIELD_ADIC_COMPLETION_IDEAL_OF_NUM) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  ABBREV_TAC `e = ideal_valuation (ring_of_integers (k:A ring)) p
                   (ideal_generated (ring_of_integers k)
                     {ring_of_num k q})` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field (kp:adic_number ring) /\
    ring_monomorphism(R,kp)
     (g:(num->A->bool)->adic_number)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN ring_carrier R /\ ~(w = ring_0 R) /\
        (g:(num->A->bool)->adic_number) w =
        ring_sub kp z (ring_1 kp)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`R:(num->A->bool) ring`; `kp:adic_number ring`;
      `g:(num->A->bool)->adic_number`;
      `M:(num->A->bool)->bool`] DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub kp z (ring_1 (kp:adic_number ring))` o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1) THEN
    ASM_SIMP_TAC[IN_IMAGE; IN_ELIM_THM; RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_SUB_EQ_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_1 R) (w:num->A->bool) IN ring_carrier R /\
    (g:(num->A->bool)->adic_number)
     (ring_add R (ring_1 R) w) = z /\
    ring_sub R (ring_add R (ring_1 R) w) (ring_1 R) = w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_1] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
          `ring_monomorphism(R,kp) (g:(num->A->bool)->adic_number)`));
                   RING_1] THEN
      MP_TAC(ISPECL
       [`R:(num->A->bool) ring`; `kp:adic_number ring`;
        `g:(num->A->bool)->adic_number`] RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      DISCH_THEN(K ALL_TAC) THEN
      W(MATCH_MP_TAC o RING_RULE o snd) THEN
      ASM_SIMP_TAC[RING_1];
      RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:num->A->bool) IN
    ideal_pow R M (1 + (index q (extension_degree(k,l) (h:A->B)) + 1) * e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_IN_IDEAL_POW_VALUATION; DEDEKIND_VALUATION_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(LABEL_TAC "iso" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `fraction_field_map (R,kp)
     (g:(num->A->bool)->adic_number) lq
     (ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) Q)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) Q) a} o
      adic_completion_ring_hom (ring_of_integers l) Q (h:A->B)) = hq`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [EXPAND_TAC "hq" THEN REWRITE_TAC[adic_completion_field_hom] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(k,l) (h:A->B))) /\
    CARD(group_carrier(galois_group(k,l) h)) = extension_degree(k,l) h /\
    FINITE(group_carrier(decomposition_group(k,l) h Q)) /\
    CARD(group_carrier(decomposition_group(k,l) h Q)) divides
    extension_degree(k,l) h /\
    ~(CARD(group_carrier(decomposition_group(k,l) h Q)) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD;
      FINITE_GALOIS_GROUP; GALOIS_EXTENSION_EQ_CARD; decomposition_group;
      SUBGROUP_SUBGROUP_GENERATED; FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET;
      LAGRANGE_THEOREM; CARD_EQ_0; GROUP_ID];
    ALL_TAC] THEN
  USE_THEN "iso" (fun th ->
    let th' = MATCH_MP GROUP_ISOMORPHISM_IMP_ISOMORPHIC th in
    MAP_EVERY ASSUME_TAC
     [th'; MATCH_MP ISOMORPHIC_GROUP_CARD_EQ th';
      MATCH_MP ISOMORPHIC_GROUP_FINITENESS th']) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(kp,lq)
      (hq:adic_number->
          adic_number_b))) /\
    CARD(group_carrier(galois_group(kp,lq) hq)) =
    CARD(group_carrier(decomposition_group(k,l) (h:A->B) Q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(kp,lq)
     (hq:adic_number->
         adic_number_b) /\
    galois_extension(kp,lq) hq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; EXTENSION_DEGREE_EQ_0;
     GALOIS_EXTENSION_EQ_CARD; NUMBER_FIELD_COMPLETION_DEGREE;
       DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; DEDEKIND_RING_OF_INTEGERS;
       RING_OF_INTEGERS; field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(extension_degree(k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD;
     EXTENSION_DEGREE_EQ_0; finite_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:(num->A->bool) ring`; `kp:adic_number ring`; `lq:adic_number_b ring`;
    `g:(num->A->bool)->adic_number`; `hq:adic_number-> adic_number_b`;
    `M:(num->A->bool)->bool`; `q:num`; `e:num`;
    `extension_degree(k,l) (h:A->B)`;
    `ring_add R (ring_1 R) (w:num->A->bool)`] DVR_UNIT_NORM_DEPTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:adic_number_b` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `y:adic_number_b` THEN
  SUBGOAL_THEN `ring_unit (lq:adic_number_b ring) (y:adic_number_b)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:adic_number_b) IN
      group_carrier(unit_group
        (lq:adic_number_b ring))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
    check ((=) `hq:adic_number-> adic_number_b` o rand o concl)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MP_TAC(ISPECL [`hq:adic_number-> adic_number_b`; `kp:adic_number ring`;
    `lq:adic_number_b ring`; `y:adic_number_b`] ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER; group_module_norm; UNIT_GROUP_SUM;
    IN_GALOIS_GROUP; RING_UNIT_HOMOMORPHIC_IMAGE;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism]);;

let IDELIC_NORM_ADMISSIBLE_UNITS = prove
 (`!k:A ring l:B ring h S m u.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        ~(m = {ring_0 k}) /\
        (!P. P IN S
             ==> m SUBSET P /\
                 !q. prime q /\ ring_of_num k q IN P
                     ==> 1 + (index q (extension_degree(k,l) h) + 1) *
                             ideal_valuation (ring_of_integers k) P
                              (ideal_generated (ring_of_integers k)
                                {ring_of_num k q})
                         <= ideal_valuation (ring_of_integers k) P m) /\
        idele_adjuster k m u (ring_1 k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN S)
             ==> finite_adele_valuation (ring_of_integers k) P (SND u) = &0)
        ==> u IN IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `idele_adjuster (k:A ring) m u (ring_1 k)` THEN
  ASM_REWRITE_TAC[MATCH_MP IDELE_ADJUSTER_ONE (ASSUME `number_field(k:A ring)`)]
    THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL IDELIC_NORM_LOCAL_NORMS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:A->bool) IN S` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `index`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "dedekind_valuation"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC NUMBER_FIELD_COMPLETION_NORM_DEPTH THEN
    EXISTS_TAC `ideal_valuation (ring_of_integers k) (p:A->bool) m` THEN
    ASM_SIMP_TAC[IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`;
                 `SND(u:adele) (p:A->bool)`]
    NUMBER_FIELD_COMPLETION_UNRAMIFIED_NORM) THEN
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_UNIT; DEDEKIND_RING_OF_INTEGERS;
    IDELE_FINITE_PART; RING_UNIT_IN_CARRIER;
      RING_CARRIER_SUBRING_GENERATED_SUBSET; IDELE_COMPONENT_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The norm index on J_m (IDELE_ADJUSTER_NORM_GROUP,                         *)
(* IDELE_ADJUSTER_NORM_INDEX).                                               *)
(*                                                                           *)
(* For every nonzero modulus m, J_m INTER k^x N(I_l) = (J_m INTER k^x) (J_m  *)
(* INTER N(I_l)) (IDELE_ADJUSTER_NORM_GROUP), by IDELE_ADJUSTER_EXISTS in l  *)
(* for the modulus m O_l and IDELE_ADJUSTER_IDELIC_NORM of                   *)
(* FLT/idele_adjusters.ml. Since every idele is a principal idele times an   *)
(* element of J_m, the group J_m/(J_m INTER k^x N(I_l)) is isomorphic to     *)
(* I_k/k^x N(I_l), which has [l:k] elements when l/k is cyclic               *)
(* (IDELE_ADJUSTER_NORM_INDEX;                                               *)
(* IDELE_NORM_INDEX_CYCLIC of FLT/ideleclass_cohomology.ml).                 *)
(* The facts about k^x N(I_l) are IDELE_NORM_GROUP_SUBGROUP; the counting    *)
(* step (a subgroup J that a homomorphism maps onto H has as many cosets     *)
(* modulo the kernel as H has elements) is                                   *)
(* QUOTIENT_SUBGROUP_KERNEL_HAS_SIZE.                                        *)
(* ------------------------------------------------------------------------- *)

let IDELE_ADJUSTER_NORM_GROUP = prove
 (`!k:A ring l:B ring h m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k})
        ==> {x | idele_adjuster k m x (ring_1 k) /\
                 x IN group_setmul (unit_group(adele_ring k))
                       (principal_ideles k)
                       (IMAGE (idelic_norm (k,l) h)
                              (group_carrier(unit_group(adele_ring l))))} =
            group_setmul (unit_group(adele_ring k))
             {x | idele_adjuster k m x (ring_1 k) /\ x IN principal_ideles k}
             {x | idele_adjuster k m x (ring_1 k) /\
                  x IN IMAGE (idelic_norm (k,l) h)
                         (group_carrier(unit_group(adele_ring l)))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m x (ring_1 k) <=> x IN J`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PRINCIPAL_IDELES_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "N") THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; group_setmul] THEN
  X_GEN_TAC `x:adele` THEN EQ_TAC THENL [ALL_TAC;
   ASM_SMT_TAC[IN_SUBGROUP_MUL]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:adele` (X_CHOOSE_THEN `w:adele` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC
   `(w:adele) IN
    IMAGE (idelic_norm (k,l) (h:A->B))
          (group_carrier(unit_group(adele_ring l)))` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:adele_b`
    STRIP_ASSUME_TAC o REWRITE_RULE[IN_IMAGE]) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers l) (ideal_generated
    (ring_of_integers (l:B ring)) (IMAGE (h:A->B) m)) /\
                ~(ideal_generated (ring_of_integers l) (IMAGE h m) = {ring_0
                  l})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS_IDEAL_EXTENSION;
                 NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ideal_generated (ring_of_integers (l:B ring))
    (IMAGE (h:A->B) m)`; `y:adele_b`] IDELE_ADJUSTER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_TAC `b:B`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m:A->bool`;
                 `y:adele_b`; `b:B`] IDELE_ADJUSTER_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l /\ ~(b = ring_0 l) /\
                algebra_norm (k,l) (h:A->B) b IN ring_carrier k /\
                ~(algebra_norm (k,l) h b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[idele_adjuster]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = adele_map (k:A ring) (algebra_norm (k,l) (h:A->B) b)` THEN
  SUBGOAL_THEN `c IN principal_ideles (k:A ring) /\ ring_unit (adele_ring k)
    c` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[principal_ideles; FUN_IN_IMAGE; FIELD_UNIT;
     NUMBER_FIELD_IMP_FIELD; RING_UNIT_ADELE_MAP];
    ALL_TAC] THEN
  ABBREV_TAC `z = ring_div (adele_ring k) (idelic_norm (k,l) (h:A->B) y) c` THEN
  SUBGOAL_THEN `(z:adele) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SMT_TAC[IDELE_ADJUSTER_RATIO_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:adele) IN
                IMAGE (idelic_norm (k,l) (h:A->B))
                  (group_carrier(unit_group(adele_ring l)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_div (adele_ring l) (y:adele_b) (adele_map l (b:B))` THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (adele_map l (b:B))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring l) (y:adele_b)` ASSUME_TAC THENL
     [UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    USE_THEN "N" (fun th -> ASM_SIMP_TAC
     [ring_div; RING_UNIT_MUL; RING_UNIT_INV; IDELIC_NORM_ADELE_MAP;
      REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]
       (MATCH_MP GROUP_HOMOMORPHISM_MUL th);
      REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]
       (MATCH_MP GROUP_HOMOMORPHISM_INV th)]) THEN
    EXPAND_TAC "z" THEN EXPAND_TAC "c" THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul (adele_ring k) a (c:adele)` THEN
  EXISTS_TAC `z:adele` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a:adele) /\
                ring_unit (adele_ring k) (w:adele)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(a:adele) IN principal_ideles k` THEN
      UNDISCH_TAC `principal_ideles (k:A ring) subgroup_of unit_group
        (adele_ring k)` THEN
      ASM_SIMP_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
      USE_THEN "N" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
        IN_ELIM_THM] THEN
      UNDISCH_TAC `y IN group_carrier (unit_group (adele_ring (l:B ring)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = ring_mul (adele_ring k) w (ring_inv (adele_ring k)
    (c:adele))` SUBST_ALL_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[ring_div]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl
    th) = `w:adele`)) THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  ABBREV_TAC `ny = idelic_norm (k,l) (h:A->B) y` THEN
  CONJ_TAC THENL [ALL_TAC;
   MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
    `ring_mul (r:Z ring) c ci = ring_1 r
     ==> ring_mul r a w = ring_mul r (ring_mul r a c) (ring_mul r w ci)`)) THEN
   ASM_SIMP_TAC[RING_MUL_RINV; RING_UNIT_IN_CARRIER; RING_INV]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[IN_SUBGROUP_MUL; UNIT_GROUP]] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) a c =
    ring_mul (adele_ring k) (ring_mul (adele_ring k) a ny)
     (ring_inv (adele_ring k) (ring_mul (adele_ring (k:A ring)) ny (ring_inv
       (adele_ring k) c)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_INV_INV; RING_UNIT_IN_CARRIER;
      RING_INV] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:Z ring) w wi = ring_1 r
      ==> ring_mul r a c =
          ring_mul r (ring_mul r a w) (ring_mul r wi c)`)) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_UNIT_IN_CARRIER; RING_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[UNIT_GROUP; IN_SUBGROUP_MUL; IN_SUBGROUP_INV]);;

(* If a homomorphism f : G -> H maps a subgroup J onto H, then J modulo the  *)
(* kernel of f on J has as many elements as H.                               *)

let QUOTIENT_SUBGROUP_KERNEL_HAS_SIZE = prove
 (`!G H (f:A->B) J n.
        group_homomorphism(G,H) f /\ J subgroup_of G /\
        IMAGE f J = group_carrier H /\ group_carrier H HAS_SIZE n
        ==> group_carrier(quotient_group (subgroup_generated G J)
                           {x | x IN J /\ f x = group_id H}) HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (J:A->bool)`; `H:B group`; `f:A->B`]
    FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; group_kernel;
               group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_CARD_EQ; CARD_HAS_SIZE_CONG]);;

let IDELE_ADJUSTER_NORM_INDEX = prove
 (`!k:A ring l:B ring h m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        ring_ideal (ring_of_integers k) m /\ ~(m = {ring_0 k})
        ==> group_carrier(quotient_group
              (subgroup_generated (unit_group(adele_ring k))
                 {x | idele_adjuster k m x (ring_1 k)})
              {x | idele_adjuster k m x (ring_1 k) /\
                   x IN group_setmul (unit_group(adele_ring k))
                         (principal_ideles k)
                         (IMAGE (idelic_norm (k,l) h)
                                (group_carrier(unit_group(adele_ring l))))})
            HAS_SIZE extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_NORM_GROUP_SUBGROUP) THEN
  MP_TAC(SPEC_ALL IDELE_NORM_INDEX_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
                 (group_carrier(unit_group(adele_ring l))))` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. idele_adjuster (k:A ring) m x (ring_1 k) <=> x IN J`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `NG normal_subgroup_of unit_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN J /\ x IN NG} =
    {x | x IN J /\
         right_coset (unit_group(adele_ring (k:A ring))) NG x =
         group_id(quotient_group (unit_group(adele_ring k)) NG)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[QUOTIENT_GROUP; RIGHT_COSET_EQ_SUBGROUP;
     SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC QUOTIENT_SUBGROUP_KERNEL_HAS_SIZE THEN ASM_SIMP_TAC[ETA_AX;
    GROUP_HOMOMORPHISM_RIGHT_COSET; QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `C:adele->bool` THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (u:adele)` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:adele) IN group_carrier (unit_group (adele_ring k))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL IDELE_ADJUSTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
  EXISTS_TAC `ring_div (adele_ring k) (u:adele) (adele_map k (a:A))`
        THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "J" THEN ASM_SMT_TAC[IDELE_ADJUSTER_RATIO_ONE]] THEN
  ABBREV_TAC `c = adele_map (k:A ring) a` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (c:adele) /\ c IN principal_ideles k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_ADELE_MAP; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
     principal_ideles; FUN_IN_IMAGE; idele_adjuster];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ring_div; RING_UNIT_MUL;
      RING_UNIT_INV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div; UNIT_GROUP; ring_div] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ring_mul (adele_ring k) u (ring_inv (adele_ring
     k) c))
      (ring_inv (adele_ring k) u) = ring_inv (adele_ring (k:A ring)) c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:Z ring) u ui = ring_1 r
      ==> ring_mul r (ring_mul r u ci) ui = ci`)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  ASM_SMT_TAC[UNIT_GROUP; IN_SUBGROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius index on J_m (RESIDUE_DEGREE_I,                             *)
(* NUMBER_FIELD_FROBENIUS_GENERATED,                                         *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS,                               *)
(* IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE,                              *)
(* IDELE_ADJUSTER_FROBENIUS_INDEX).                                          *)
(*                                                                           *)
(* If l/k is cyclic and unramified outside a finite S, the Frobenius         *)
(* elements Frob_P of the nonzero primes P outside S generate Gal(l/k)       *)
(* (NUMBER_FIELD_FROBENIUS_GENERATED). Suppose they generate a proper        *)
(* subgroup K. Its fixed field M is a nontrivial cyclic extension of k       *)
(* (NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD of FLT/localfield_galois.ml,    *)
(* GALOIS_CORRESPONDENCE_NORMAL, GALOIS_GROUP_RESTRICTION).                  *)
(* NUMBER_FIELD_NONSPLIT_PRIME_EXISTS of FLT/second_inequality.ml then       *)
(* gives a prime P outside S and a prime Q_M of O_M over it with nontrivial  *)
(* decomposition group. But Q_M is unramified over P                         *)
(* (NUMBER_FIELD_RAMIFICATION_INDEX_TOWER), so its                           *)
(* decomposition group is generated by its Frobenius element                 *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS of ANT/nf_decomposition.ml).  *)
(* That element is the restriction to M of the Frobenius of a prime of O_l   *)
(* over Q_M (NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT of                      *)
(* FLT/idele_frobenius.ml, with residue degree 1 by RESIDUE_DEGREE_I),       *)
(* which lies in K and so is the identity on M. When m is supported on S,    *)
(* the prime ideles of the primes outside S lie in J_m. So IMAGE art_S J_m   *)
(* contains the subgroup generated by the Frob_P                             *)
(* (IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS) and is all of Gal(l/k)       *)
(* (IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE). By the first isomorphism   *)
(* theorem, J_m/(J_m INTER ker art_S) then has [l:k] elements                *)
(* (IDELE_ADJUSTER_FROBENIUS_INDEX).                                         *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DEGREE_I = prove
 (`!r P:A->bool. maximal_ideal r P ==> residue_degree (r,r) I P = 1`,
  ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; residue_degree; I_O_ID; QUOTIENT_RING;
    SIMPLE_IMAGE; SUBRING_GENERATED_RING_CARRIER; EXTENSION_DEGREE_REFL;
    FIELD_QUOTIENT_RING]);;

let NUMBER_FIELD_FROBENIUS_GENERATED = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I})
        ==> group_carrier
             (subgroup_generated (galois_group(k,l) h)
               {frobenius_element (k,l) h (ring_of_integers l)
                 (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)
                | P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S)}) =
            group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CYCLIC_IMP_ABELIAN_GROUP) THEN
  ABBREV_TAC
   `X = {frobenius_element (k,l) h (ring_of_integers l)
          (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) P SUBSET Q)
         | P | prime_ideal (ring_of_integers k) P /\
               ~(P = {ring_0 k}) /\ ~(P IN S)}` THEN
  ABBREV_TAC
   `K = group_carrier(subgroup_generated (galois_group(k,l) (h:A->B))
                                         X)` THEN
  SUBGOAL_THEN `(K:(B->B)->bool) subgroup_of galois_group(k,l) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(K:(B->B)->bool) SUBSET group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `K = group_carrier(galois_group(k,l) (h:A->B))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `K:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fixed_field l (K:(B->B)->bool) subfield_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_FIXED_FIELD; IN_GALOIS_GROUP;
     RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET fixed_field l (K:(B->B)->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET_TRANS; IMAGE_SUBSET_FIXED_FIELD_GALOIS_GROUP;
     FIXED_FIELD_ANTIMONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `normal_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_CORRESPONDENCE_NORMAL;
     CARRIER_SUBGROUP_GENERATED_SUBGROUP; ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(k,subfield_generated l (fixed_field l K)) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[galois_extension] THEN
    MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
                   `subfield_generated l (fixed_field l (K:(B->B)->bool))`;
                   `l:B ring`] SEPARABLE_EXTENSION_SUBFIELD) THEN
    ASM_SMT_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
      GALOIS_IMP_SEPARABLE_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l (fixed_field l K)) =
    fixed_field l (K:(B->B)->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `fixed_field l (K:(B->B)->bool)`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cyclic_group(galois_group(k,subfield_generated l (fixed_field l K))
                  (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CYCLIC_GROUP_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(extension_degree(k,subfield_generated l (fixed_field l K)) (h:A->B) =
      1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(K = group_carrier(galois_group(k,l) (h:A->B)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `K = group_carrier(galois_group(subfield_generated l (fixed_field l K),l)
                         (I:B->B))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_GALOIS_GROUP; I_THM] THEN
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `IMAGE:(A->B)->(A->bool)->B->bool`)) THEN
    ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `subfield_generated l (fixed_field l (K:(B->B)->bool))`;
                 `h:A->B`; `S:(A->bool)->bool`]
    NUMBER_FIELD_NONSPLIT_PRIME_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `QM:B->bool`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (K:(B->B)->bool))` THEN
  SUBGOAL_THEN `field(M:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,M) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`; `QM:B->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) P SUBSET Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l) Q) = {I}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers k,ring_of_integers M) (h:A->B) QM = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                   `QM:B->bool`; `Q:B->bool`]
      NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_O_ID] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[MULT_EQ_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,M) (h:A->B) (ring_of_integers M) QM) = {I}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `P:A->bool`; `QM:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q IN K`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `X:(B->B)->bool`]
      SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_INTER]) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP];
      MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_PRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "X" THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `frobenius_element (k,M) (h:A->B) (ring_of_integers M) QM = I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`; `k:A ring`;
                   `M:B ring`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT) THEN
    SUBGOAL_THEN
     `{z | z IN ring_carrier(ring_of_integers M) /\ I z IN Q} = QM:B->bool`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`; `QM:B->bool`;
                     `Q:B->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM; RESIDUE_DEGREE_I;
      DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL; DEDEKIND_RING_OF_INTEGERS;
      RING_OF_INTEGERS; GROUP_POW_1] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN ASM_SMT_TAC[IN_FIXED_FIELD;
      IN_GALOIS_GROUP; permutes];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(group_carrier(decomposition_group(k,M) (h:A->B) QM) = {I})` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "decomposition_group"
                             with Failure _ -> false)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "subgroup_generated"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SMT_TAC[SUBGROUP_GENERATED_MINIMAL; TRIVIAL_SUBGROUP_OF;
    GALOIS_GROUP; SING_SUBSET; GROUP_ID; SUBGROUP_GENERATED]);;

let IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> group_carrier
             (subgroup_generated (galois_group(k,l) h)
               {frobenius_element (k,l) h (ring_of_integers l)
                 (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)
                | P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ ~(P IN S)})
            SUBSET
            IMAGE (idele_frobenius_outside (k,l) h S)
                  {x | idele_adjuster k m x (ring_1 k)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE;
      IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM; IDELE_ADJUSTER_ONE_SUBGROUP]] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PRIME_IDELE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:adele` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `x:adele` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`]
      FINITE_ADELE_VALUATION_1) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
      finite_adele_valuation; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM];
    ASM_SMT_TAC[PRIME_IDELE_ADJUSTER_ONE]]);;

let IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> IMAGE (idele_frobenius_outside (k,l) h S)
                  {x | idele_adjuster k m x (ring_1 k)} =
            group_carrier(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP; group_homomorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(SPEC_ALL IDELE_ADJUSTER_ONE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ASM_SMT_TAC[NUMBER_FIELD_FROBENIUS_GENERATED;
      IDELE_FROBENIUS_OUTSIDE_ADJUSTER_FROBENIUS; CYCLIC_IMP_ABELIAN_GROUP]]);;

let IDELE_ADJUSTER_FROBENIUS_INDEX = prove
 (`!k:A ring l:B ring h S m.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> P IN S)
        ==> group_carrier(quotient_group
              (subgroup_generated (unit_group(adele_ring k))
                 {x | idele_adjuster k m x (ring_1 k)})
              {x | idele_adjuster k m x (ring_1 k) /\
                   idele_frobenius_outside (k,l) h S x =
                   group_id(galois_group(k,l) h)})
            HAS_SIZE extension_degree(k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `galois_group(k:A ring,l:B ring) h`;
    `idele_frobenius_outside (k:A ring,l:B ring) h S`;
    `{x | idele_adjuster (k:A ring) m x (ring_1 k)}`;
    `extension_degree(k:A ring,l:B ring) h`]
   QUOTIENT_SUBGROUP_KERNEL_HAS_SIZE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM; CYCLIC_IMP_ABELIAN_GROUP;
               IDELE_ADJUSTER_ONE_SUBGROUP] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE];
    ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD; HAS_SIZE;
      FINITE_GALOIS_GROUP; GALOIS_EXTENSION_EQ_CARD]]);;
