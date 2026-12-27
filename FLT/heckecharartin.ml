(* ========================================================================= *)
(* A character of the Galois group of an abelian extension of number fields  *)
(* as a Hecke character of finite order (Langlands-Tunnell).                 *)
(*                                                                           *)
(* Statement (HCA_ARTIN_MAP_CHARACTERS). Let l / k be an extension of number *)
(* fields, Galois through h with abelian Galois group. Then there is a map   *)
(* art from the ideles of k onto galois_group(k,l) h such that for every     *)
(* group homomorphism psi from galois_group(k,l) h to C^x = unit_group       *)
(* complex_ring, chi = psi o art is a Hecke character of k of finite order   *)
(* (finite_order_hecke_character k chi: a homomorphism of the ideles         *)
(* unit_group(adele_ring k) to C^x, 1 on principal_ideles k, continuous for  *)
(* idele_topology k, with chi^n = 1 for some n > 0) such that at EVERY       *)
(* nonzero prime P of O_k chi is unramified iff psi is, and then chi takes   *)
(* at the uniformizer idele the value of psi at the Frobenius element:       *)
(*                                                                           *)
(*   hecke_unramified_at k chi P <=> artin_unramified_at (k,l) h psi P,      *)
(*   artin_unramified_at (k,l) h psi P                                       *)
(*   ==> chi(uniformizer_idele k P) = artin_local_value (k,l) h psi P        *)
(*                                                                           *)
(* (artin_local_value is the value of psi at the Frobenius element of the    *)
(* prime of O_l over P that it chooses); psi is unramified outside a finite  *)
(* set S of primes (any base field k, with or without real places), and chi  *)
(* is 1 on the ideles with finite part 1 that are positive at the real       *)
(* embeddings.                                                               *)
(*                                                                           *)
(* Route. chi = psi o art for the Artin map art of                           *)
(* IDELIC_ARTIN_RECIPROCITY_ABELIAN (FLT/cft_artin.ml): an epimorphism of    *)
(* the ideles of k onto the Galois group whose kernel is the principal       *)
(* ideles times the idelic norms from l and which is idele_frobenius_outside *)
(* (k,l) h S (the product of the Frobenius elements to the valuations,       *)
(* FLT/idele_frobenius.ml) on the ideles that are 1 modulo a modulus m0      *)
(* supported in S (idele_adjuster k m0 x 1), where S is a finite set of      *)
(* primes that contains the ramified ones. HCA_IDELIC_ARTIN_MAP restates     *)
(* that theorem with three additions. (1) art is continuous for the discrete *)
(* topology of the Galois group: its kernel contains the image of the idelic *)
(* norm, which is open (IDELIC_NORM_IMAGE_OPEN, FLT/cft_descent.ml), so the  *)
(* kernel is open (OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE) and    *)
(* CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE                                *)
(* (Multivariate/profinite_groups.ml) applies. (2) art is 1 on the unit      *)
(* ideles that are 1 modulo m0, where all valuations vanish                  *)
(* (IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES), in particular on the ideles with   *)
(* finite part 1 that are positive at the real embeddings                    *)
(* (IDELE_ADJUSTER_INFINITE_IDELE). (3) At a prime P outside S, art of the   *)
(* uniformizer idele is the Frobenius element: that idele is 1 modulo m0     *)
(* (IDELE_ADJUSTER_UNIFORMIZER_IDELE, from PRIME_IDELE_ADJUSTER_ONE of       *)
(* FLT/artin_symbol.ml) and has valuation 1 at P and 0 elsewhere             *)
(* (IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE, from                          *)
(* IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE of FLT/artin_symbol.ml).              *)
(*                                                                           *)
(* The local statement at an arbitrary prime P, ramified in l or not         *)
(* (HCA_ARTIN_MAP_CHARACTER_LOCAL), comes from the local compatibility of    *)
(* the Artin map: for a unit c of the completion K_P, art of the local idele *)
(* of c, divided by the v(c)-th power of the Frobenius element at Q over P,  *)
(* lies in the inertia group of Q (IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN,   *)
(* FLT/cft_local.ml), and the inertia group is the image of the local units  *)
(* of valuation 0 (DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN, *)
(* FLT/cft_local_odd.ml). The units of valuation 0 are higher_units_at       *)
(* (ring_of_integers k) P 0 (HCA_LOCAL_IDELE_HIGHER_UNITS) and the           *)
(* uniformizer idele is the local idele of a unit of valuation 1             *)
(* (HCA_UNIFORMIZER_IDELE_LOCAL). So psi o art is 1 on the local units at P  *)
(* iff psi is 1 on the inertia group, and if it is, psi o art takes the      *)
(* value of psi at the Frobenius element on the uniformizer idele.           *)
(* HCA_ARTIN_MAP_CHARACTERS adds, for the same art, S and m0, the properties *)
(* of psi o art for every character psi at once: a homomorphism as a         *)
(* composition; 1 on the principal ideles by the kernel; continuous as art   *)
(* is; of finite order since the Galois group is finite                      *)
(* (GROUP_POW_GROUP_ORDER); it admits the modulus m0 (hecke_admits_modulus); *)
(* the local statement at every prime; psi is unramified outside S since the *)
(* inertia groups are trivial there.                                         *)
(*                                                                           *)
(* General lemmas: GROUP_POW_UNIT_GROUP_COMPLEX_RING,                        *)
(* OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE,                        *)
(* HCA_UNIFORMIZER_IDELE_LOCAL, IDELE_ADJUSTER_INFINITE_IDELE,               *)
(* NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT,                                    *)
(* IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES, HCA_LOCAL_IDELE_HIGHER_UNITS,        *)
(* IDELE_ADJUSTER_UNIFORMIZER_IDELE and                                      *)
(* IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE.                                *)
(* HCA_UNIFORMIZER_IDELE_VALUATION of FLT/heckechar.ml: the uniformizer      *)
(* idele is a unit idele with infinite part 1, valuation 1 at P and 0 at the *)
(* other primes.                                                             *)
(*                                                                           *)
(* The file loads FLT/cft_descent.ml (the open norm subgroup),               *)
(* FLT/heckechar.ml, FLT/adele_galois.ml and FLT/artinabelian.ml             *)
(* (artin_local_value, artin_unramified_at; its closure contains             *)
(* FLT/cft_artin.ml, FLT/cft_local.ml and FLT/cft_local_odd.ml).             *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 30 theorems of this file are kept.  *)

needs "FLT/cft_descent.ml";;
needs "FLT/heckechar.ml";;
needs "FLT/adele_galois.ml";;
needs "FLT/artinabelian.ml";;

let heckecharartin_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Section 1. General lemmas. Powers in C^x.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_UNIT_GROUP_COMPLEX_RING = prove
 (`!(z:complex) n. group_pow (unit_group complex_ring) z n = z pow n`,
  REWRITE_TAC[UNIT_GROUP_POW; COMPLEX_RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The subgroup of the principal ideles times the idelic norms of a Galois   *)
(* extension is open in the ideles (it contains the image of the idelic      *)
(* norm, which is open).                                                     *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> open_in (idele_topology k)
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l)))))`,
  ASM_SMT_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_HOMOMORPHIC_IMAGE;
    GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF;
    OPEN_IN_SUBGROUP_NEIGHBOURHOOD; TOPOLOGICAL_GROUP_IDELES;
    IDELIC_NORM_IMAGE_OPEN; IN_SUBGROUP_ID; GROUP_SETMUL_INC;
    GROUP_SETMUL_NORMAL_SUBGROUP_LEFT; ABELIAN_GROUP_NORMAL_SUBGROUP;
    ABELIAN_UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Local ideles (component c at P, 1 elsewhere, infinite part 1): c lies in  *)
(* higher_units_at (ring_of_integers k) P 0 iff c is a unit of the           *)
(* completion and the local idele has valuation 0 at P; the uniformizer      *)
(* idele is the local idele of a unit of valuation 1.                        *)
(* ------------------------------------------------------------------------- *)

let HCA_LOCAL_IDELE_HIGHER_UNITS = prove
 (`!(k:A ring) P (t:adic_number).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (t IN higher_units_at (ring_of_integers k) P 0 <=>
             ring_unit (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) P)) t /\
             finite_adele_valuation (ring_of_integers k) P
              (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                ~(Q = {ring_0 k})}
                (\Q. if Q = P then t
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q)))) =
             &0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (t:adic_number)`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`; `0`]
      HIGHER_UNITS_AT_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y = RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                         ~(Q = {ring_0 k})}
         (\Q. if Q = P then (t:adic_number)
              else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers k) Q)))` THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers k))
              (y:finite_adele) /\
    y P = (t:adic_number)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:adic_number`]
        LOCAL_IDELES_UNIT) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING];
      EXPAND_TAC "y" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[HIGHER_UNITS_AT_FINITE_ADELE_VALUATION;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let HCA_UNIFORMIZER_IDELE_LOCAL = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?c. ring_unit (fraction_ring(adic_completion_ring
                             (ring_of_integers k) P)) c /\
                finite_adele_valuation (ring_of_integers k) P
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then c
                        else ring_1(fraction_ring(adic_completion_ring
                                                  (ring_of_integers k) Q)))) =
                &1 /\
                uniformizer_idele k P =
                (ring_1(infinite_adele_ring k),
                 RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                  ~(Q = {ring_0 k})}
                  (\Q. if Q = P then c
                       else ring_1(fraction_ring(adic_completion_ring
                                                 (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `finite_adele_map (ring_of_integers k,k) I
     (@w:A. w IN ring_carrier(ring_of_integers k) /\
            ~(w = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P w = &1) P` THEN
  MP_TAC(SPEC_ALL HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (MP_TAC o SPEC `P:A->bool`))) THEN
  ASM_REWRITE_TAC[uniformizer_idele] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING;
    RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1 o CONJUNCT2)
  THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Moduli: the uniformizer idele at P is 1 modulo every m that P does not    *)
(* contain, and an idele with finite part 1 that is positive at the real     *)
(* embeddings is a unit idele that is 1 modulo every m (idele_adjuster k m x *)
(* 1). The prime of O_l over P chosen by the Frobenius maps. The Frobenius   *)
(* map outside S is 1 on the unit ideles and is the Frobenius element at P   *)
(* on the uniformizer idele of a prime P outside S.                          *)
(* ------------------------------------------------------------------------- *)

let IDELE_ADJUSTER_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (m:A->bool) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(m SUBSET P)
        ==> idele_adjuster k m (uniformizer_idele k P) (ring_1 k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_IDELE_ADJUSTER_ONE THEN
  EXISTS_TAC `P:A->bool` THEN
  MP_TAC(SPEC_ALL HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; uniformizer_idele; RESTRICTION]);;

let IDELE_ADJUSTER_INFINITE_IDELE = prove
 (`!(k:A ring) (m:A->bool)
    (x:adele).
        number_field k /\ ring_unit (adele_ring k) x /\
        SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
        (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
        ==> x IN unit_ideles_outside k {} /\
            idele_adjuster k m x (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P
             (ring_1(finite_adele_ring(ring_of_integers(k:A ring)))) = &0 /\
            ring_1(finite_adele_ring(ring_of_integers k)) P =
            ring_1(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1; RING_OF_INTEGERS; FINITE_ADELE_RING;
      RESTRICTION; IN_ELIM_THM; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE;
    RING_UNIT_1; RING_OF_INTEGERS; idele_adjuster; IDELE_ADJUSTER_DIV_ONE;
    RING_1; NUMBER_FIELD_IMP_FIELD; FIELD_NONTRIVIAL;
      DEDEKIND_RING_OF_INTEGERS]);;

let NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> prime_ideal (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q) /\
            IMAGE h P SUBSET
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD]);;

let IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) S u.
        number_field k /\ u IN unit_ideles_outside k {}
        ==> idele_frobenius_outside (k,l) h S u =
            group_id(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_frobenius_outside] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers k) Q (SND(u:adele)) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC `u IN unit_ideles_outside (k:A ring) {}` THEN
    ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM; FINITE_UNIT_IDELES_OUTSIDE;
      DEDEKIND_RING_OF_INTEGERS; NOT_IN_EMPTY];
    REWRITE_TAC[GROUP_ZPOW_0]]);;

let IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) S P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN S)
        ==> idele_frobenius_outside (k,l) h S (uniformizer_idele k P) =
            frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_FROBENIUS_OUTSIDE_PRIME_IDELE THEN
  ASM_SMT_TAC[HCA_UNIFORMIZER_IDELE_VALUATION]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The Artin map of an abelian extension:                         *)
(* IDELIC_ARTIN_RECIPROCITY_ABELIAN with its continuity for the discrete     *)
(* topology, its values on the unit ideles that are 1 modulo m0 and on the   *)
(* ideles with finite part 1, and its values at the uniformizer ideles of    *)
(* the primes outside S.                                                     *)
(* ------------------------------------------------------------------------- *)

let HCA_IDELIC_ARTIN_MAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art S m0.
              group_epimorphism
                (unit_group(adele_ring k),galois_group(k,l) h) art /\
              group_kernel
                (unit_group(adele_ring k),galois_group(k,l) h) art =
              group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))) /\
              continuous_map
                (idele_topology k,
                 discrete_topology(group_carrier(galois_group(k,l) h)))
                art /\
              FINITE S /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN S) /\
                     prime_ideal (ring_of_integers l) Q /\
                     IMAGE h P SUBSET Q
                     ==> group_carrier(inertia_group(k,l) h
                           (ring_of_integers l) Q) = {I}) /\
              ring_ideal (ring_of_integers k) m0 /\
              ~(m0 = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ m0 SUBSET P
                   ==> P IN S) /\
              (!x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x) /\
              (!u. u IN unit_ideles_outside k {} /\
                   idele_adjuster k m0 u (ring_1 k)
                   ==> art u = group_id(galois_group(k,l) h)) /\
              (!x. ring_unit (adele_ring k) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
                   (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
                   ==> art x = group_id(galois_group(k,l) h)) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN S)
                   ==> art(uniformizer_idele k P) =
                       frobenius_element (k,l) h (ring_of_integers l)
                        (@Q. prime_ideal (ring_of_integers l) Q /\
                             IMAGE h P SUBSET Q))`,
  ASM_SMT_TAC[IDELIC_ARTIN_RECIPROCITY_ABELIAN; group_kernel;
    group_epimorphism; IDELE_FROBENIUS_OUTSIDE_UNIT_IDELES;
    CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE; TOPOLOGICAL_GROUP_IDELES;
    OPEN_IN_PRINCIPAL_IDELES_SETMUL_IDELIC_NORM_IMAGE;
    IDELE_ADJUSTER_INFINITE_IDELE; IDELE_ADJUSTER_UNIFORMIZER_IDELE;
    IDELE_FROBENIUS_OUTSIDE_UNIFORMIZER_IDELE]);;

(* ------------------------------------------------------------------------- *)
(* A map on the ideles whose kernel is the product of the principal ideles   *)
(* and the norms from l is 1 on the principal ideles, and 1 exactly on that  *)
(* product.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HCA_ARTIN_MAP_KERNEL_CLAUSES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) art.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        group_kernel
          (unit_group(adele_ring k),galois_group(k,l) h) art =
        group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k,l) h)
                 (group_carrier(unit_group(adele_ring l))))
        ==> (!x. x IN principal_ideles k
                 ==> art x = group_id(galois_group(k,l) h)) /\
            (!x. x IN group_carrier(unit_group(adele_ring k))
                 ==> (art x = group_id(galois_group(k,l) h) <=>
                      x IN group_setmul (unit_group(adele_ring k))
                            (principal_ideles k)
                            (IMAGE (idelic_norm (k,l) h)
                              (group_carrier(unit_group(adele_ring l))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")))) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`;
    `IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
           (group_carrier(unit_group(adele_ring l)))`]
   (CONJUNCT2 GROUP_SETMUL_INC)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_HOMOMORPHIC_IMAGE;
      GROUP_HOMOMORPHISM_IDELIC_NORM; CARRIER_SUBGROUP_OF];
    REMOVE_THEN "ker" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[group_kernel; SUBSET; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Characters. The local statement at an arbitrary nonzero prime  *)
(* P for a map art with the properties of IDELIC_ARTIN_RECIPROCITY_ABELIAN:  *)
(* psi o art is unramified at P iff psi is, and then its value at the        *)
(* uniformizer idele is the value of psi at the Frobenius element.           *)
(* ------------------------------------------------------------------------- *)

let HCA_ARTIN_MAP_CHARACTER_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B)
    (art:adele->B->B)
    (psi:(B->B)->complex) P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_epimorphism
          (unit_group(adele_ring k),galois_group(k,l) h) art /\
        group_kernel
          (unit_group(adele_ring k),galois_group(k,l) h) art =
        group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k,l) h)
                 (group_carrier(unit_group(adele_ring l)))) /\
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
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> (hecke_unramified_at k (psi o art) P <=>
             artin_unramified_at (k,l) h psi P) /\
            (artin_unramified_at (k,l) h psi P
             ==> psi(art(uniformizer_idele k P)) =
                 artin_local_value (k,l) h psi P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  MP_TAC(SPEC_ALL HCA_ARTIN_MAP_KERNEL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring(k:A ring)))
        ==> art x IN group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[artin_unramified_at; artin_local_value] THEN
  ABBREV_TAC
   `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\
             IMAGE (h:A->B) P SUBSET Q` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  ABBREV_TAC
   `ph = frobenius_element (k:A ring,l:B ring) (h:A->B)
           (ring_of_integers l) Q0` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `c:adic_number` (INST [`Q0:B->bool`,`Q:B->bool`] (SPEC_ALL(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`]
     IDELIC_ARTIN_MAP_LOCAL_INERTIA_ABELIAN)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "loc") THEN
  ASM_CASES_TAC
   `!s. s IN group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
                            (ring_of_integers l) Q0)
        ==> (psi:(B->B)->complex) s = Cx(&1)` THEN
  ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[hecke_unramified_at; hecke_local_character; o_THM;
       HCA_LOCAL_IDELE_HIGHER_UNITS; GROUP_ZPOW_0; group_div; GROUP_INV_ID;
       GROUP_MUL_RID; LOCAL_IDELES_UNIT];
      MP_TAC(SPEC_ALL HCA_UNIFORMIZER_IDELE_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:adic_number` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC `c:adic_number`) THEN
      ASM_SIMP_TAC[GROUP_ZPOW_1] THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      MP_TAC(ISPECL
       [`galois_group(k:A ring,l:B ring) (h:A->B)`;
        `unit_group complex_ring`; `psi:(B->B)->complex`]
       GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; LOCAL_IDELES_UNIT]) THEN
      REWRITE_TAC[group_div; UNIT_GROUP_COMPLEX_RING] THEN
      SUBGOAL_THEN `~((psi:(B->B)->complex) ph = Cx(&0))` MP_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                             unit_group complex_ring) psi` THEN
        ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
          UNIT_GROUP_COMPLEX_RING; IN_ELIM_THM];
        MATCH_ACCEPT_TAC(COMPLEX_FIELD
         `!a b. ~(b = Cx(&0)) ==> a * inv b = Cx(&1) ==> a = b`)]];
    REWRITE_TAC[hecke_unramified_at; hecke_local_character; o_THM] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `art:adele->B->B`;
      `P:A->bool`; `Q0:B->bool`;
      `\c:adic_number.
          (ring_1(infinite_adele_ring(k:A ring)),
           RESTRICTION {P' | prime_ideal (ring_of_integers k) P' /\
                             ~(P' = {ring_0 k})}
            (\P'. if P' = P then c
                  else ring_1(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) P'))))`]
     DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE_ABELIAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `s:B->B`) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[HCA_LOCAL_IDELE_HIGHER_UNITS]]);;

(* ------------------------------------------------------------------------- *)
(* For one Artin map art, with S and m0: psi o art is a Hecke character of   *)
(* finite order for every character psi of the Galois group, with the local  *)
(* statement at every prime.                                                 *)
(* ------------------------------------------------------------------------- *)

let HCA_ARTIN_MAP_CHARACTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art S m0.
              group_epimorphism
                (unit_group(adele_ring k),galois_group(k,l) h) art /\
              group_kernel
                (unit_group(adele_ring k),galois_group(k,l) h) art =
              group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                (IMAGE (idelic_norm (k,l) h)
                       (group_carrier(unit_group(adele_ring l)))) /\
              continuous_map
                (idele_topology k,
                 discrete_topology(group_carrier(galois_group(k,l) h)))
                art /\
              FINITE S /\
              (!P. P IN S
                   ==> prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})) /\
              (!P Q. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN S) /\
                     prime_ideal (ring_of_integers l) Q /\
                     IMAGE h P SUBSET Q
                     ==> group_carrier(inertia_group(k,l) h
                           (ring_of_integers l) Q) = {I}) /\
              ring_ideal (ring_of_integers k) m0 /\
              ~(m0 = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ m0 SUBSET P
                   ==> P IN S) /\
              (!x. idele_adjuster k m0 x (ring_1 k)
                   ==> art x = idele_frobenius_outside (k,l) h S x) /\
              (!u. u IN unit_ideles_outside k {} /\
                   idele_adjuster k m0 u (ring_1 k)
                   ==> art u = group_id(galois_group(k,l) h)) /\
              (!x. ring_unit (adele_ring k) x /\
                   SND x = ring_1(finite_adele_ring(ring_of_integers k)) /\
                   (!g. g IN real_embeddings k ==> &0 < Re(FST x g))
                   ==> art x = group_id(galois_group(k,l) h)) /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN S)
                   ==> art(uniformizer_idele k P) =
                       frobenius_element (k,l) h (ring_of_integers l)
                        (@Q. prime_ideal (ring_of_integers l) Q /\
                             IMAGE h P SUBSET Q)) /\
              !psi. group_homomorphism
                     (galois_group(k,l) h,unit_group complex_ring) psi
                    ==> finite_order_hecke_character k (psi o art) /\
                        hecke_admits_modulus k (psi o art) m0 /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})
                             ==> (hecke_unramified_at k (psi o art) P <=>
                                  artin_unramified_at (k,l) h psi P) /\
                                 (artin_unramified_at (k,l) h psi P
                                  ==> psi(art(uniformizer_idele k P)) =
                                      artin_local_value (k,l) h psi P)) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ ~(P IN S)
                             ==> artin_unramified_at (k,l) h psi P) /\
                        (!x. ring_unit (adele_ring k) x /\
                             SND x =
                             ring_1(finite_adele_ring(ring_of_integers k)) /\
                             (!g. g IN real_embeddings k
                                  ==> &0 < Re(FST x g))
                             ==> psi(art x) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCA_IDELIC_ARTIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `art:adele->B->B` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `S:(A->bool)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m0:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `psi:(B->B)->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `(psi:(B->B)->complex)(group_id(galois_group(k:A ring,l:B ring) h)) =
    Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_OF_ID; UNIT_GROUP_COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[finite_order_hecke_character; hecke_character; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_COMPOSE];
    MP_TAC(SPEC_ALL HCA_ARTIN_MAP_KERNEL_CLAUSES) THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
      TOPSPACE_EUCLIDEAN];
    EXISTS_TAC
     `CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))` THEN
    ASM_SMT_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW;
      NUMBER_FIELD_IMP_FIELD; CARD_EQ_0; GROUP_CARRIER_NONEMPTY;
      GROUP_POW_UNIT_GROUP_COMPLEX_RING; GROUP_HOMOMORPHISM_POW;
      GROUP_POW_GROUP_ORDER; GROUP_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[hecke_admits_modulus; o_THM];
    ASM_SMT_TAC[HCA_ARTIN_MAP_CHARACTER_LOCAL];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_IDEAL_ABOVE_SELECT) THEN
    ASM_SMT_TAC[artin_unramified_at; GALOIS_GROUP];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

the_interface := heckecharartin_saved_interface;;
