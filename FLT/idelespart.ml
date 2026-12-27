(* ========================================================================= *)
(* The s-part of an idele and the s-part measure of the ideles.              *)
(*                                                                           *)
(* The definitions idele_part_at and s_part_measure, and general lemmas on   *)
(* the s-part map (units, multiplicativity, the adeles that are their own    *)
(* s-part) and on the unit ideles outside s (they contain the boxes of level *)
(* 0 outside s, are open, and are measurable for a Haar measure).            *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/floor.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "Library/pocklington.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
type_invention_error := true;;

let idelespart_saved_interface = !the_interface;;
prioritize_num();;

(* idele_part_at k s x:                                                      *)
(* keep the infinite part and the finite components at the primes of s,     *)
(* put 1 at every other nonzero prime.                                       *)

let idele_part_at = new_definition
 `idele_part_at (k:A ring) (s:(A->bool)->bool)
    (x:adele) =
        FST x,
        RESTRICTION {q | prime_ideal (ring_of_integers k) q /\
                         ~(q = {ring_0 (ring_of_integers k)})}
          (\q. if q IN s then SND x q
               else ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) q)))`;;

(* s_part_measure k s m: the pushforward under the s-part map of the idelic *)
(* Haar measure m (a hypothesis of the theorems, as in idelefundomain.ml)   *)
(* restricted to the ideles that are units outside s.                       *)

let s_part_measure = new_definition
 `s_part_measure (k:A ring) (s:(A->bool)->bool)
    (m:adele measure_space) =
        pushforward_measure (idele_part_at k s)
          {x | ring_unit (adele_ring k) x}
          (restrict_measure m (unit_ideles_outside k s))`;;

(* An idele that is a unit outside s is a unit of the adele ring.            *)

let UNIT_IDELES_OUTSIDE_IMP_UNIT = prove
 (`!(k:A ring) s x.
        x IN unit_ideles_outside k s ==> ring_unit (adele_ring k) x`,
  SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* General: the s-part of a unit adele is a unit.                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_UNIT = prove
 (`!(k:A ring) (s:(A->bool)->bool) x.
        ring_unit (adele_ring k) x
        ==> ring_unit (adele_ring k) (idele_part_at k s x)`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring;
              RING_UNIT_PROD_RING] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `x1:(A->complex)->complex`;
    `x2:finite_adele`] THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    FINITE_SUBSET)) THEN
  ASM_SMT_TAC[RESTRICTION; RING_UNIT_1; SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* General: the s-part map is multiplicative.                                *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_MUL = prove
 (`!(k:A ring) (s:(A->bool)->bool) x y.
        idele_part_at k s (ring_mul (adele_ring k) x y) =
        ring_mul (adele_ring k) (idele_part_at k s x) (idele_part_at k s y)`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring; PROD_RING;
              FINITE_ADELE_RING] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* General: an adele whose finite components are 1 at every nonzero          *)
(* prime outside s is its own s-part.                                        *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_EQ_SELF = prove
 (`!(k:A ring) (s:(A->bool)->bool) t.
        t IN ring_carrier(adele_ring k) /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> SND t q =
                 ring_1(fraction_ring(adic_completion_ring
                   (ring_of_integers k) q)))
        ==> idele_part_at k s t = t`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring; PROD_RING;
              IN_CROSS; FINITE_ADELE_RING; cartesian_product; IN_ELIM_THM;
              EXTENSIONAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC
  THENL [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: a unit adele whose finite components are 1 at every nonzero      *)
(* prime outside s is a unit idele outside s.                                *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_TRIVIAL_OFF = prove
 (`!(k:A ring) (s:(A->bool)->bool) t.
        ring_unit (adele_ring k) t /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
             ~(q IN s)
             ==> SND t q =
                 ring_1(fraction_ring(adic_completion_ring
                   (ring_of_integers k) q)))
        ==> t IN unit_ideles_outside k s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `s:(A->bool)->bool`; `t1:(A->complex)->complex`;
    `t2:finite_adele`] THEN
  REWRITE_TAC[unit_ideles_outside; finite_unit_ideles_outside;
              IN_ELIM_THM; adele_ring; RING_UNIT_PROD_RING] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k:A ring))})` THEN
    ASM_SIMP_TAC[ring_of_integers; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring (ring_of_integers k))
     (t2:finite_adele) P =
    ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    DISCH_THEN(MP_TAC o C AP_THM `P:A->bool`) THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC(MESON[] `(a:adic_number) = b ==> a = c ==> b = c`) THEN
    MATCH_MP_TAC RING_MUL_LID THEN
    SUBGOAL_THEN
     `ring_inv (finite_adele_ring (ring_of_integers k))
        (t2:finite_adele) IN
      ring_carrier (finite_adele_ring (ring_of_integers k))`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_IMAGE; RING_1; RING_HOMOMORPHISM_1;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE]);;

(* ------------------------------------------------------------------------- *)
(* General: 1 lies in every group of higher units at P.                      *)
(* ------------------------------------------------------------------------- *)

let RING_1_IN_HIGHER_UNITS_AT = prove
 (`!(r:A ring) (P:A->bool) (n:num).
        ring_1(fraction_ring(adic_completion_ring r P)) IN
        higher_units_at r P n`,
  ASM_SMT_TAC[HIGHER_UNITS_AT_SUBGROUP; subgroup_of; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* General: a box of ideles with level 0 at every nonzero prime outside      *)
(* s lies in the unit ideles outside s.                                      *)
(* ------------------------------------------------------------------------- *)

let IDELE_BOX_SUBSET_UNIT_IDELES_OUTSIDE = prove
 (`!(k:A ring) (s:(A->bool)->bool) (w:((A->complex)->complex)->bool)
    (n:(A->bool)->num).
        number_field k /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s) ==> n P = 0)
        ==> {x | x IN group_carrier(unit_group(adele_ring k)) /\
                 FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P (n P)}
            SUBSET unit_ideles_outside k s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIT_GROUP; FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; UNIT_IDELES_OUTSIDE;
    ring_of_integers; SUBRING_GENERATED; HIGHER_UNITS_AT_FINITE_ADELE_VALUATION;
    DEDEKIND_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* General: 1 lies in every box of ideles whose infinite part contains 1.    *)
(* ------------------------------------------------------------------------- *)

let IDELE_BOX_RING_1 = prove
 (`!(k:A ring) (w:((A->complex)->complex)->bool) (n:(A->bool)->num).
        ring_1(infinite_adele_ring k) IN w
        ==> ring_1(adele_ring k) IN
            {x | x IN group_carrier(unit_group(adele_ring k)) /\
                 FST x IN w /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})
                     ==> SND x P IN
                         higher_units_at (ring_of_integers k) P (n P)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; RING_UNIT_1] THEN
  ASM_SIMP_TAC[adele_ring; PROD_RING; ring_of_integers; SUBRING_GENERATED;
    FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM; RING_1_IN_HIGHER_UNITS_AT]);;

(* ------------------------------------------------------------------------- *)
(* General: the unit ideles outside s form an open set of ideles.            *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_UNIT_IDELES_OUTSIDE = prove
 (`!(k:A ring) (s:(A->bool)->bool).
        number_field k
        ==> open_in (idele_topology k) (unit_ideles_outside k s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_TOPOLOGY_BOX_OPEN) THEN
  MP_TAC(ISPECL [`k:A ring`; `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_BOX_RING_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_BOX_SUBSET_UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; EMPTY_GSPEC; FINITE_EMPTY;
    TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM; RING_UNIT_1] THEN
  ASM_SMT_TAC[OPEN_IN_SUBGROUP_NEIGHBOURHOOD; TOPOLOGICAL_GROUP_IDELES;
    UNIT_IDELES_OUTSIDE_SUBGROUP; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* General: the unit ideles outside s are measurable for a Haar measure.     *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS = prove
 (`!(k:A ring) (s:(A->bool)->bool)
    (m:adele measure_space).
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> unit_ideles_outside k s IN measure_sets m`,
  ASM_SMT_TAC[haar_measure; radon_measure; OPEN_IMP_BOREL_IN;
    OPEN_IN_UNIT_IDELES_OUTSIDE]);;

the_interface := idelespart_saved_interface;;
