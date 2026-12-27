(* ========================================================================= *)
(* The integral closure B of a complete discrete valuation ring O in a       *)
(* finite separable extension L of its fraction field: traces of integral    *)
(* elements lie in O, B is a finite free O-module, and B is local and        *)
(* Dedekind, hence a complete DVR.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

needs "Algebra/pidmodules.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/completion.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Traces (step 1). Over an integrally closed r with fraction field k, the   *)
(* trace of an element integral over r lies in r (ALGEBRA_TRACE_INTEGRAL).   *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_TRACE_INTEGRAL = prove
 (`!r (l:B ring) h n g x.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> algebra_trace (fraction_ring r,l) h x IN
            IMAGE (ring_fractionate r {a | ring_regular r a})
                  (ring_carrier r)`,
  ASM_SMT_TAC[INTEGRALLY_CLOSED_ALGEBRA_TRACE_NORM; FIELD_OF_FRACTIONS_FRACTION_RING;
    integrally_closed; FREE_BASIS_IMP_FINITE_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* Integral bases (step 2; Atiyah-Macdonald 5.17). If x is algebraic over    *)
(* the fraction field K of r, then d x is integral over r for some regular d *)
(* in r (FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE, integral.ml), so scaling a    *)
(* K-basis                                                                   *)
(* of L gives a K-basis u of L inside the integral closure B of r. If r is   *)
(* integrally closed and n = [L:K] is nonzero in K, the discriminant of u is *)
(* the image of a nonzero element d of r (ALGEBRA_TRACE_INTEGRAL and         *)
(* BASIS_DISCRIMINANT_NONZERO), and BASIS_DISCRIMINANT_TIMES_COORD gives d B *)
(* SUBSET r u_1 + ... + r u_n.                                               *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_FRACTION_RING_INTEGRAL = prove
 (`!r (l:B ring) h n g.
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g
        ==> ?u. free_basis (fraction_ring r,l) h n u /\
                !i. i < n
                    ==> integral_element (r,l)
                          (h o ring_fractionate r {a:A | ring_regular r a})
                          (u i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `finite_extension (fraction_ring r,l) (h:(A#A->bool)->B)`
  MP_TAC THENL [ASM_MESON_TAC[FREE_BASIS_IMP_FINITE_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  REWRITE_TAC[algebraic_extension] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?d. ring_regular r d /\
                integral_element (r,l)
                  ((h:(A#A->bool)->B) o
                   ring_fractionate r {a:A | ring_regular r a})
                  (ring_mul l (h(ring_fractionate r {a | ring_regular r a} d))
                              ((g:num->B) i))`
  MP_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE; FIELD_OF_FRACTIONS_FRACTION_RING;
      FRACTION_FIELD];
    DISCH_THEN(X_CHOOSE_TAC `d:num->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `\i. ring_mul l ((h:(A#A->bool)->B)
          (ring_fractionate r {a:A | ring_regular r a} ((d:num->A) i)))
          ((g:num->B) i)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FREE_BASIS_SCALE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:num->A) i IN ring_carrier r /\ ~(d i = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR; FRACTION_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0] THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_FRACTIONATE) THEN
  ASM_SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?u d. free_basis (fraction_ring r,l) h n u /\
                  (!i. i < n
                       ==> integral_element (r,l)
                            (h o ring_fractionate r {a:A | ring_regular r a})
                            (u i)) /\
                  ring_regular r d /\
                  !x. integral_element (r,l)
                        (h o ring_fractionate r {a | ring_regular r a}) x
                      ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                              ring_mul l
                               (h(ring_fractionate r {a | ring_regular r a}
                                    d)) x =
                              ring_sum l {i | i < n}
                               (\i. ring_mul l
                                     (h(ring_fractionate r
                                         {a | ring_regular r a} (c i)))
                                     (u i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FREE_BASIS_FRACTION_RING_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:num->B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(fraction_ring r)
        ==> (h:(A#A->bool)->B) y IN ring_carrier l`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `R = IMAGE (ring_fractionate r {a:A | ring_regular r a})
              (ring_carrier r)` THEN
  SUBGOAL_THEN `(R:(A#A->bool)->bool) subring_of fraction_ring r`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. integral_element (r,l)
          ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
          y
        ==> !j. j < n:num
                ==> algebra_trace (fraction_ring r,l) h
                      (ring_mul l (u j) y) IN R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_TRACE_INTEGRAL; INTEGRAL_ELEMENT_MUL; RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_discriminant (fraction_ring r,l) (h:(A#A->bool)->B) n u IN R`
  MP_TAC THENL
   [ASM_SMT_TAC[basis_discriminant; RING_DET_SUBRING];
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `e:A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR; RING_FRACTIONATE_EQ_0;
      BASIS_DISCRIMINANT_NONZERO];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`;
                 `R:(A#A->bool)->bool`; `x:B`]
    BASIS_DISCRIMINANT_TIMES_COORD) THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "R" THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `c:num->A` THEN
  CONJ_TAC THENL [USE_THEN "c" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < n
         ==> basis_coordinates (fraction_ring r,l) (h:(A#A->bool)->B) n u x i
             IN ring_carrier(fraction_ring r)) /\
    x = ring_sum l {i | i < n}
          (\i. ring_mul l
                (h(basis_coordinates (fraction_ring r,l) h n u x i)) (u i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Integral bases, continued (step 2). The integral closure B lies in the    *)
(* r-span of the K-basis u / d (INTEGRAL_CLOSURE_SUBSET_RING_SPAN), so over  *)
(* a Noetherian r it is a finitely generated r-module                        *)
(* (NOETHERIAN_RING_SPAN_SUBMODULE). Over a PID it is torsion-free, hence    *)
(* free with a finite basis (PID_TORSION_FREE_FREE). An enumeration of a     *)
(* finite module basis is an indexed free basis (FREE_BASIS_FROM_MODULE_BASIS;    *)
(* GROUP_SUM_RING_ADDITIVE_GROUP of modules.ml relates the two kinds of      *)
(* sum), and an r-basis of B is a K-basis of L by clearing denominators, so  *)
(* it has n = [L:K] elements (INTEGRAL_CLOSURE_FREE_BASIS).                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_SUBSET_RING_SPAN = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?v. free_basis (fraction_ring r,l) h n v /\
                {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x} SUBSET
                ring_span (r,l)
                  (h o ring_fractionate r {a | ring_regular r a})
                  (IMAGE v {i | i < n})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num->B`; `e:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier r /\ ~(e = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_fractionate r {a:A | ring_regular r a} e =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e) IN
    ring_carrier(fraction_ring r) /\
    ~(ring_inv (fraction_ring r) (fmap e) = ring_0(fraction_ring r)) /\
    ring_mul l ((h:(A#A->bool)->B) (ring_inv (fraction_ring r) (fmap e)))
               (h(fmap e)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; FIELD_INV_EQ_0; RING_HOMOMORPHISM_MUL; FIELD_MUL_LINV;
     RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e)` THEN
  EXISTS_TAC `\i. ring_mul l ((h:(A#A->bool)->B) q) ((u:num->B) i)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FREE_BASIS_SCALE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x = ring_mul l ((h:(A#A->bool)->B) q) (ring_mul l (h(fmap(e:A))) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID; INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  USE_THEN "c" (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC o
    C MP (ASSUME `integral_element (r,l)
                   ((h:(A#A->bool)->B) o (fmap:A->A#A->bool)) x`) o
    SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ((h:(A#A->bool)->B) q)
      (ring_mul l (h(fmap((c:num->A) i))) ((u:num->B) i)) =
    ring_mul l (((h:(A#A->bool)->B) o fmap) (c i))
      ((\i. ring_mul l (h q) (u i)) i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SPAN_MUL; o_THM; RING_SPAN_INC; RING_MUL; IN_IMAGE]);;

let INTEGRAL_CLOSURE_FRACTION_RING_BASICS = prove
 (`!r (l:B ring) h.
        field_extension(fraction_ring r,l) h
        ==> ring_monomorphism(r,l)
              (h o ring_fractionate r {a:A | ring_regular r a}) /\
            ring_homomorphism(r,l)
              (h o ring_fractionate r {a | ring_regular r a}) /\
            {x | integral_element (r,l)
                  (h o ring_fractionate r {a | ring_regular r a}) x}
            subring_of l /\
            (!a. a IN ring_carrier r
                 ==> (h o ring_fractionate r {a | ring_regular r a}) a IN
                     {x | integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           x}) /\
            ring_homomorphism
             (r,subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a | ring_regular r a}) x})
             (h o ring_fractionate r {a | ring_regular r a})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_COMPOSE; FIELD_EXTENSION_IMP_MONOMORPHISM;
      RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE; FORALL_IN_IMAGE];
    ASM_SMT_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; FORALL_IN_IMAGE;
      CARRIER_SUBRING_GENERATED_SUBRING]]);;

let INTEGRAL_CLOSURE_FINITELY_GENERATED = prove
 (`!r (l:B ring) h n g.
        noetherian_ring r /\ integrally_closed r /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> finitely_generated_module r
             (algebra_module
               (r,subring_generated l
                   ({x | integral_element (r,l)
                     (h o ring_fractionate r {a:A | ring_regular r a}) x}))
               (h o ring_fractionate r {a | ring_regular r a}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_SUBSET_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FRACTION_RING_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated l ic)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_SUBRING_RING_SPAN;
    MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING (ASSUME `(ic:B->bool) subring_of l`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`;
                 `IMAGE (v:num->B) {i | i < n}`; `ic:B->bool`]
    NOETHERIAN_RING_SPAN_SUBMODULE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IN_SUBRING_0; IN_SUBRING_ADD;
               IN_SUBRING_MUL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
    MATCH_MP_TAC MONO_EXISTS THEN
    ASM_MESON_TAC[SUBSET_TRANS; SUBRING_OF_IMP_SUBSET]]);;

let INTEGRAL_CLOSURE_MODULE_BASIS = prove
 (`!r (l:B ring) h n g.
        PID r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?b. FINITE b /\
                module_basis r
                 (algebra_module
                   (r,subring_generated l
                       ({x | integral_element (r,l)
                         (h o ring_fractionate r {a:A | ring_regular r a}) x}))
                   (h o ring_fractionate r {a | ring_regular r a})) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRALLY_CLOSED] THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FRACTION_RING_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  STRIP_TAC THEN
  REWRITE_TAC[algebra_module; GSYM finite_free_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC PID_TORSION_FREE_FREE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_ALGEBRA_MODULE; algebra_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` (fun th ->
    REWRITE_TAC[MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN th; RING_ADDITIVE_GROUP])
  THENL [ASM_SMT_TAC[field_extension; FRACTION_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED; EXTENSION;
    IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (f:A->B) a IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
      RING_MONOMORPHISM_EQ_0; field_extension];
    ASM_SMT_TAC[IN_SUBRING_0; field_extension; FRACTION_FIELD; RING_1; RING_MUL_RZERO;
      RING_HOMOMORPHISM_1; integral_domain]]);;

let INTEGRAL_CLOSURE_FREE_BASIS = prove
 (`!r (l:B ring) h n g.
        PID r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?w. free_basis
                 (r,subring_generated l
                      ({x | integral_element (r,l)
                        (h o ring_fractionate r {a:A | ring_regular r a}) x}))
                 (h o ring_fractionate r {a | ring_regular r a}) n w /\
                free_basis (fraction_ring r,l) h n w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FRACTION_RING_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC
   `ic = {x | integral_element (r,l)
          ((h:(A#A->bool)->B) o (fmap:A->A#A->bool)) x}` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                 `(h:(A#A->bool)->B) o (fmap:A->A#A->bool)`; `b:B->bool`]
    FREE_BASIS_FROM_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:num->B`) THEN
  ABBREV_TAC `m = CARD(b:B->bool)` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (fun ind ->
  SUBGOAL_THEN `!i. i < m ==> (w:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < m ==> (c:num->A) i IN ring_carrier r)
        ==> ring_sum (subring_generated l ic) {i | i < m}
              (\i. ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool)(c i)))
                              ((w:num->B) i)) =
            ring_sum l {i | i < m} (\i. ring_mul l (h(fmap(c i))) (w i))`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (fraction_ring r,l) (h:(A#A->bool)->B) m (w:num->B)`
  ASSUME_TAC
  THENL
   [ALL_TAC;
    ASM_SMT_TAC[FREE_BASIS_EXTENSION_DEGREE]] THEN
  ASM_REWRITE_TAC[free_basis] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `fmap:A->A#A->bool`; `h:(A#A->bool)->B`; `y:B`]
      FIELD_OF_FRACTIONS_INTEGRAL_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; FREE_BASIS_IMP_ALGEBRAIC];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `~((fmap:A->A#A->bool) d = ring_0(fraction_ring r)) /\
      (fmap:A->A#A->bool) d IN ring_carrier(fraction_ring r)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_FRACTIONATE_EQ_0; INTEGRAL_DOMAIN_REGULAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:(A#A->bool)->B)
                   (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d)))
                 (h(fmap d)) = ring_1 l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_INV; FIELD_MUL_LINV; RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_mul l ((h:(A#A->bool)->B)
                   (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d)))
                 (ring_mul l (h(fmap d)) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d)) y IN ic`
    MP_TAC THENL
     [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "span" (MP_TAC o C MP th o SPEC
      `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d)) y`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC
     `\i. ring_mul (fraction_ring r)
            (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d))
            (fmap((c:num->A) i))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `!i. i < m ==> (c:num->A) i IN ring_carrier r`)]) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_INV; RING_MUL_ASSOC];
    ALL_TAC] THEN
  X_GEN_TAC `k:num->A#A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{a:A | ring_regular r a}`;
                 `IMAGE (k:num->A#A->bool) {i | i < m}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_MULTSYS_REGULAR; FINITE_IMAGE; FINITE_NUMSEG_LT;
               GSYM fraction_ring; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "a") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `~((fmap:A->A#A->bool) d = ring_0(fraction_ring r)) /\
    (fmap:A->A#A->bool) d IN ring_carrier(fraction_ring r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_FRACTIONATE_EQ_0; INTEGRAL_DOMAIN_REGULAR];
    ALL_TAC] THEN
  MP_TAC(SPEC `a:num->A` ind) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d))
        (ring_sum l {i | i < m}
          (\i. ring_mul l (h((k:num->A#A->bool) i)) ((w:num->B) i)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RING_MUL_RZERO]] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC];
    DISCH_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `(fmap:A->A#A->bool) d`;
                 `(k:num->A#A->bool) i`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
   `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`)]))));;

(* ------------------------------------------------------------------------- *)
(* Adic completeness. An extension s of r with a finite free basis is        *)
(* h(a)-adically complete when r is a-adically complete, coordinate by       *)
(* coordinate (ADICALLY_COMPLETE_FREE_BASIS). Lifting idempotents and        *)
(* completeness from a power of the ideal are in ring_completion.ml          *)
(* (ADICALLY_COMPLETE_IDEMPOTENT_LIFT, ADICALLY_COMPLETE_IDEAL_POW).         *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_FREE_BASIS = prove
 (`!r (s:B ring) (h:A->B) n w a.
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
        a IN ring_carrier r /\ adically_complete r (ideal_generated r {a})
        ==> adically_complete s (ideal_generated s {h a})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONV_TAC(BINOP_CONV(SIMP_CONV
   [ADICALLY_COMPLETE; RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL;
    IN_IDEAL_GENERATED_SING_EQ; RING_POW;
    ASSUME `a IN ring_carrier(r:A ring)`;
    ASSUME `(h:A->B) a IN ring_carrier s`])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "limr")) THEN
  SUBGOAL_THEN
   `!k c. (!i. i < n ==> c i IN ring_carrier r)
          ==> (ring_divides s (ring_pow s ((h:A->B) a) k)
                (ring_sum s {i | i < n}
                   (\i. ring_mul s (h(c i)) ((w:num->B) i))) <=>
               !i. i < n ==> ring_divides r (ring_pow r a k) (c i))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
                   `ring_pow r (a:A) k`; `c:num->A`]
      FREE_BASIS_RING_DIVIDES) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_POW; MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  DISCH_THEN(fun sepr -> CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `!i. i < n ==> (c:num->A) i = ring_0 r` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC sepr THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ_0; RING_HOMOMORPHISM_0; RING_MUL_LZERO];
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `!k y. y IN ring_carrier s
          ==> (ring_divides s (ring_pow s ((h:A->B) a) k) y <=>
               !i. i < n
                   ==> ring_divides r (ring_pow r a k)
                         (basis_coordinates (r,s) h n w y i))`
  (LABEL_TAC "kc") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "key" (MP_TAC o SPECL
     [`k:num`; `basis_coordinates (r,s) (h:A->B) n w y`]) THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND];
    REMOVE_THEN "key" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!x y i. x IN ring_carrier s /\ y IN ring_carrier s
            ==> basis_coordinates (r,s) (h:A->B) n w (ring_sub s x y) i =
                ring_sub r (basis_coordinates (r,s) h n w x i)
                           (basis_coordinates (r,s) h n w y i)`
  (LABEL_TAC "cs") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `n:num`; `w:num->B`;
                   `ring_sub s (x:B) y`; `y:B`; `i:num`]
      BASIS_COORDINATES_ADD) THEN
    ASM_SIMP_TAC[RING_SUB;
      RING_RULE `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                           ==> ring_add r (ring_sub r x y) y = x`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; RING_SUB;
      RING_RULE `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                           ==> ring_sub r (ring_add r a b) b = a`];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cau")) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?l. l IN ring_carrier r /\
                !k. ring_divides r (ring_pow r a k)
                      (ring_sub r l
                        (basis_coordinates (r,s) (h:A->B) n w ((u:num->B) k) i))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "limr" (MP_TAC o SPEC
      `\k. basis_coordinates (r,s) (h:A->B) n w ((u:num->B) k) i`) THEN
    ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER; RING_SUB]
;
    DISCH_THEN(X_CHOOSE_TAC `L:num->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `ring_sum s {i | i < n} (\i. ring_mul s ((h:A->B)((L:num->A) i))
                                          ((w:num->B) i))` THEN
  ASM_SIMP_TAC[RING_SUM; RING_SUB; BASIS_COORDINATES_LINCOMB]);;

(* ------------------------------------------------------------------------- *)
(* Steps 3 and 4. A Dedekind domain that is complete for a nonzero ideal j   *)
(* is local: two maximal ideals p and q would give, from the factorization   *)
(* of j and a comaximal splitting, an element e with e^2 - e in j, e in p    *)
(* and 1 - e in q, whose idempotent lift (ADICALLY_COMPLETE_IDEMPOTENT_LIFT, *)
(* completion.ml) is neither 0 nor 1.                                        *)
(* The integral closure B of a Dedekind domain in a finite extension L of    *)
(* its fraction field K, with [L:K] nonzero in K, is Dedekind                *)
(* (INTEGRAL_CLOSURE_DEDEKIND). Over a complete DVR, B is complete for the   *)
(* extended maximal ideal, hence local, hence a DVR, complete for its        *)
(* maximal ideal and free of rank [L:K] (COMPLETE_DVR_INTEGRAL_CLOSURE).     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADICALLY_COMPLETE_LOCAL = prove
 (`!r (j:A->bool).
        dedekind_domain r /\ ring_ideal r j /\ ~(j = {ring_0 r}) /\
        adically_complete r j
        ==> local_ring r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MP_TAC(SPEC_ALL ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[SUBSET; jacobson_radical; IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_EXISTS; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `q:A->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:A->bool = q` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `prime_ideal r (p:A->bool) /\ prime_ideal r q /\
    ring_ideal r p /\ ring_ideal r q /\
    p SUBSET ring_carrier r /\ q SUBSET ring_carrier r /\
    ~(ring_1 r IN p) /\ ~(ring_1 r IN q) /\
    j SUBSET p /\ j SUBSET q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IMP_PROPER_IDEAL;
     PROPER_IDEAL; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = {ring_0 r:A})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  ABBREV_TAC `a = ideal_valuation r p (j:A->bool)` THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `j:A->bool`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `a:num` th) THEN MP_TAC(SPEC `SUC a` th)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC a <= a)`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(a:num = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ideal_pow r p a:A->bool`]
    DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `~((i:A->bool) SUBSET p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_SUC; IDEAL_PROD_COMM; IDEAL_PROD_MONO; RING_IDEAL_IMP_SUBSET;
      RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:A->bool) SUBSET q` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_SUBSET_PRIME_IDEAL; IDEAL_POW_SUBSET_PRIME_IDEAL;
     maximal_ideal; PSUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `i:A->bool`; `a:num`; `1:num`]
    COMAXIMAL_IDEAL_POW) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IDEAL_COMAXIMAL] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o MATCH_MP (SET_RULE
    `s = t ==> !x:A. x IN t ==> x IN s`)) THEN
  REWRITE_TAC[RING_1; ring_setadd; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r /\ x IN p /\ y IN q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_SUBSET_PRIME_IDEAL; SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`]
    ADICALLY_COMPLETE_IDEMPOTENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r x x) x = ring_neg r (ring_mul r x (y:A))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub r (ring_mul r x x) (ring_mul r x (ring_add r x (y:A)))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_MUL_RID];
        RING_TAC];
      ASM_SMT_TAC[IN_RING_IDEAL_NEG; RING_MUL_IN_IDEAL_PROD]];
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `e = ring_0 r \/ e = ring_1 (r:A ring)` MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `e:A`; `ring_sub r e (ring_1 r):A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0; RING_SUB_LDISTRIB;
                 RING_MUL_RID];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_ADD; RING_SUB_LZERO; IN_RING_IDEAL_NEG;
     RING_NEG_NEG];
    UNDISCH_TAC `~(ring_1 r IN (p:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 r = ring_add r (ring_sub r (ring_1 r) x) (x:A)` SUBST1_TAC THENL
     [RING_TAC;
      ASM_SMT_TAC[IN_RING_IDEAL_ADD]]]);;

let INTEGRAL_CLOSURE_DEDEKIND = prove
 (`!r (l:B ring) h n g.
        dedekind_domain r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> dedekind_domain
             (subring_generated l
               ({x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DEDEKIND_IMP_INTEGRALLY_CLOSED] THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FRACTION_RING_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  STRIP_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(subring_generated l (ic:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[dedekind_domain] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[NOETHERIAN_FINITE_TYPE_ALGEBRA; DEDEKIND_IMP_NOETHERIAN;
      FINITE_IMP_FINITE_TYPE_ALGEBRA; finite_algebra];
    ASM_SMT_TAC[INTEGRALLY_CLOSED_INTEGRAL_CLOSURE];
    ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(subring_generated l ic)
        ==> integral_element (r,subring_generated l ic) (f:A->B) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                 `p:B->bool`] INTEGRAL_EXTENSION_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[integral_extension] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE];
    DISCH_TAC] THEN
  UNDISCH_TAC `~(p = {ring_0(subring_generated l (ic:B->bool))})` THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INTEGRAL_EXTENSION_INCOMPARABLE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`] THEN
  ASM_SIMP_TAC[integral_extension; PRIME_IDEAL_0; PRIME_IMP_RING_IDEAL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL];
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; IN_SING; EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_0]]);;

let COMPLETE_DVR_INTEGRAL_CLOSURE = prove
 (`!r (l:B ring) h n g m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> DVR(subring_generated l
                 ({x | integral_element (r,l)
                   (h o ring_fractionate r {a:A | ring_regular r a}) x})) /\
            (?w. free_basis
                  (r,subring_generated l
                       ({x | integral_element (r,l)
                         (h o ring_fractionate r {a | ring_regular r a}) x}))
                  (h o ring_fractionate r {a | ring_regular r a}) n w) /\
            ?M. maximal_ideal
                  (subring_generated l
                    ({x | integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) x})) M /\
                adically_complete
                  (subring_generated l
                    ({x | integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) x})) M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_DEDEKIND) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FRACTION_RING_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) t IN ring_carrier(subring_generated l ic) /\
    ~(f t = ring_0(subring_generated l ic))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
                 RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `S = subring_generated l (ic:B->bool)` THEN
  MP_TAC(ISPECL [`r:A ring`; `S:B ring`; `f:A->B`; `n:num`; `w:num->B`;
                 `t:A`] ADICALLY_COMPLETE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `J = ideal_generated S {(f:A->B) t}` THEN
  SUBGOAL_THEN `ring_ideal S (J:B->bool) /\ ~(J = {ring_0 S})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `J:B->bool`] DEDEKIND_ADICALLY_COMPLETE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:B->bool` o CONJUNCT1 o
    REWRITE_RULE[local_ring; EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN `(J:B->bool) SUBSET M` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:B ring`; `J:B->bool`]
      ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
    ASM_SIMP_TAC[SUBSET; jacobson_radical; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[FIELD_EQ_NO_PROPER_IDEALS; MAXIMAL_IMP_PROPER_IDEAL; DVR_IFF_LOCAL_DEDEKIND;
    DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW; ADICALLY_COMPLETE_IDEAL_POW;
    IDEAL_POW_0; PROPER_IDEAL; RING_1]);;
