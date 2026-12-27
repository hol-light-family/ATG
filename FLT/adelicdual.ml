(* ========================================================================= *)
(* Additive characters of the finite adeles of a number field k and the      *)
(* codifferent.                                                              *)
(* ADELIC_CHARACTER_FINITE_PART_CODIFFERENT: for an adelic additive          *)
(* character psi of k (FLT/adelicfourier.ml) whose infinite part is          *)
(* x |-> e(trace over R of the mixed embedding of x), e(t) = cexp(2 pi i t), *)
(* and q in k, psi is trivial on q times the integral finite adeles iff q    *)
(* lies in the codifferent of k (the trace dual of its ring of integers).    *)
(* The proof is from lemmas that stand above the theorem; the comments of    *)
(* those that are copies of local lets of FLT/adelicpoisson.ml and           *)
(* FLT/adelicinversion.ml name the sources.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 16 theorems of this file are kept.   *)

needs "Multivariate/cauchy.ml";;
needs "ANT/complex_embeddings.ml";;
needs "FLT/adelicpoisson.ml";;

(* Copy of FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CODIFF of *)
(* FLT/adelicpoisson.ml. *)
let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_DUAL_CODIFF = prove
 (`!(k:A ring) psi r.
     number_field k /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     r IN ring_carrier k /\
     (!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
          ==> psi(ring_0(infinite_adele_ring k),ring_mul (finite_adele_ring
              (ring_of_integers (k:A ring))) (finite_adele_map
                  (ring_of_integers (k:A ring),k) (I:A->A) r) z) = Cx(&1))
     ==> r IN number_field_codifferent (subfield_generated k {},k) I`,
  MATCH_ACCEPT_TAC FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CODIFF);;

(* Copy of ADELE_CHARACTER_FINITE_PART of FLT/adelicpoisson.ml. *)
let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_DUAL_FINITE_PART = prove
 (`!(k:A ring) psi.
   number_field k /\
   (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
          ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
   psi(ring_0(adele_ring k)) = Cx(&1) /\
   continuous_map (adele_topology k,euclidean) psi
   ==> (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
              y IN ring_carrier (finite_adele_ring (ring_of_integers k))
              ==> psi(ring_0(infinite_adele_ring k),
                      ring_add (finite_adele_ring (ring_of_integers k)) x y) =
                  psi(ring_0(infinite_adele_ring k),x) *
                  psi(ring_0(infinite_adele_ring k),y)) /\
       psi(ring_0(infinite_adele_ring k),
           ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
       continuous_map (finite_adele_topology (ring_of_integers k),euclidean)
         (\a. psi(ring_0(infinite_adele_ring k),a))`,
MATCH_ACCEPT_TAC ADELE_CHARACTER_FINITE_PART);;

let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_FIN_CHAR_TRACE_INTEGER = prove
 (`!(k:A ring) psi x.
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     x IN ring_carrier k /\
     integer(sum (complex_embeddings k) (\g. Re(g x)))
     ==> psi(ring_0(infinite_adele_ring k),
             finite_adele_map (ring_of_integers k,k) I x) = Cx(&1)`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `infinite_adele_map k (x:A) IN ring_carrier(infinite_adele_ring k) /\
    finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x IN
    ring_carrier (finite_adele_ring (ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                    RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                    RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `psi(adele_map k (x:A)) = Cx(&1)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map k (x:A) =
    ring_add (adele_ring k)
     (infinite_adele_map k x,ring_0 (finite_adele_ring (ring_of_integers k)))
     (ring_0(infinite_adele_ring k),
      finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[adele_map; adele_ring; PROD_RING; RING_ADD_RZERO;
                 RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `psi(infinite_adele_map k (x:A),
        ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CEXP_EQ_1; complex_mul; RE; IM; RE_CX; IM_CX; RE_II;
                 IM_II] THEN
    SUBGOAL_THEN
     `sum (complex_embeddings k) (\g. Re(infinite_adele_map k (x:A) g)) =
      sum (complex_embeddings k) (\g. Re(g x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION];
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; COMPLEX_MUL_LID]]);;

let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_CODIFF_TRACE_INTEGER = prove
 (`!(k:A ring) r b.
     number_field k /\
     r IN number_field_codifferent (subfield_generated k {},k) I /\
     b IN ring_carrier(ring_of_integers k)
     ==> integer(sum (complex_embeddings k) (\g. Re(g (ring_mul k r b))))`,
  REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ ring_char k = 0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. algebra_trace (subfield_generated (k:A ring) {},k) (I:A->A)
          (ring_mul k r b) = ring_of_int k n`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_PRIME_SUBFIELD THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`]
      COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_monomorphism] THEN
  ASM_SMT_TAC[NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS; RING_MUL;
    RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; RE_VSUM;
    FINITE_COMPLEX_EMBEDDINGS; RE_CX; INTEGER_REAL_OF_INT]);;

let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_CODIFF_CHAR_TRIVIAL = prove
 (`!(k:A ring) psi r z.
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     r IN number_field_codifferent (subfield_generated k {},k) I /\
     z IN integral_finite_adeles (ring_of_integers k)
     ==> psi(ring_0(infinite_adele_ring k),
             ring_mul (finite_adele_ring (ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I r) z) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(r:A) IN number_field_codifferent
                   (subfield_generated k {},k) I` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `topological_ring (finite_adele_ring (ring_of_integers (k:A ring)))
                     (finite_adele_topology (ring_of_integers k))`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(CONJUNCT1(REWRITE_RULE[topological_ring] th)))
  THENL [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL
    ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_DUAL_FINITE_PART) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[adelic_additive_character]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `integral_finite_adeles (ring_of_integers (k:A ring)) SUBSET
     {x | x IN topspace (finite_adele_topology (ring_of_integers k)) /\
          psi(ring_0(infinite_adele_ring k),
              ring_mul (finite_adele_ring (ring_of_integers k))
                (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x)
          IN {Cx(&1)}}`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_SING]] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    INTEGRAL_FINITE_ADELES_CLOSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM; IN_ELIM_THM;
                IN_SING] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET;
      ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_FIN_CHAR_TRACE_INTEGER;
      RING_MUL;
      ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_CODIFF_TRACE_INTEGER];
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclidean:complex topology` THEN
    REWRITE_TAC[GSYM CLOSED_IN; CLOSED_SING] THEN
    SUBGOAL_THEN
     `(\x. (psi(ring_0(infinite_adele_ring k),
               ring_mul (finite_adele_ring (ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x)
              :complex)) =
      (\a. psi(ring_0(infinite_adele_ring (k:A ring)),a)) o
      (\x. ring_mul (finite_adele_ring (ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The finite part of a global character and the codifferent.                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT =
  prove
   (`!(k:A ring) psi q.
          number_field k /\ adelic_additive_character k psi /\
          (!x. x IN ring_carrier(infinite_adele_ring k)
               ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                   cexp(Cx(&2 * pi) * ii *
                        Cx(algebra_trace(real_ring,mixed_space_ring k)
                            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                                 RESTRICTION (complex_infinite_places k)
                                             (\v. Cx a))
                            (mixed_space_map k x)))) /\
          q IN ring_carrier k
          ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                    ==> psi(ring_0(infinite_adele_ring k),
                            ring_mul (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I q) z) =
                        Cx(&1)) <=>
               q IN number_field_codifferent (subfield_generated k {},k)
                                             I)`,
    ASM_SMT_TAC[RE_VSUM; FINITE_COMPLEX_EMBEDDINGS; RE_CX;
      MIXED_SPACE_MAP_ALGEBRA_TRACE;
      ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_DUAL_CODIFF;
      adelic_additive_character;
      ADELIC_CHARACTER_FINITE_PART_CODIFFERENT_AP_CODIFF_CHAR_TRIVIAL]);;
