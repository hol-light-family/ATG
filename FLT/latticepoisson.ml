(* ========================================================================= *)
(* Poisson summation for the lattice of a fractional ideal of a number field *)
(* k in the mixed space mixed_space_ring k of FLT/infinite_adele_mixed.ml.   *)
(* MIXED_SPACE_LATTICE_POISSON: for a Haar measure mu on the mixed space, a  *)
(* mixed Schwartz function g, a fractional ideal J of k, its trace dual Jd   *)
(* and a measurable fundamental domain D of the image L of J, mu D > 0, the  *)
(* translates g(t + a) (a IN J) and the twisted Fourier transform values     *)
(* FT g(b) * e(<t,b>) (b IN Jd) are summable, and                            *)
(*   sum_{a IN J} g(t + a) = (1 / mu D) * sum_{b IN Jd} FT g(b) * e(<t,b>).  *)
(* Proof: a Z-basis of J gives a group isomorphism and homeomorphism of the  *)
(* mixed space onto a shape ring carrying L onto the integer points          *)
(* (LATTICE_POISSON_MIXED_BASIS_GROUP_ISO, LATTICE_POISSON_MIXED_BASIS_MAPS, *)
(* LATTICE_POISSON_MIXED_BASIS_LATTICE), SHAPE_POISSON_SUMMATION of          *)
(* FLT/shapepoisson.ml gives the identity with some constant                 *)
(* (LATTICE_POISSON_MIXED_CONSTANT), and the constant is 1 / mu D by the     *)
(* covolume computation with the tent function                               *)
(* (LATTICE_POISSON_MIXED_COVOLUME).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 78 of the 116 theorems of this file are kept. *)

needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adelicinversion.ml";;
needs "FLT/shapepoisson.ml";;

(* ------------------------------------------------------------------------- *)
(* A Z-basis of a fractional ideal and its trace-dual basis: coordinates in  *)
(* the mixed space, the isomorphism and homeomorphism with a shape ring, the *)
(* image of the lattice.                                                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_MIXED_TRACE_INT = prove
 (`!(k:A ring) (x:A) (m:int).
     number_field k /\ x IN ring_carrier k /\
     algebra_trace (subfield_generated k {},k) I x = ring_of_int k m
     ==> algebra_trace(real_ring,mixed_space_ring k)
           (\a. RESTRICTION (real_infinite_places k) (\v. a),
                RESTRICTION (complex_infinite_places k) (\v. Cx a))
           (mixed_space_map k (infinite_adele_map k x)) =
         real_of_int m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
  MP_TAC(SPEC_ALL MIXED_EMBEDDING_ALGEBRA_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; CX_INJ]);;

let LATTICE_POISSON_EMB_HOM = prove
 (`!k:A ring.
     ring_homomorphism(real_ring,mixed_space_ring k)
       (\a. RESTRICTION (real_infinite_places k) (\v. a),
            RESTRICTION (complex_infinite_places k) (\v. Cx a))`,
  MATCH_ACCEPT_TAC RING_HOMOMORPHISM_MIXED_SPACE_DIAGONAL);;

let LATTICE_POISSON_MAP_HOM = prove
 (`!k:A ring.
     ring_homomorphism(k,mixed_space_ring k)
       (mixed_space_map k o infinite_adele_map k)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
    RING_HOMOMORPHISM_MIXED_SPACE_MAP]);;

let LATTICE_POISSON_MAP_IN_CARRIER = prove
 (`!(k:A ring) a.
     a IN ring_carrier k
     ==> mixed_space_map k (infinite_adele_map k a) IN
         ring_carrier(mixed_space_ring k)`,
  GEN_TAC THEN
  MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism]
    (SPEC_ALL LATTICE_POISSON_MAP_HOM))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM]);;

let LATTICE_POISSON_RING_MUL_COMPONENTS = prove
 (`!(k:A ring) p q.
     FST(ring_mul (mixed_space_ring k) p q) =
     RESTRICTION (real_infinite_places k) (\v. FST p v * FST q v) /\
     SND(ring_mul (mixed_space_ring k) p q) =
     RESTRICTION (complex_infinite_places k) (\v. SND p v * SND q v)`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]);;

let LATTICE_POISSON_MIXED_Y_PHI = prove
 (`!(k:A ring) (n:num) (w:num->A) (c:num->int).
     number_field k /\ (!i. i < n ==> w i IN ring_carrier k)
     ==> mixed_space_map (k:A ring) (infinite_adele_map k (ring_sum k {i | i <
         n} (\i. ring_mul k (ring_of_int k (c i)) (w i)))) =
         ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
           (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
               (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `(mixed_space_ring (k:A ring))`;
                 `mixed_space_map k o infinite_adele_map (k:A ring)`;
                 `{i:num | i < n}`; `\i:num. ring_of_int (k:A ring) (c i)`;
                 `w:num->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT] THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (ASSUME `ring_homomorphism(k,(mixed_space_ring (k:A ring)))
              (mixed_space_map k o infinite_adele_map (k:A ring))`)) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (SPEC_ALL LATTICE_POISSON_EMB_HOM)) THEN
  ASM_SIMP_TAC[REAL_RING_OF_INT; o_THM]);;

let LATTICE_POISSON_MIXED_COORD = prove
 (`!(k:A ring) n (w:num->A) (w':num->A) (x:num->real) (j:num).
     number_field k /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k)
                  (\a. RESTRICTION (real_infinite_places k) (\v. a),
                       RESTRICTION (complex_infinite_places k) (\v. Cx a))
                  (ring_mul (mixed_space_ring k)
                    (mixed_space_map k (infinite_adele_map k (w i)))
                    (mixed_space_map k (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0) /\
     j < n
     ==> algebra_trace(real_ring,mixed_space_ring k)
           (\a. RESTRICTION (real_infinite_places k) (\v. a),
                RESTRICTION (complex_infinite_places k) (\v. Cx a))
           (ring_mul (mixed_space_ring k)
             (ring_sum (mixed_space_ring k) {i | i < n}
               (\i. ring_mul (mixed_space_ring k)
                      (RESTRICTION (real_infinite_places k) (\v. x i),
                       RESTRICTION (complex_infinite_places k) (\v. Cx(x i)))
                      (mixed_space_map k (infinite_adele_map k (w i)))))
             (mixed_space_map k (infinite_adele_map k (w' j)))) =
         x j`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  W(fun (_,w) ->
    let t = rand(lhand w) in
    SUBGOAL_THEN (mk_eq(t,mk_comb(mk_comb(rator(rator t),rand t),
                                  rand(rator t))))
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
         RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
    `real_ring`; `mixed_space_ring(k:A ring)`; `{i:num | i < n}`;
    `x:num->real`;
    `\i:num. mixed_space_map k (infinite_adele_map k ((w:num->A) i))`;
    `mixed_space_map k (infinite_adele_map k ((w':num->A) j))`]
   ALGEBRA_TRACE_MUL_LINCOMB) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
      REAL_RING_CLAUSES; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum {i:num | i < n} (\i. if i = j then (x:num->real) j else &0)`
  THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; RING_MUL_SYM];
    ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]]);;

let LATTICE_POISSON_MIXED_ORTH_SPAN = prove
 (`!(k:A ring) n (w:num->A) u (c:num->int).
     number_field k /\ (!i. i < n ==> w i IN ring_carrier k) /\
     u IN ring_carrier(mixed_space_ring k) /\
     (!i. i < n
          ==> algebra_trace(real_ring,mixed_space_ring k)
                (\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (ring_mul (mixed_space_ring k) u
                  (mixed_space_map k (infinite_adele_map k (w i)))) = &0)
     ==> algebra_trace(real_ring,mixed_space_ring k)
           (\a. RESTRICTION (real_infinite_places k) (\v. a),
                RESTRICTION (complex_infinite_places k) (\v. Cx a))
           (ring_mul (mixed_space_ring k) u
             (mixed_space_map k (infinite_adele_map k
               (ring_sum k {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) (w i)))))) = &0`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  SUBGOAL_THEN
   `mixed_space_map k (infinite_adele_map k
      (ring_sum k {i | i < n}
         (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)))) =
    ring_sum (mixed_space_ring k) {i | i < n}
      (\i. ring_mul (mixed_space_ring k)
             ((\a. RESTRICTION (real_infinite_places k) (\v. a),
                   RESTRICTION (complex_infinite_places k) (\v. Cx a))
              (real_of_int(c i)))
             (mixed_space_map k (infinite_adele_map k (w i))))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL
     [`\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i)`;
      `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      (SPEC `k:A ring` LATTICE_POISSON_EMB_HOM)) THEN
    REWRITE_TAC[REAL_RING_OF_INT] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT;
      o_THM; ring_homomorphism; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
         RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
    `real_ring`; `mixed_space_ring(k:A ring)`; `{i:num | i < n}`;
    `\i:num. real_of_int((c:num->int) i)`;
    `\i:num. mixed_space_map k (infinite_adele_map k ((w:num->A) i))`;
    `u:mixed_space_point`] ALGEBRA_TRACE_MUL_LINCOMB) THEN
  ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
    REAL_RING_CLAUSES; IN_UNIV; REAL_RING_SUM; SUM_EQ_0; REAL_MUL_RZERO]);;

let LATTICE_POISSON_TRACE_MUL = prove
 (`!(k:A ring) p q.
     number_field k /\
     p IN ring_carrier(mixed_space_ring k) /\
     q IN ring_carrier(mixed_space_ring k)
     ==> algebra_trace(real_ring,mixed_space_ring k)
          (\a. RESTRICTION (real_infinite_places k) (\v. a),
               RESTRICTION (complex_infinite_places k) (\v. Cx a))
          (ring_mul (mixed_space_ring k) p q) =
         sum (real_infinite_places k) (\v. FST p v * FST q v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND p v * SND q v))`,
  ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL; FORALL_PAIR_THM;
    mixed_space_ring; PROD_RING; PRODUCT_RING; RESTRICTION;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]);;

(* copy of MIXED_SPACE_TRACE_ORTHOGONAL_INTEGRAL_BASIS of
(*    FLT/infinite_adele_mixed.ml *) *)
let LATTICE_POISSON_TRACE_ORTHOGONAL = prove
 (`!(k:A ring) w u.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I) w /\
     u IN ring_carrier(mixed_space_ring k) /\
     (!j. j < extension_degree (subfield_generated k {},k) I
          ==> algebra_trace(real_ring,mixed_space_ring k)
                (\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (ring_mul (mixed_space_ring k) u
                   (mixed_space_map k (infinite_adele_map k (w j)))) = &0)
     ==> u = ring_0(mixed_space_ring k)`,
  MATCH_ACCEPT_TAC MIXED_SPACE_TRACE_ORTHOGONAL_INTEGRAL_BASIS);;

let LATTICE_POISSON_MIXED_DUAL_SWAP = prove
 (`!(k:A ring) n (w:num->A) (w':num->A).
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k)
                  (\a. RESTRICTION (real_infinite_places k) (\v. a),
                       RESTRICTION (complex_infinite_places k) (\v. Cx a))
                  (ring_mul (mixed_space_ring k)
                     (mixed_space_map k (infinite_adele_map k (w i)))
                     (mixed_space_map k (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0)
     ==> !i j. i < n /\ j < n
               ==> algebra_trace(real_ring,mixed_space_ring k)
                     (\a. RESTRICTION (real_infinite_places k) (\v. a),
                          RESTRICTION (complex_infinite_places k) (\v. Cx a))
                     (ring_mul (mixed_space_ring k)
                        (mixed_space_map k (infinite_adele_map k (w' i)))
                        (mixed_space_map k (infinite_adele_map k (w j)))) =
                   if i = j then &1 else &0`,
  ASM_SMT_TAC[RING_MUL_SYM; LATTICE_POISSON_MAP_IN_CARRIER]);;

let LATTICE_POISSON_MIXED_SPAN_DUAL = prove
 (`!(k:A ring) J (w:num->A) (w':num->A) z.
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0) /\
     z IN ring_carrier (mixed_space_ring (k:A ring))
     ==> z = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
         (subfield_generated k {},k) I}
               (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                   (real_infinite_places k) (\v.
                       algebra_trace(real_ring,mixed_space_ring k) (\a.
                           RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k (w j))))),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k (w j)))))))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `S = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
              (real_infinite_places k) (\v.
                  algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                      (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w:num->A) j))))),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w:num->A) j))))))))
                 (mixed_space_map (k:A ring) (infinite_adele_map k
                     ((w':num->A) j))))` THEN
  SUBGOAL_THEN `S IN ring_carrier (mixed_space_ring (k:A ring))` ASSUME_TAC
      THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
       (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A ring))
             z S) (mixed_space_map (k:A ring) (infinite_adele_map k
                 ((w:num->A) i)))) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ALGEBRA_TRACE_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                   `\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                       RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w:num->A) j))))`; `i:num`]
      LATTICE_POISSON_MIXED_COORD) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LATTICE_POISSON_MIXED_DUAL_SWAP THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL; REAL_RING_CLAUSES; IN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a:A. a IN J /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fractional_ideal]) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:num->A`) THEN
  SUBGOAL_THEN `!m. m < n ==> (b:num->A) m IN ring_carrier(ring_of_integers k)
      /\
                              b m IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (mixed_space_ring (k:A ring)) (ring_sub
      (mixed_space_ring (k:A ring)) z S) (mixed_space_map (k:A ring)
          (infinite_adele_map k (a:A))) = ring_0 (mixed_space_ring (k:A
              ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_POISSON_TRACE_ORTHOGONAL THEN
    EXISTS_TAC `b:num->A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (mixed_space_ring (k:A ring)) (ring_mul (mixed_space_ring (k:A
         ring)) (ring_sub (mixed_space_ring (k:A ring)) z S) (mixed_space_map
             (k:A ring) (infinite_adele_map k (a:A)))) (mixed_space_map (k:A
                 ring) (infinite_adele_map k ((b:num->A) m))) =
      ring_mul (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A
          ring)) z S) (mixed_space_map (k:A ring) (infinite_adele_map k
              (ring_mul k a (b m))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. ring_mul k (a:A) ((b:num->A) m) =
          ring_sum k {i | i < n}
            (\i. ring_mul k (ring_of_int k (c i)) ((w:num->A) i))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_mul k (a:A) ((b:num->A) m) IN J` MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
          CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [fractional_ideal]) THEN
        REWRITE_TAC[I_THM] THEN
        ASM_SMT_TAC[RING_MUL_SYM];
        UNDISCH_TAC
         `{ring_sum k {i | i < n}
             (\i. ring_mul k (ring_of_int k ((c:num->int) i)) ((w:num->A) i))
                 |
           c IN (:num->int)} = J` THEN
        SET_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LATTICE_POISSON_MIXED_ORTH_SPAN; RING_SUB];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_SUB; RING_MUL_RID; RING_INV;
    RING_MUL_LZERO; RING_SUB_EQ_0; RING_MUL_RINV; FIELD_UNIT]);;

let LATTICE_POISSON_MIXED_SPAN = prove
 (`!(k:A ring) J (w:num->A) (w':num->A) z.
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0) /\
     z IN ring_carrier (mixed_space_ring (k:A ring))
     ==> z = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
         (subfield_generated k {},k) I}
               (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                   (real_infinite_places k) (\v.
                       algebra_trace(real_ring,mixed_space_ring k) (\a.
                           RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k (w' j))))),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k (w' j)))))))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w j))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `S = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
              (real_infinite_places k) (\v.
                  algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                      (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
              (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))))))
                 (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                     j))))` THEN
  SUBGOAL_THEN `S IN ring_carrier (mixed_space_ring (k:A ring))` ASSUME_TAC
      THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
       (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_sub (mixed_space_ring (k:A ring))
             z S) (mixed_space_map (k:A ring) (infinite_adele_map k
                 ((w':num->A) i)))) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ALGEBRA_TRACE_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                   `\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                       RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))`; `i:num`]
      LATTICE_POISSON_MIXED_COORD) THEN
    ASM_SMT_TAC[RING_SUB_REFL; REAL_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub (mixed_space_ring (k:A ring)) z S = ring_0
      (mixed_space_ring (k:A ring))` MP_TAC THENL
   [MATCH_MP_TAC MIXED_SPACE_TRACE_FORM_NONDEGENERATE THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    X_GEN_TAC `y:mixed_space_point` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                   `y:mixed_space_point`] LATTICE_POISSON_MIXED_SPAN_DUAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
      [th]) THEN
    MP_TAC(ISPECL
     [`\a. RESTRICTION (real_infinite_places (k:A ring)) (\v. a:real),
           RESTRICTION (complex_infinite_places k) (\v. Cx a)`;
      `real_ring`; `mixed_space_ring(k:A ring)`; `{j:num | j < n}`;
      `\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
          (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) y (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w:num->A) j))))`;
      `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
          j))`; `ring_sub (mixed_space_ring (k:A ring)) z S`]
     ALGEBRA_TRACE_MUL_LINCOMB) THEN
    ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
      REAL_RING_CLAUSES; IN_UNIV; RING_SUB; REAL_RING_SUM; SUM_EQ_0; REAL_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let LATTICE_POISSON_MIXED_BASIS_GROUP_ISO = prove
 (`!(k:A ring) J (w:num->A) (w':num->A).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0)
     ==> group_isomorphism
          (ring_additive_group(mixed_shape_ring {j:num | j < extension_degree
              (subfield_generated k {},k) I} ({}:num->bool)),
           ring_additive_group (mixed_space_ring (k:A ring)))
          (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
              extension_degree (subfield_generated k {},k) I}
                 (\j. ring_mul (mixed_space_ring (k:A ring)) ((RESTRICTION
                     (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_SUM];
    SUBGOAL_THEN
     `!p q. FST(ring_add (mixed_shape_ring {j:num | j < n} ({}:num->bool)) p
         q) =
            RESTRICTION {j | j < n} (\i. FST p i + FST q i)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
        REAL_RING_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:(num->real)#(num->complex)`;
                         `q:(num->real)#(num->complex)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:A ring` LATTICE_POISSON_EMB_HOM) THEN
    REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; IN_UNIV; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION;
      RING_ADD_RDISTRIB];
    GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_SUM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    X_GEN_TAC `z:mixed_space_point` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(RESTRICTION {j:num | j < n}
        (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
            (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
       RESTRICTION ({}:num->bool) (\j. Cx(&0)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_SPAN) THEN
      ASM_SIMP_TAC[RESTRICTION];
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_UNIV]];
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; FORALL_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:num->real`; `x2:num->complex`;
                         `y1:num->real`; `y2:num->complex`] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; EXTENSIONAL;
                                NOT_IN_EMPTY]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < (n:num)` THENL
       [W(MP_TAC o PART_MATCH (rand o rand) LATTICE_POISSON_MIXED_COORD o
          lhand o snd) THEN
        MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                       `y1:num->real`;
                       `j:num`] LATTICE_POISSON_MIXED_COORD) THEN
        ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[]]]);;

let LATTICE_POISSON_MIXED_TRACE_CONT = prove
 (`!(k:A ring) (c:mixed_space_point).
     number_field k /\ c IN ring_carrier (mixed_space_ring (k:A ring))
     ==> continuous_map (mixed_space_topology k,euclideanreal)
           (\z. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
               (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_RING_MUL_COMPONENTS) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\z:mixed_space_point.
      sum (real_infinite_places k) (\v. FST z v * FST c v) +
      sum (complex_infinite_places k) (\v. &2 * Re(SND z v * SND c v))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
      MIXED_SPACE_RING_SHAPE; MIXED_SPACE_ALGEBRA_TRACE; RING_MUL; RESTRICTION];
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_RMUL; CONTINUOUS_MAP_MIXED_SPACE_PROJ];
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN ASM_SIMP_TAC[RE_DEF;
        CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_COMPLEX_MUL;
        CONTINUOUS_MAP_MIXED_SPACE_PROJ; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
        IN_UNIV]]]);;

(* copy of CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE of FLT/shapepoisson.ml *)
let LATTICE_POISSON_CONTINUOUS_COORD = prove
 (`!(rpl:I->bool) (cpl:I->bool) v.
     v IN rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                        (\x. FST x v)`,
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE);;

let LATTICE_POISSON_MIXED_LINCOMB_CONT = prove
 (`!(k:A ring) (n:num) (c:num->mixed_space_point).
     (!j. j < n ==> c j IN ring_carrier (mixed_space_ring (k:A ring)))
     ==> continuous_map
          (mixed_shape_topology {j:num | j < n} ({}:num->bool),
           mixed_space_topology k)
          (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                 (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))) (c j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:(num->real)#(num->complex).
      ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
          (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places k)
              (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j))) (c j)) =
      (RESTRICTION (real_infinite_places k)
         (\v. sum {j | j < n} (\j. FST x j * FST (c j) v)),
       RESTRICTION (complex_infinite_places k)
         (\v. vsum {j | j < n} (\j. Cx(FST x j) * SND (c j) v)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `x:(num->real)#(num->complex)` THEN
    ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_RING_MUL_COMPONENTS) THEN
    SUBGOAL_THEN
     `!j. j < n ==> ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
         (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex)) j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST
          (x:(num->real)#(num->complex)) j)))
                      (c j) IN ring_carrier (mixed_space_ring (k:A ring))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPEC_ALL LATTICE_POISSON_EMB_HOM) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; REAL_RING_CLAUSES;
        IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`product_ring (real_infinite_places (k:A ring)) (\v:A->real.
         real_ring)`;
      `product_ring (complex_infinite_places (k:A ring))
                    (\v:A->real. complex_ring)`;
      `\j:num. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
          (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex)) j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST
          (x:(num->real)#(num->complex)) j)))
                 ((c:num->mixed_space_point) j)`;
      `{j:num | j < (n:num)}`] RING_SUM_PROD_RING) THEN
    ASM_SIMP_TAC[GSYM mixed_space_ring; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[o_DEF; PAIR_EQ; RING_SUM_PRODUCT_RING; FINITE_NUMSEG_LT;
      PRODUCT_RING; IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN]
      RESTRICTION_IN_EXTENSIONAL; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV;
      RESTRICTION_EXTENSION; RESTRICTION; REAL_RING_SUM; COMPLEX_RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
    CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_SUM; MATCH_MP_TAC CONTINUOUS_MAP_VSUM] THEN
  (REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `{}:num->bool`; `j:num`]
    LATTICE_POISSON_CONTINUOUS_COORD) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_CONST;
                 TOPSPACE_EUCLIDEAN; IN_UNIV]]));;

let LATTICE_POISSON_MIXED_DUALCOORD_CONT = prove
 (`!(k:A ring) (n:num) (d:num->mixed_space_point).
     number_field k /\ (!j. j < n ==> d j IN ring_carrier (mixed_space_ring
         (k:A ring)))
     ==> continuous_map
          (mixed_space_topology k,
           mixed_shape_topology {j:num | j < n} ({}:num->bool))
          (\z. RESTRICTION {j:num | j < n} (\j.
              algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (d j))),
               RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))`,
  ASM_SIMP_TAC[mixed_shape_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
    CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_EXTENSIONAL; NOT_IN_EMPTY; IN_ELIM_THM; RESTRICTION;
    LATTICE_POISSON_MIXED_TRACE_CONT]);;

let LATTICE_POISSON_MIXED_BASIS_LATTICE = prove
 (`!(k:A ring) (n:num) (w:num->A) (J:A->bool).
     number_field k /\ (!i. i < n ==> w i IN ring_carrier k) /\
     {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J
     ==> IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                      (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                          (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))
               {x | x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                                       ({}:num->bool)) /\
                    (!j. j < n ==> integer(FST x j))} =
         IMAGE (mixed_space_map k o infinite_adele_map k) J`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  SUBGOAL_THEN
   `!c:num->int.
      (mixed_space_map k o infinite_adele_map (k:A ring))
        (ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)))
            =
      ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
        (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
            (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[o_THM; LATTICE_POISSON_MIXED_Y_PHI];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:mixed_space_point` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `ring_sum k {i:num | i < n}
        (\i. ring_mul k
               (ring_of_int k (int_of_real(FST (x:(num->real)#(num->complex))
                   i)))
               ((w:num->A) i))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(ISPEC
        `\i:num. int_of_real(FST (x:(num->real)#(num->complex)) i)` th)]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM; REAL_OF_INT_OF_REAL];
      EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      EXISTS_TAC `\i:num. int_of_real(FST (x:(num->real)#(num->complex)) i)`
          THEN
      REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `(RESTRICTION {j:num | j < n} (\j. real_of_int((c:num->int) j)),
       RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
    ASM_SIMP_TAC[RESTRICTION; mixed_shape_ring; PROD_RING; PRODUCT_RING;
      IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
      COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM; INTEGER_REAL_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* Integration over the shape ring; the tent function.                       *)
(* ------------------------------------------------------------------------- *)

(* copy of CONTINUOUS_MAP_MIXED_SHAPE_TENT of FLT/shapepoisson.ml *)
let LATTICE_POISSON_CONTINUOUS_TENT = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     FINITE rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
          (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_MIXED_SHAPE_TENT);;

(* copy of SHAPE_TENT_PARTITION of FLT/shapepoisson.ml *)
let LATTICE_POISSON_TENT_PARTITION = prove
 (`!(rpl:I->bool) (y:I->real).
     FINITE rpl
     ==> ?P. FINITE P /\ P SUBSET cartesian_product rpl (\v:I. (:int)) /\
             !u. FINITE u /\ P SUBSET u /\
                 u SUBSET cartesian_product rpl (\v:I. (:int))
                 ==> sum u (\n. product rpl
                          (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) =
                     &1`,
  MATCH_ACCEPT_TAC SHAPE_TENT_PARTITION);;

(* copy of LEFT_INVARIANT_MEASURE_INTEGRAL_GROUP_MUL of FLT/shapepoisson.ml *)
let LATTICE_POISSON_HAAR_TRANSLATE = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE);;

(* copy of SHAPE_TENT_TRANSLATE_INTEGRAL of FLT/shapepoisson.ml *)
let LATTICE_POISSON_TENTN_INT = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (g:mixed_point->complex) (n:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) g
     ==> measure_integrable m
          (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) /\
         measure_integrable m
          (\x. g x * Cx(product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) /\
         measure_integral m
          (\x. g x * Cx(product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
         measure_integral m
          (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
  MATCH_ACCEPT_TAC SHAPE_TENT_TRANSLATE_INTEGRAL);;

(* copy of MEASURE_REAL_INTEGRABLE_OF_CX of FLT/shapepoisson.ml *)
let LATTICE_POISSON_CX_REAL_INTEGRABLE = prove
 (`!(m:A measure_space) (r:A->real).
     measure_integrable m (\x. Cx(r x)) ==> measure_real_integrable m r`,
  MATCH_ACCEPT_TAC MEASURE_REAL_INTEGRABLE_OF_CX);;

let LATTICE_POISSON_MI_LMUL_GEN = prove
 (`!m (f:A->complex) a.
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL);;

(* copy of SHAPE_TENT_CHARACTER_INTEGRAL_ZERO of FLT/shapepoisson.ml *)
let LATTICE_POISSON_SHAPE_TENT_CHAR_ZERO = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space) (j:I->int)
    (i0:I).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     i0 IN rpl /\ ~(j i0 = &0)
     ==> measure_integral m
          (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(j v))))) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
         Cx(&0)`,
  MATCH_ACCEPT_TAC SHAPE_TENT_CHARACTER_INTEGRAL_ZERO);;

(* copy of SHAPE_TENT_INTEGRAL_POS of FLT/shapepoisson.ml *)
let LATTICE_POISSON_SHAPE_TENT_INTEGRAL_POS = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> ?t. &0 < t /\
             measure_integral m
              (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
             Cx t`,
  MATCH_ACCEPT_TAC SHAPE_TENT_INTEGRAL_POS);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation on the shape ring for a translated function; the        *)
(* constant in it, by the tent function.                                     *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_SHIFT_ADD = prove
 (`!(rpl:I->bool) (x:mixed_point) (t:I->real).
     x IN ring_carrier(mixed_shape_ring rpl {})
     ==> (RESTRICTION rpl t, RESTRICTION {} (\v:I. Cx(&0)))
         IN group_carrier(ring_additive_group(mixed_shape_ring rpl {})) /\
         (RESTRICTION rpl (\v. FST x v + t v), SND x) =
         group_mul (ring_additive_group(mixed_shape_ring rpl {}))
          (RESTRICTION rpl t, RESTRICTION {} (\v:I. Cx(&0))) x`,
  SIMP_TAC[FORALL_PAIR_THM; RING_ADDITIVE_GROUP; mixed_shape_ring; PROD_RING;
    PRODUCT_RING; IN_CROSS; REAL_RING_CLAUSES; IN_CARTESIAN_PRODUCT; IN_UNIV;
      PAIR_EQ; FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM; NOT_IN_EMPTY;
    REAL_ADD_SYM]);;

let LATTICE_POISSON_NORM_E = prove
 (`!s:real. norm(cexp(Cx(&2 * pi) * ii * Cx s)) = &1`,
  GEN_TAC THEN
  ONCE_REWRITE_TAC[COMPLEX_RING
   `Cx a * ii * Cx(s:real) = ii * (Cx a * Cx s)`] THEN
  REWRITE_TAC[GSYM CX_MUL; NORM_CEXP_II]);;

let LATTICE_POISSON_FT_SHIFT = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (t:I->real) (k:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> measure_integral m
          (\x. f(RESTRICTION rpl (\v. FST x v + t v),SND x) *
               cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) =
         measure_integral m
          (\x. f x *
               cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) *
         cexp(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. t v * real_of_int(k v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:mixed_point measure_space) =
                ring_carrier(mixed_shape_ring rpl {})` ASSUME_TAC THENL
  [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
   ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(mixed_shape_ring (rpl:I->bool) {})`;
    `m:mixed_point measure_space`;
    `(RESTRICTION rpl (t:I->real), RESTRICTION {} (\v:I. Cx(&0)))`;
    `\y:mixed_point.
       (f:mixed_point->complex) y *
       cexp(--(Cx(&2 * pi) * ii *
               Cx(sum rpl (\v. (FST y v - (t:I->real) v) *
                               real_of_int((k:I->int) v)))))`]
   LATTICE_POISSON_HAAR_TRANSLATE) THEN
  ANTS_TAC THENL
  [ASM_SMT_TAC[haar_measure; LATTICE_POISSON_SHIFT_ADD; RING_0];
   ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = b /\ c = d ==> a = c ==> b = d`) THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
    `!(m:mixed_point measure_space)
      (f:mixed_point->complex) g.
       (!x. x IN measure_carrier m ==> f x = g x)
       ==> measure_integral m f = measure_integral m g`) THEN
   ASM_REWRITE_TAC[] THEN
   X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
   MP_TAC(SPEC_ALL LATTICE_POISSON_SHIFT_ADD) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REWRITE_TAC[] THEN
   ASM_SMT_TAC[SUM_EQ; RESTRICTION];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:mixed_point.
       (f:mixed_point->complex) y *
       cexp(--(Cx(&2 * pi) * ii *
               Cx(sum rpl (\v. (FST y v - (t:I->real) v) *
                               real_of_int((k:I->int) v)))))) =
    (\y. cexp(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. t v * real_of_int(k v)))) *
         (f y * cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum rpl (\v. FST y v * real_of_int(k v)))))))`
  SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:mixed_point` THEN
   ASM_SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB; CX_SUB;
     COMPLEX_RING `--((a:complex) * i * (x - t)) = --(a * i * x) + a * i * t`;
     CEXP_ADD] THEN
   MATCH_ACCEPT_TAC(COMPLEX_RING `!a b c:complex. a * b * c = c * a * b`);
   REWRITE_TAC[LATTICE_POISSON_MI_LMUL_GEN] THEN
   MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

let LATTICE_POISSON_SHAPE_SUMMATION_TRANSLATE = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> ?c. &0 < c /\
             !(f:mixed_point->complex) (C:real) (t:I->real).
               continuous_map (mixed_shape_topology rpl {},
                               (euclidean:complex topology)) f /\
               (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                    ==> norm(f x) <=
                        C * product rpl
                              (\v. inv((&1 + abs(FST x v)) pow 2))) /\
               family_summable (cartesian_product rpl (\v:I. (:int)))
                 (\k. measure_integral m
                       (\x. f x *
                            cexp(--(Cx(&2 * pi) * ii *
                                    Cx(sum rpl
                                       (\v. FST x v * real_of_int(k v)))))))
               ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                            RESTRICTION {} (\v:I. Cx(&0)))) /\
                   family_sum (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                            RESTRICTION {} (\v:I. Cx(&0)))) =
                   Cx c *
                   family_sum (cartesian_product rpl (\v:I. (:int)))
                     (\k. measure_integral m
                           (\x. f x *
                                cexp(--(Cx(&2 * pi) * ii *
                                        Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v))))))
                                             *
                          cexp(Cx(&2 * pi) * ii *
                               Cx(sum rpl (\v. t v * real_of_int(k v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHAPE_POISSON_SUMMATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\x:mixed_point.
       (f:mixed_point->complex)
       (RESTRICTION rpl (\v. FST x v + (t:I->real) v),SND x)`;
    `abs(C:real) * product rpl (\v. (&1 + abs((t:I->real) v)) pow 2)`]) THEN
  ASM_SIMP_TAC[LATTICE_POISSON_FT_SHIFT] THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`mixed_shape_topology (rpl:I->bool) {}`;
      `mixed_shape_topology (rpl:I->bool) {}`;
      `euclidean:complex topology`;
      `\x:mixed_point. (RESTRICTION rpl (\v. FST x v + (t:I->real) v), SND x)`;
      `f:mixed_point->complex`] CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP; o_DEF];
    X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(RESTRICTION rpl (\v. FST (x:mixed_point) v +
                            (t:I->real) v), SND x)`) THEN
    ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN; RESTRICTION;
      GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(C:real) * p <= abs C * p /\ abs C * p <= abs C * q
      ==> n <= C * p ==> n <= abs C * q`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; PRODUCT_MUL; PRODUCT_POS_LE; REAL_LE_INV_EQ;
      REAL_POW_LE; PRODUCT_LE; REAL_DECAY_SHIFT_LE];
    UNDISCH_TAC
     `family_summable (cartesian_product (rpl:I->bool) (\v:I. (:int)))
       (\k. measure_integral (m:mixed_point measure_space)
             (\x. (f:mixed_point->complex) x *
                  cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum rpl (\v. FST x v * real_of_int(k v)))))))`
                              THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_MUL;
                LATTICE_POISSON_NORM_E;
                REAL_MUL_RID]];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:I->int. RESTRICTION rpl
       (\v. RESTRICTION rpl (\v. real_of_int(n v)) v + (t:I->real) v) =
     RESTRICTION rpl (\v. t v + real_of_int(n v))`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION]);;

let LATTICE_POISSON_SING = prove
 (`!s a f:A->complex.
        a IN s /\ (!x. x IN s /\ ~(x = a) ==> f x = Cx(&0))
        ==> family_summable s f /\ family_sum s f = f a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{a:A} SUBSET s /\
                (!x. x IN s /\ ~(x IN {a}) ==> (f:A->complex) x = vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  ASM_SMT_TAC[FAMILY_SUMMABLE_SUPERSET; FAMILY_SUMMABLE_FINITE; FINITE_SING;
    FAMILY_SUM_UNIQUE; FAMILY_SUMS_SUPERSET; FAMILY_SUMS_FINITE; VSUM_SING]);;

let LATTICE_POISSON_TENT_LE = prove
 (`!y:real. max (&0) (&1 - abs y) <= &4 * inv((&1 + abs y) pow 2)`,
  GEN_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + abs(y:real)) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  ASM_CASES_TAC `abs(y:real) <= &1` THENL
   [TRANS_TAC REAL_LE_TRANS `&1 * (&2:real) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      CONV_TAC REAL_RAT_REDUCE_CONV];
    SUBGOAL_THEN `max (&0) (&1 - abs(y:real)) = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let LATTICE_POISSON_TENT_DECAY = prove
 (`!(rpl:I->bool) (x:mixed_point).
     FINITE rpl
     ==> norm(Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) <=
         &4 pow CARD rpl * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN
   `&0 <= product rpl (\v:I. max (&0) (&1 - abs(FST (x:mixed_point) v)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= (p:real) ==> abs p = p`] THEN
  ASM_SMT_TAC[PRODUCT_CONST; PRODUCT_MUL; PRODUCT_LE; LATTICE_POISSON_TENT_LE]);;

let LATTICE_POISSON_TENT_INT_PT = prove
 (`!(rpl:I->bool) (n:I->int).
     FINITE rpl /\ n IN cartesian_product rpl (\v. (:int))
     ==> product rpl (\v. max (&0) (&1 - abs(real_of_int(n v)))) =
         if n = RESTRICTION rpl (\v. &0) then &1 else &0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ_1 THEN
    ASM_SIMP_TAC[RESTRICTION; int_of_num_th] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[PRODUCT_EQ_0]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN
  ASM_CASES_TAC `(v:I) IN rpl` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[];
    UNDISCH_TAC `(n:I->int) IN cartesian_product rpl (\v. (:int))` THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]]);;

let LATTICE_POISSON_NZ_COORD = prove
 (`!(rpl:I->bool) (k:I->int).
     k IN cartesian_product rpl (\v. (:int)) /\
     ~(k = RESTRICTION rpl (\v. &0))
     ==> ?i0. i0 IN rpl /\ ~(k i0 = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:I` THEN
  ASM_CASES_TAC `(v:I) IN rpl` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(k:I->int) IN cartesian_product rpl (\v. (:int))` THEN
  ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]);;

let LATTICE_POISSON_TENT_FT_ZERO = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space) (k:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     k IN cartesian_product rpl (\v. (:int)) /\
     ~(k = RESTRICTION rpl (\v. &0))
     ==> measure_integral m
          (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))) *
               cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(k v)))))) =
         Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_NZ_COORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
                 `k:I->int`; `i0:I`] LATTICE_POISSON_SHAPE_TENT_CHAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let LATTICE_POISSON_SHAPE_CONSTANT_TENT = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> ?c. &0 < c /\
             c * measure_real_integral m
                  (\x. product rpl (\v. max (&0) (&1 - abs(FST x v)))) =
                      &1 /\
             !(f:mixed_point->complex) (C:real) (t:I->real).
               continuous_map (mixed_shape_topology rpl {},
                               (euclidean:complex topology)) f /\
               (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                    ==> norm(f x) <=
                        C * product rpl
                              (\v. inv((&1 + abs(FST x v)) pow 2))) /\
               family_summable (cartesian_product rpl (\v:I. (:int)))
                 (\k. measure_integral m
                       (\x. f x *
                            cexp(--(Cx(&2 * pi) * ii *
                                    Cx(sum rpl
                                       (\v. FST x v * real_of_int(k v)))))))
               ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                            RESTRICTION {} (\v:I. Cx(&0)))) /\
                   family_sum (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. t v + real_of_int(n v)),
                            RESTRICTION {} (\v:I. Cx(&0)))) =
                   Cx c *
                   family_sum (cartesian_product rpl (\v:I. (:int)))
                     (\k. measure_integral m
                           (\x. f x *
                                cexp(--(Cx(&2 * pi) * ii *
                                        Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v))))))
                                             *
                          cexp(Cx(&2 * pi) * ii *
                               Cx(sum rpl (\v. t v * real_of_int(k v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n:I->int.
      product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
                                           (\v. real_of_int(n v)) v))) =
      product rpl (\v. max (&0) (&1 - abs(real_of_int(n v))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_SHAPE_SUMMATION_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_SHAPE_TENT_INTEGRAL_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `measure_real_integral m
     (\x:mixed_point.
        product rpl (\v. max (&0) (&1 - abs(FST x v)))) = t0`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRAL_CX; CX_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\x:mixed_point. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
    `(&4:real) pow CARD(rpl:I->bool)`; `\v:I. (&0:real)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CONTINUOUS_MAP_CX; LATTICE_POISSON_CONTINUOUS_TENT];
      ASM_SMT_TAC[LATTICE_POISSON_TENT_DECAY];
      W(fun (asl,w) -> MP_TAC(ISPECL
        [`cartesian_product rpl (\v:I. (:int))`;
         `RESTRICTION rpl (\v:I. &0:int)`; rand w] LATTICE_POISSON_SING)) THEN
      ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; LATTICE_POISSON_TENT_FT_ZERO]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REAL_ADD_LID; REAL_MUL_LZERO; SUM_0; COMPLEX_MUL_RZERO;
              CEXP_0; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC(MESON[]
   `!a b. a = Cx(&1) /\ b = Cx t0
          ==> a = Cx c * b ==> Cx c * Cx t0 = Cx(&1)`) THEN
  CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(ISPECL
      [`cartesian_product rpl (\v:I. (:int))`;
       `RESTRICTION rpl (\v:I. &0:int)`;
       rand(lhand w)] LATTICE_POISSON_SING)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
        LATTICE_POISSON_TENT_INT_PT];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[CX_INJ] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN
      SIMP_TAC[RESTRICTION; int_of_num_th] THEN REAL_ARITH_TAC];
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`cartesian_product rpl (\v:I. (:int))`;
       `RESTRICTION rpl (\v:I. &0:int)`;
       rand(lhand w)] LATTICE_POISSON_SING)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; LATTICE_POISSON_TENT_FT_ZERO];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!x:mixed_point.
          sum rpl (\v. FST x v *
                       real_of_int(RESTRICTION rpl (\v:I. &0:int) v)) = &0`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[SUM_EQ_0; RESTRICTION];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                      COMPLEX_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* The trace pairing in the coordinates of the basis; the dual lattice.      *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_DUAL_PAIR_INTEGER = prove
 (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (J:A->bool)
    (x:(num->real)#(num->complex)) (y:A).
     number_field k /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < n} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0) /\
     (!j. j < n ==> integer(FST x j)) /\ y IN J
     ==> integer(algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
         (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring))
                    (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                       (\j. ring_mul (mixed_space_ring (k:A ring))
                           (RESTRICTION (real_infinite_places k) (\v. FST x
                               j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
                    (mixed_space_map (k:A ring) (infinite_adele_map k
                        (y)))))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(GEN `c:num->int` (SPEC_ALL LATTICE_POISSON_MIXED_Y_PHI)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(y:A) IN J` THEN EXPAND_TAC "J" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
               RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
    `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j < n}`;
    `\j:num. real_of_int((c:num->int) j)`; `\j:num. mixed_space_map (k:A ring)
        (infinite_adele_map k ((w:num->A) j))`;
    `ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
       (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
           (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex))
               j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST
          (x:(num->real)#(num->complex)) j)))
                        (mixed_space_map (k:A ring) (infinite_adele_map k
                            ((w':num->A) j))))`]
   ALGEBRA_TRACE_MUL_LINCOMB)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 RING_SUM; REAL_RING_CLAUSES; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
  MATCH_MP_TAC INTEGER_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGER_MUL THEN REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                 `FST(x:(num->real)#(num->complex))`; `i:num`]
    LATTICE_POISSON_MIXED_COORD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC LATTICE_POISSON_MIXED_DUAL_SWAP THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let LATTICE_POISSON_MIXED_DUAL_LATTICE = prove
 (`!(k:A ring) J (w:num->A) (w':num->A).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
     ==> IMAGE (\b. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
           {x | x IN ring_carrier k /\
                !y. y IN J
                    ==> ?n. algebra_trace (subfield_generated k {},k)
                        I
                              (ring_mul k x y) = ring_of_int k n} =
         IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
             extension_degree (subfield_generated k {},k) I}
                      (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                          (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
           {x | x IN ring_carrier(mixed_shape_ring {j:num | j <
               extension_degree (subfield_generated k {},k) I}
                                                   ({}:num->bool)) /\
                (!j. j < extension_degree (subfield_generated k {},k)
                    I ==> integer(FST x j))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  ASM_SIMP_TAC[GSYM MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `z:mixed_space_point` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC
     `(RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I}
         (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
             RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w:num->A) j))))),
       RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_SPAN_DUAL) THEN
      ASM_SIMP_TAC[RESTRICTION];
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; REAL_RING_CLAUSES;
                  COMPLEX_RING_CLAUSES; IN_UNIV];
      ASM_SMT_TAC[RESTRICTION]];
    DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LATTICE_POISSON_DUAL_PAIR_INTEGER THEN
    MAP_EVERY EXISTS_TAC [`w:num->A`; `J:A->bool`] THEN
    ASM_SMT_TAC[]]);;

let LATTICE_POISSON_MIXED_BASIS_PAIRING = prove
 (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (x:num->real) (y:num->real).
     number_field k /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) =
                if i = j then &1 else &0)
     ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
         (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring))
             (ring_sum (mixed_space_ring (k:A ring)) {i | i < n} (\i. ring_mul
                 (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. x i),
      RESTRICTION (complex_infinite_places k) (\v. Cx(x i))) (mixed_space_map
          (k:A ring) (infinite_adele_map k (w i)))))
             (ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
                 (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. y j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(y j))) (mixed_space_map
          (k:A ring) (infinite_adele_map k (w' j)))))) =
         sum {j | j < n} (\j. x j * y j)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
               RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
    `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j < n}`;
        `y:num->real`;
    `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k ((w':num->A)
        j))`;
    `ring_sum (mixed_space_ring (k:A ring)) {i | i < n}
       (\i. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
           (real_infinite_places k) (\v. (x:num->real) i),
      RESTRICTION (complex_infinite_places k) (\v. Cx((x:num->real) i)))
          (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
              i))))`]
   ALGEBRA_TRACE_MUL_LINCOMB)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 RING_SUM; REAL_RING_CLAUSES; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_RING_SUM; REAL_RING_CLAUSES] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LATTICE_POISSON_MIXED_COORD] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Decay of a mixed Schwartz function in the coordinates of the basis.       *)
(* ------------------------------------------------------------------------- *)

(* copy of MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_PRODUCT_DECAY of
(*    FLT/adelicschwartz.ml *)                                       *)
let LATTICE_POISSON_PRODUCT_DECAY = prove
 (`!(c:B->C->real) (h:C->real) (P:C->bool).
     (!y. P y ==> &0 <= h y) /\ (?b. !y. P y ==> h y <= b)
     ==> !S. FINITE S
             ==> (!v y. v IN S /\ P y ==> &0 <= c v y) /\
                 (!v M. v IN S ==> ?b. !y. P y ==> c v y pow M * h y <= b)
                 ==> !M. ?D. !y. P y ==> product S (\v. c v y pow M) * h y <=
                     D`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PRODUCT_DECAY);;

(* copy of MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_ONE_PLUS_POW of
(*    FLT/adelicschwartz.ml *)                                      *)
let LATTICE_POISSON_ONE_PLUS_POW = prove
 (`!(t:real) M. &0 <= t ==> (&1 + t) pow M <= &2 pow M * (&1 + t pow M)`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_ONE_PLUS_POW);;

let LATTICE_POISSON_SUM_LE_PRODUCT = prove
 (`!(t:B->real) s.
     FINITE s /\ (!v. v IN s ==> &0 <= t v)
     ==> &1 + sum s t <= product s (\v. &1 + t v)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES; PRODUCT_CLAUSES] THEN REAL_ARITH_TAC; ALL_TAC]
       THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `&1 + sum s (t:B->real) <= product s (\v. &1 + t v) /\
    &0 <= sum s t /\ &0 <= t(a:B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUM_POS_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + t(a:B)) * (&1 + sum s (t:B->real))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let LATTICE_POISSON_INFINITE_PLACES_NONEMPTY = prove
 (`!k:A ring. number_field k ==> ?v. v IN infinite_places k`,
  ASM_SMT_TAC[CARD_INFINITE_PLACES; CARD_CLAUSES; CARD_EQ_0;
    FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY]);;

let LATTICE_POISSON_POW_BOUND = prove
 (`!(t:real) (h:real) (b0:real) (b1:real) (M:num).
     &0 <= t /\ &0 <= h /\ h <= b0 /\ t pow M * h <= b1
     ==> (&1 + t) pow M * h <= &2 pow M * (b0 + b1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 pow M * (&1 + t pow M)) * (h:real)` THEN
  ASM_SMT_TAC[LATTICE_POISSON_ONE_PLUS_POW; REAL_MUL_ASSOC; REAL_LE_LMUL;
    REAL_POW_LE]);;

let LATTICE_POISSON_MIXED_SCHWARTZ_SUM_DECAY = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> !N. ?D. !z. z IN ring_carrier (mixed_space_ring (k:A ring))
               ==> (&1 + sum (infinite_places k)
                          (\v. if v IN real_infinite_places k
                               then abs(FST z v) else norm(SND z v))) pow N *
                   norm(g z) <= D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[mixed_schwartz]) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:mixed_space_point list-> mixed_space_point->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "d0") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC
       "B")))) THEN
  SUBGOAL_THEN
   `!v (M:num). v IN infinite_places k
          ==> ?b. !z. z IN ring_carrier (mixed_space_ring (k:A ring))
                      ==> (&1 + (if v IN real_infinite_places k
                                 then abs(FST z v) else norm(SND z v))) pow M
                                     *
                   norm((g:mixed_space_point->complex) z)
                          <= b`
  (LABEL_TAC "pv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "B" (fun th ->
      MP_TAC(SPECL [`[]:mixed_space_point list`; `0`; `v:A->real`] th) THEN
      MP_TAC(SPECL [`[]:mixed_space_point list`; `M:num`;
                    `v:A->real`] th)) THEN
    USE_THEN "d0" (fun th -> REWRITE_TAC[th; real_pow; REAL_MUL_LID]) THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `b0:real`)
        THEN
    EXISTS_TAC `&2 pow M * (b0 + b1:real)` THEN
    ASM_SMT_TAC[LATTICE_POISSON_POW_BOUND; NORM_POS_LE; complex_infinite_places];
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL
   [`\v (z:mixed_space_point).
       &1 + (if v IN real_infinite_places k then abs(FST z v)
             else norm(SND z v))`;
    `\z. norm((g:mixed_space_point->complex) z)`;
    `\z:mixed_space_point. z IN ring_carrier (mixed_space_ring (k:A ring))`]
   LATTICE_POISSON_PRODUCT_DECAY) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[NORM_POS_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LATTICE_POISSON_INFINITE_PLACES_NONEMPTY; real_pow];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `infinite_places (k:A ring)`) THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `N:num`) THEN
  EXISTS_TAC `D:real` THEN
  X_GEN_TAC `z:mixed_space_point` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `product (infinite_places k) (\v. (&1 + (if v IN
    real_infinite_places k then abs(FST z v) else norm(SND z v))) pow N) *
    norm((g:mixed_space_point->complex) z)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE; PRODUCT_POW;
    FINITE_INFINITE_PLACES] THEN
  ASM_SMT_TAC[REAL_POW_LE2; SUM_POS_LE; FINITE_INFINITE_PLACES; NORM_POS_LE;
    LATTICE_POISSON_SUM_LE_PRODUCT]);;

let LATTICE_POISSON_PLACE_SUM_SPLIT = prove
 (`!(k:A ring) (f:(A->real)->real).
     number_field k
     ==> FINITE(real_infinite_places k) /\ FINITE(complex_infinite_places k)
         /\
         sum (infinite_places k) f =
         sum (real_infinite_places k) f + sum (complex_infinite_places k) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
  MP_TAC(SPEC `k:A ring` FINITE_INFINITE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)
      THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]]
      THEN
  SUBGOAL_THEN
   `infinite_places (k:A ring) =
    real_infinite_places k UNION complex_infinite_places k`
  SUBST1_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUM_UNION THEN ASM_REWRITE_TAC[complex_infinite_places] THEN
  SET_TAC[]);;

let LATTICE_POISSON_PLACE_TERM_LE = prove
 (`!(k:A ring) (z:mixed_space_point).
     number_field k
     ==> &0 <= sum (infinite_places k)
                 (\v. if v IN real_infinite_places k then abs(FST z v)
                      else norm(SND z v)) /\
         (!v. v IN real_infinite_places k
              ==> abs(FST z v) <=
                  sum (infinite_places k)
                    (\v. if v IN real_infinite_places k then abs(FST z v)
                         else norm(SND z v))) /\
         (!v. v IN complex_infinite_places k
              ==> norm(SND z v) <=
                  sum (infinite_places k)
                    (\v. if v IN real_infinite_places k then abs(FST z v)
                         else norm(SND z v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v. v IN complex_infinite_places (k:A ring)
        ==> v IN infinite_places k /\ ~(v IN real_infinite_places k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_POS_LE; SUM_POS_LE; FINITE_INFINITE_PLACES;
    REAL_COMPLEX_INFINITE_PLACES_SUBSET; LF_SUM_MEMBER]);;

let LATTICE_POISSON_PAIR_BOUND = prove
 (`!(k:A ring) (z:mixed_space_point)
    (y:mixed_space_point).
     number_field k
     ==> abs(sum (real_infinite_places k) (\v. FST z v * FST y v) +
             sum (complex_infinite_places k)
               (\v. &2 * Re(SND z v * SND y v))) <=
         &2 * sum (infinite_places k)
                (\v. if v IN real_infinite_places k then abs(FST y v)
                     else norm(SND y v)) *
              sum (infinite_places k)
                (\v. if v IN real_infinite_places k then abs(FST z v)
                     else norm(SND z v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\v:A->real. (&0:real)`]
         LATTICE_POISSON_PLACE_SUM_SPLIT)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN complex_infinite_places (k:A ring)
        ==> ~(v IN real_infinite_places k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places; IN_DIFF] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Sz = sum (infinite_places (k:A ring))
          (\v. if v IN real_infinite_places k then abs(FST
              (z:mixed_space_point) v)
               else norm(SND z v))` THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_PLACE_TERM_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs(sum (real_infinite_places (k:A ring)) (\v. FST
       (z:mixed_space_point) v * FST
           (y:mixed_space_point) v)) <=
    sum (real_infinite_places k) (\v. abs(FST y v)) * Sz`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_RMUL] THEN ASM_SMT_TAC[REAL_LE_TRANS; SUM_ABS; SUM_LE;
      REAL_ABS_MUL; REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(sum (complex_infinite_places (k:A ring)) (\v. &2 * Re(SND
       (z:mixed_space_point) v * SND
           (y:mixed_space_point) v))) <=
    &2 * sum (complex_infinite_places k) (\v. norm(SND y v)) * Sz`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
    TRANS_TAC REAL_LE_TRANS `sum (complex_infinite_places (k:A ring)) (\v. abs(&2 *
      Re(SND (z:mixed_space_point) v * SND
      (y:mixed_space_point) v)))`
                             THEN
    ASM_SIMP_TAC[SUM_ABS] THEN ASM_SMT_TAC[SUM_LE; REAL_ABS_MUL; REAL_LE_LMUL;
      REAL_LE_TRANS; COMPLEX_NORM_GE_RE_IM; COMPLEX_NORM_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v. if v IN real_infinite_places (k:A ring)
         then abs(FST (y:mixed_space_point) v)
         else norm(SND y v)`] LATTICE_POISSON_PLACE_SUM_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum (real_infinite_places (k:A ring))
      (\v. if v IN real_infinite_places k
           then abs(FST (y:mixed_space_point) v)
           else norm(SND y v)) =
    sum (real_infinite_places k) (\v. abs(FST y v)) /\
    sum (complex_infinite_places k)
      (\v. if v IN real_infinite_places k then abs(FST y v)
           else norm(SND y v)) =
    sum (complex_infinite_places k) (\v. norm(SND y v))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let LATTICE_POISSON_MIXED_BASIS_DECAY = prove
 (`!(k:A ring) n (w:num->A) (w':num->A)
    (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
     ==> ?C. !x. x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                                    ({}:num->bool))
                 ==> norm(g(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                              (\j. ring_mul (mixed_space_ring (k:A ring))
                                  (RESTRICTION (real_infinite_places k) (\v.
                                      FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) <=
                     C * product {j | j < n}
                           (\j. inv((&1 + abs(FST x j)) pow 2))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  ABBREV_TAC
   `S = \z:mixed_space_point.
          sum (infinite_places k)
            (\v. if v IN real_infinite_places k then abs(FST z v)
                 else norm(SND z v))` THEN
  SUBGOAL_THEN `!z:mixed_space_point. &0 <= (S:mixed_space_point->real) z`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[LATTICE_POISSON_PLACE_TERM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y:mixed_space_point.
      abs(sum (real_infinite_places k) (\v. FST z v * FST y v) +
          sum (complex_infinite_places k) (\v. &2 * Re(SND z v * SND y v))) <=
      &2 * S y * S z`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[LATTICE_POISSON_PAIR_BOUND]; ALL_TAC] THEN
  ABBREV_TAC `K = &2 * sum {j | j < n} (\j. S(mixed_space_map (k:A ring)
      (infinite_adele_map k ((w':num->A) j))))` THEN
  SUBGOAL_THEN `&0 <= (K:real) /\ !j. j < n ==> &2 * S(mixed_space_map (k:A
      ring)
      (infinite_adele_map k ((w':num->A) j))) <= K`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_POS_LE];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_POS] THEN
      MP_TAC(ISPECL [`\j. (S:mixed_space_point->real)
                            (mixed_space_map (k:A ring) (infinite_adele_map k
                                ((w':num->A) j)))`;
                     `{j:num | j < n}`; `j:num`] LF_SUM_MEMBER) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_SCHWARTZ_SUM_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `2 * n`) THEN
  EXISTS_TAC `(&1 + (K:real)) pow (2 * n) * D` THEN
  X_GEN_TAC `x:(num->real)#(num->complex)` THEN DISCH_TAC THEN
  ABBREV_TAC
   `z = ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
              (real_infinite_places k) (\v. FST (x:(num->real)#(num->complex))
                  j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST
          (x:(num->real)#(num->complex)) j))) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w j))))` THEN
  SUBGOAL_THEN `(z:mixed_space_point) IN ring_carrier
      (mixed_space_ring (k:A ring))`
  ASSUME_TAC THENL [EXPAND_TAC "z" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> abs(FST (x:(num->real)#(num->complex)) j) <=
            K * (S:mixed_space_point->real) z` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `w':num->A`;
                   `FST (x:(num->real)#(num->complex))`; `j:num`]
      LATTICE_POISSON_MIXED_COORD) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LATTICE_POISSON_TRACE_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `&2 * S(mixed_space_map (k:A ring) (infinite_adele_map k
      ((w':num->A) j))) * (S:mixed_space_point->real) z` THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = product {j | j < n}
          (\j. (&1 + abs(FST (x:(num->real)#(num->complex)) j)) pow 2)` THEN
  SUBGOAL_THEN `&0 < (P:real)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `P <= ((&1 + K) * (&1 + (S:mixed_space_point->real) z)) pow (2 * n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
    MP_TAC(ISPECL [`((&1 + K) * (&1 + (S:mixed_space_point ->real) z)) pow 2`;
                   `{j:num | j < n}`] PRODUCT_CONST) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC PRODUCT_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_POW_LE;
      REAL_POW_LE2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_INV; FINITE_NUMSEG_LT; GSYM real_div; REAL_LE_RDIV_EQ]
      THEN
  TRANS_TAC REAL_LE_TRANS `norm((g:mixed_space_point->complex)
    z) * ((&1 + K) * (&1 + (S:mixed_space_point->real) z)) pow
    (2 * n)` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE; REAL_POW_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * b * c = b * c * a`] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure and the Fourier transform in the coordinates of the      *)
(* basis; the two sums over the lattice and over the dual lattice.           *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_MIXED_BASIS_MAPS = prove
 (`!(k:A ring) J (w:num->A) (w':num->A).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
     ==> homeomorphic_maps
          (mixed_shape_topology {j:num | j < extension_degree
              (subfield_generated k {},k) I} ({}:num->bool),
           mixed_space_topology k)
          ((\x. ring_sum (mixed_space_ring (k:A ring)) {j | j <
              extension_degree (subfield_generated k {},k) I}
                 (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                     (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))),
           (\z:mixed_space_point.
      RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I}
        (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
              RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
      RESTRICTION ({}:num->bool) (\j:num. Cx(&0))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[homeomorphic_maps] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LATTICE_POISSON_MIXED_LINCOMB_CONT THEN ASM_SMT_TAC[];
    MATCH_MP_TAC LATTICE_POISSON_MIXED_DUALCOORD_CONT THEN ASM_SMT_TAC[];
    REWRITE_TAC[TOPSPACE_MIXED_SHAPE; mixed_shape_ring; PROD_RING;
                PRODUCT_RING; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ]
                    THEN
    MAP_EVERY X_GEN_TAC [`x1:num->real`; `x2:num->complex`] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM; EXTENSIONAL;
                                NOT_IN_EMPTY]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `j < (n:num)` THEN
      ASM_SIMP_TAC[LATTICE_POISSON_MIXED_COORD];
      ASM_SMT_TAC[]];
    REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                GSYM MIXED_SPACE_RING_SHAPE] THEN
    X_GEN_TAC `z:mixed_space_point` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION]]);;

let LATTICE_POISSON_MIXED_BASIS_SHAPE_HAAR = prove
 (`!(k:A ring) J (w:num->A) (w':num->A)
    (mu:mixed_space_point measure_space).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==> w i
         IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                     /\
     haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
         (mixed_space_topology k) mu
     ==> haar_measure
          (ring_additive_group(mixed_shape_ring {j:num | j < extension_degree
              (subfield_generated k {},k) I} ({}:num->bool)))
          (mixed_shape_topology {j:num | j < extension_degree
              (subfield_generated k {},k) I} ({}:num->bool))
          (pushforward_measure
            (\z:mixed_space_point.
              RESTRICTION {j:num | j < extension_degree (subfield_generated k
                  {},k) I}
                (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                    RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
              RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))
            (ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                (subfield_generated k {},k) I} ({}:num->bool)))
            mu)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "maps") THEN
  ONCE_REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP)] THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`ring_additive_group (mixed_space_ring (k:A ring))`;
      `mixed_space_topology (k:A ring)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
    USE_THEN "maps" (EXISTS_TAC o lhand o rand o concl) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LATTICE_POISSON_MIXED_BASIS_GROUP_ISO THEN
      MAP_EVERY EXISTS_TAC [`J:A->bool`; `w':num->A`] THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[homeomorphic_maps; RING_ADDITIVE_GROUP; TOPSPACE_MIXED_SHAPE]];
    USE_THEN "maps" (ACCEPT_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP o
      ONCE_REWRITE_RULE[HOMEOMORPHIC_MAPS_SYM])]);;

let LATTICE_POISSON_MIXED_HAAR_FACTS = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space).
     haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
         (mixed_space_topology k) mu
     ==> measure_carrier mu = ring_carrier (mixed_space_ring (k:A ring)) /\
         (!s. borel_in (mixed_space_topology k) s ==> s IN measure_sets mu) /\
         group_action (ring_additive_group (mixed_space_ring (k:A ring)))
             (measure_carrier mu) (ring_add (mixed_space_ring (k:A ring))) /\
         (!z. z IN group_carrier(ring_additive_group (mixed_space_ring (k:A
             ring)))
              ==> pushforward_measure (ring_add (mixed_space_ring (k:A ring))
                  z) (measure_carrier mu) mu =
                  mu) /\
         left_invariant_measure (ring_additive_group (mixed_space_ring (k:A
             ring))) mu`,
  ASM_SMT_TAC[haar_measure; radon_measure; left_invariant_measure;
    RING_ADDITIVE_GROUP; GROUP_ACTION_GROUP_TRANSLATION]);;

let LATTICE_POISSON_MIXED_BASIS_FT = prove
  (`!(k:A ring) J (w:num->A) (w':num->A)
     (mu:mixed_space_point measure_space)
     (h:mixed_space_point->complex) (c:num->real)
     (y:mixed_space_point).
      number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
      (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
          ==> w i IN J /\ w' i IN ring_carrier k) /\
      {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
          {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
       c IN (:num->int)} = J /\
      (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
          I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
             ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
      RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
          (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                  (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                      /\
      haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
          (mixed_space_topology k) mu /\
      y = ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
          (subfield_generated (k:A ring) {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. c j),
       RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
           (k:A ring) (infinite_adele_map k (w' j))))
      ==> measure_integral
           (pushforward_measure (\z:mixed_space_point.
               RESTRICTION {j:num | j < extension_degree (subfield_generated
                   (k:A ring) {},k) I}
                 (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                     RESTRICTION (real_infinite_places k) (\v. a),
      RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
          (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
              (infinite_adele_map k ((w':num->A) j))))),
               RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))
             (ring_carrier(mixed_shape_ring {j:num | j < extension_degree
                 (subfield_generated (k:A ring) {},k) I}
                     ({}:num->bool)))
             mu)
           (\x. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
               extension_degree (subfield_generated (k:A ring) {},k) I}
                    (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                        (real_infinite_places k) (\v. FST x j),
       RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
           (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))) *
                cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum {j | j < extension_degree (subfield_generated
                            (k:A ring) {},k) I} (\v. FST x v * c v)))))
                                =
          measure_integral mu
           (\z. cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum (real_infinite_places k) (\v. FST z v * FST y v)
                            +
                           sum (complex_infinite_places k)
                             (\v. &2 * Re(SND z v * SND y v))))) * h z)`,
   REPEAT STRIP_TAC THEN
   ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
   ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
   ASSUME_TAC(CONJUNCT2(SPEC_ALL TOPSPACE_INFINITE_ADELE_MIXED_SPACE))
   THEN
   FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
     MATCH_MP LATTICE_POISSON_MIXED_HAAR_FACTS) THEN
   MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_MAPS) THEN
   ASM_SIMP_TAC[homeomorphic_maps; TOPSPACE_MIXED_SHAPE] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN
               MP_TAC(MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE th))
    STRIP_ASSUME_TAC)) THEN
   ASM_SIMP_TAC[TOPSPACE_MIXED_SHAPE; SUBSET; FORALL_IN_IMAGE] THEN
   DISCH_TAC THEN
   W(MP_TAC o PART_MATCH (lhand o rand o rand) MEASURE_INTEGRAL_PUSHFORWARD o
     lhand o snd) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[];
     DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
   W(fun (asl,w) -> MP_TAC(ISPECL [`mu:mixed_space_point measure_space`;
     rand(lhs w); rand(rand w)] MEASURE_INTEGRAL_EQ_ON)) THEN
   ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
   ASM_SIMP_TAC[o_THM] THEN
   X_GEN_TAC `z:mixed_space_point` THEN DISCH_TAC THEN
   GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
   AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
   ASM_SIMP_TAC[GSYM LATTICE_POISSON_TRACE_MUL; RING_SUM] THEN
   MP_TAC(BETA_RULE(ISPECL
    [`\a:real. (RESTRICTION (real_infinite_places (k:A ring)) (\v:A->real. a),
                RESTRICTION (complex_infinite_places k) (\v:A->real. Cx a))`;
     `real_ring`; `(mixed_space_ring (k:A ring))`; `{j:num | j <
         extension_degree (subfield_generated (k:A ring) {},k) I}`;
     `c:num->real`; `\j:num. mixed_space_map (k:A ring) (infinite_adele_map k
         ((w':num->A) j))`; `z:mixed_space_point`]
    ALGEBRA_TRACE_MUL_LINCOMB)) THEN
   ANTS_TAC THENL
    [ASM_SIMP_TAC[LATTICE_POISSON_EMB_HOM; FINITE_NUMSEG_LT; IN_ELIM_THM;
                  REAL_RING_CLAUSES; IN_UNIV];
     DISCH_THEN SUBST1_TAC] THEN
   ASM_SMT_TAC[REAL_RING_SUM; REAL_RING_CLAUSES; SUM_EQ; RESTRICTION;
     REAL_MUL_SYM]);;

let LATTICE_POISSON_USUMMABLE_ENUM = prove
 (`!(s:A->bool) (f:A->real^N).
     COUNTABLE s /\
     (!E. IMAGE E (:num) = s /\ (!i j. E i = E j ==> i = j)
          ==> real_summable (from 0) (\n. norm(f(E n))))
     ==> family_summable s f`,
  ASM_SMT_TAC[FAMILY_SUMMABLE_FINITE; COUNTABLE_AS_INJECTIVE_IMAGE; INFINITE;
    FAMILY_SUMMABLE_REINDEX; USUMMABLE_REAL_SUMMABLE; FROM_0; o_THM]);;

let LATTICE_POISSON_DUAL_FT_USUMMABLE = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space)
    (g:mixed_space_point->complex)
    (J:A->bool) (t:mixed_space_point).
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
                  (mixed_space_topology k) mu /\
     mixed_schwartz k g /\
     fractional_ideal (ring_of_integers k,k) I J
     ==> family_summable
          {x | x IN ring_carrier k /\
               !y. y IN J
                   ==> ?n. algebra_trace (subfield_generated k {},k) I
                             (ring_mul k x y) = ring_of_int k n}
          (\b. measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v * FST (mixed_space_map (k:A
                                     ring) (infinite_adele_map k (b))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v * SND (mixed_space_map
                                     (k:A ring) (infinite_adele_map k (b)))
                                         v))))) *
                     g x) *
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                         (\v. FST t v * FST (mixed_space_map (k:A ring)
                             (infinite_adele_map k (b))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                             ring) (infinite_adele_map k (b))) v))))) /\
         family_summable
          {x | x IN ring_carrier k /\
               !y. y IN J
                   ==> ?n. algebra_trace (subfield_generated k {},k) I
                             (ring_mul k x y) = ring_of_int k n}
          (\b. measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v * FST (mixed_space_map (k:A
                                     ring) (infinite_adele_map k (b))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v * SND (mixed_space_map
                                     (k:A ring) (infinite_adele_map k (b)))
                                         v))))) *
                     g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC LATTICE_POISSON_USUMMABLE_ENUM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COUNTABLE_SUBSET; COUNTABLE_FIELD_OF_FRACTIONS;
      RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
    ASM_SMT_TAC[MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE];
    ASM_SMT_TAC[COUNTABLE_SUBSET; COUNTABLE_FIELD_OF_FRACTIONS;
      RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS];
    X_GEN_TAC `E:num->A` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; LATTICE_POISSON_NORM_E; REAL_MUL_RID]]);;

let LATTICE_POISSON_PHI_INJ = prove
 (`!(k:A ring) a b.
     number_field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
     mixed_space_map (k:A ring) (infinite_adele_map k (a)) = mixed_space_map
         (k:A ring) (infinite_adele_map k (b))
     ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIXED_SPACE_MAP_INVERSE) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let LATTICE_POISSON_DUAL_REINDEX = prove
 (`!(k:A ring) (n:num) (w:num->A) (w':num->A) (Js:A->bool)
    (h:mixed_space_point->complex).
     number_field k /\ Js SUBSET ring_carrier k /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                     /\
     IMAGE (\b. mixed_space_map (k:A ring) (infinite_adele_map k (b))) Js =
     IMAGE (\x. ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                  (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                      (real_infinite_places k) (\v. FST x j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST x j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
       {x | x IN ring_carrier(mixed_shape_ring {j:num | j < n}
                                               ({}:num->bool)) /\
            (!j. j < n ==> integer(FST x j))}
     ==>
     (family_summable Js
      (\b. h(mixed_space_map (k:A ring) (infinite_adele_map k
         (b)))) <=>
          family_summable (cartesian_product {j:num | j < n} (\v. (:int)))
            (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                     (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))))) /\
         family_sum Js
             (\b. h(mixed_space_map (k:A ring) (infinite_adele_map k
             (b)))) =
         family_sum (cartesian_product {j:num | j < n} (\v. (:int)))
           (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
                    (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                        (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(GEN `c:num->int` (ISPECL
    [`k:A ring`; `n:num`; `w':num->A`; `c:num->int`]
    LATTICE_POISSON_MIXED_Y_PHI)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ps") THEN
  SUBGOAL_THEN
   `Js = IMAGE (\c:num->int. ring_sum k {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) ((w':num->A) i)))
               (cartesian_product {j:num | j < n} (\v. (:int)))`
  (LABEL_TAC "js") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `mixed_space_map (k:A ring) (infinite_adele_map k (b)) IN
          IMAGE (\b:A. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
              Js` MP_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:(num->real)#(num->complex)`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION {j:num | j < n}
                   (\j. int_of_real(FST (x:(num->real)#(num->complex)) j))`
                       THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      MATCH_MP_TAC LATTICE_POISSON_PHI_INJ THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[RING_SUM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION; REAL_OF_INT_OF_REAL];
      DISCH_THEN(X_CHOOSE_THEN `c:num->int`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
          (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
              (real_infinite_places k) (\v. real_of_int((c:num->int) j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int((c:num->int)
          j)))) (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))) IN
        IMAGE (\b:A. mixed_space_map (k:A ring) (infinite_adele_map k (b)))
            Js`
      MP_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC
         `(RESTRICTION {j:num | j < n} (\j. real_of_int((c:num->int) j)),
           RESTRICTION ({}:num->bool) (\j:num. Cx(&0)))` THEN
        ASM_SIMP_TAC[RESTRICTION; mixed_shape_ring; PROD_RING;
          PRODUCT_RING; IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT;
          REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM;
          INTEGER_REAL_OF_INT];
        ALL_TAC] THEN
      ASM_SMT_TAC[IN_IMAGE; LATTICE_POISSON_PHI_INJ; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c1 c2. c1 IN cartesian_product {j:num | j < n} (\v. (:int)) /\
            c2 IN cartesian_product {j:num | j < n} (\v. (:int)) /\
            ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (c1 i)) ((w':num->A) i)) =
            ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_int k (c2 i)) (w' i))
            ==> c1 = c2`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `\a:A. mixed_space_map (k:A ring) (infinite_adele_map
          k (a))`))) THEN
    USE_THEN "ps" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "yeq") THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `!c:num->int.
        algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
            (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring))
            (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
              (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                  (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w' j)))))
            (mixed_space_map (k:A ring) (infinite_adele_map k ((w:num->A)
                i)))) = real_of_int(c i)`
    (LABEL_TAC "co") THENL
     [X_GEN_TAC `c:num->int` THEN
      MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `n:num`; `w':num->A`; `w:num->A`;
                     `\j:num. real_of_int((c:num->int) j)`; `i:num`]
        LATTICE_POISSON_MIXED_COORD)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[];
          MATCH_MP_TAC LATTICE_POISSON_MIXED_DUAL_SWAP THEN ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[]];
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "js" SUBST1_TAC THEN
  USE_THEN "inj" (fun th -> MAP_EVERY (fun l ->
    MP_TAC(MATCH_MP (BETA_RULE(ISPECL
      [`\c:num->int. ring_sum k {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) ((w':num->A) i))`;
       `cartesian_product {j:num | j < n} (\v. (:int))`;
       `\b:A. h(mixed_space_map (k:A ring) (infinite_adele_map k
           (b))):complex`] l)) th))
    [FAMILY_SUM_REINDEX; FAMILY_SUMMABLE_REINDEX]) THEN
  REWRITE_TAC[o_DEF] THEN USE_THEN "ps" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])));;

let LATTICE_POISSON_LATTICE_REINDEX = prove
 (`!(k:A ring) (J:A->bool) (w:num->A) (w':num->A)
    (h:mixed_space_point->complex).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
         ==> w i IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
         {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
         I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
     ==>
     (family_summable J
      (\a. h(mixed_space_map (k:A ring) (infinite_adele_map k
         (a)))) <=>
          family_summable (cartesian_product {j:num | j < extension_degree
              (subfield_generated (k:A ring) {},k) I} (\v. (:int)))
            (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
                extension_degree (subfield_generated (k:A ring) {},k)
                    I}
                     (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))))) /\
         family_sum J
             (\a. h(mixed_space_map (k:A ring) (infinite_adele_map k (a))))
             =
         family_sum (cartesian_product {j:num | j < extension_degree
             (subfield_generated (k:A ring) {},k) I} (\v. (:int)))
           (\c. h(ring_sum (mixed_space_ring (k:A ring)) {j | j <
               extension_degree (subfield_generated (k:A ring) {},k)
                   I}
                    (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                        (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
       ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(SPEC_ALL LATTICE_POISSON_MAP_HOM) THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
      {},k) I`; `w':num->A`; `w:num->A`; `J:A->bool`;
                 `h:mixed_space_point->complex`]
    LATTICE_POISSON_DUAL_REINDEX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[];
      MATCH_MP_TAC LATTICE_POISSON_MIXED_DUAL_SWAP THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[LATTICE_POISSON_MIXED_BASIS_LATTICE; o_DEF]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let LATTICE_POISSON_MIXED_BASIS_SHIFT = prove
 (`!(k:A ring) (n:num) (w:num->A) (s:num->real) (c:num->int).
     number_field k /\ (!i. i < n ==> w i IN ring_carrier k)
     ==> ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
           (\j. ring_mul (mixed_space_ring (k:A ring))
                  (RESTRICTION (real_infinite_places k) (\v. FST(RESTRICTION
                      {j:num | j < n}
                           (\v. s v + real_of_int(c v)),
                         RESTRICTION ({}:num->bool) (\v:num. Cx(&0))) j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST(RESTRICTION {j:num |
          j < n}
                           (\v. s v + real_of_int(c v)),
                         RESTRICTION ({}:num->bool) (\v:num. Cx(&0))) j)))
                  (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) =
         ring_add (mixed_space_ring (k:A ring))
           (ring_sum (mixed_space_ring (k:A ring)) {j | j < n} (\j. ring_mul
               (mixed_space_ring (k:A ring)) (RESTRICTION
                   (real_infinite_places k) (\v. s j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(s j))) (mixed_space_map
          (k:A ring) (infinite_adele_map k (w j)))))
           (ring_sum (mixed_space_ring (k:A ring)) {j | j < n}
              (\j. ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                  (real_infinite_places k) (\v. real_of_int(c j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(c j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_EMB_HOM) THEN
  REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; IN_UNIV; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION;
    RING_ADD_RDISTRIB]);;

let LATTICE_POISSON_MIXED_BASIS_PHASE = prove
 (`!(k:A ring) J (w:num->A) (w':num->A)
    (t:mixed_space_point) (c:num->real).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
         ==> w i IN J /\ w' i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated (k:A ring)
         {},k) I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated (k:A ring) {},k)
         I /\ j < extension_degree (subfield_generated (k:A ring) {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                     /\
     t IN ring_carrier (mixed_space_ring (k:A ring))
     ==> sum (real_infinite_places k)
           (\v. FST t v *
                FST (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                    extension_degree (subfield_generated (k:A ring) {},k) I}
                       (\j. ring_mul (mixed_space_ring (k:A ring))
                           (RESTRICTION (real_infinite_places k) (\v. c j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
          (k:A ring) (infinite_adele_map k (w' j))))) v) +
         sum (complex_infinite_places k)
           (\v. &2 * Re(SND t v *
                        SND (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                            extension_degree (subfield_generated (k:A ring)
                                {},k) I}
                               (\j. ring_mul (mixed_space_ring (k:A ring))
                                   (RESTRICTION (real_infinite_places k) (\v.
                                       c j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(c j))) (mixed_space_map
          (k:A ring) (infinite_adele_map k (w' j))))) v)) =
         sum {j | j < extension_degree (subfield_generated (k:A ring) {},k) I}
           (\v. RESTRICTION {j:num | j < extension_degree (subfield_generated
               (k:A ring) {},k) I}
                  (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                      RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
             (infinite_adele_map k (w' j))))) v * c v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
       ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LATTICE_POISSON_TRACE_MUL; RING_SUM] THEN
  ASSUME_TAC(CONJUNCT2(SPEC_ALL TOPSPACE_INFINITE_ADELE_MIXED_SPACE))
  THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_MAPS) THEN
  ASM_REWRITE_TAC[homeomorphic_maps] THEN
  DISCH_THEN(MP_TAC o SPEC `t:mixed_space_point` o
             CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM th]) THEN
  ASM_SIMP_TAC[LATTICE_POISSON_MIXED_BASIS_PAIRING]);;

(* ------------------------------------------------------------------------- *)
(* A mixed Schwartz function is continuous.                                  *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_SCHWARTZ_CONTINUOUS = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_CONTINUOUS);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for the lattice, with some positive constant.           *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_MIXED_CONSTANT = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space)
    (g:mixed_space_point->complex)
    (J:A->bool) (w:num->A) (w':num->A)
    (t:mixed_space_point).
     number_field k /\
     haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
         (mixed_space_topology k) mu /\
     mixed_schwartz k g /\
     fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==>
         (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                     /\
     t IN ring_carrier (mixed_space_ring (k:A ring))
     ==> ?c. &0 < c /\
             c * measure_real_integral
                  (pushforward_measure
                      (\z:mixed_space_point.
      RESTRICTION
          {j:num | j < extension_degree (subfield_generated k {},k) I}
              (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
              RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
      RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
          (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
              k {},k) I} ({}:num->bool))) mu)
                  (\x. product {j:num | j < extension_degree
                      (subfield_generated k {},k) I}
                         (\v. max (&0) (&1 - abs(FST x v)))) = &1 /\
             family_summable J
                 (\a. g(ring_add (mixed_space_ring (k:A ring)) t
                 (mixed_space_map (k:A ring) (infinite_adele_map k (a))))) /\
             family_sum J (\a. g(ring_add (mixed_space_ring (k:A ring)) t
                 (mixed_space_map (k:A ring) (infinite_adele_map k (a))))) =
             Cx c * family_sum {x | x IN ring_carrier (k:A ring) /\
        !y. y IN J
            ==> ?n. algebra_trace (subfield_generated k {},k) I
                      (ring_mul k x y) = ring_of_int k n} (\b.
                          measure_integral mu
        (\x. cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places (k:A ring))
                         (\v. FST x v * FST (mixed_space_map (k:A ring)
                             (infinite_adele_map k (b))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND x v * SND (mixed_space_map (k:A
                             ring) (infinite_adele_map k (b))) v))))) *
             g x) * cexp(Cx(&2 * pi) * ii *
          Cx(sum (real_infinite_places (k:A ring))
               (\v. FST (t) v * FST (mixed_space_map (k:A ring)
                   (infinite_adele_map k (b))) v) +
             sum (complex_infinite_places k)
               (\v. &2 * Re(SND (t) v * SND (mixed_space_map (k:A ring)
                   (infinite_adele_map k (b))) v)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (subfield_generated k {},k) I ==>
       (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT2(SPEC_ALL TOPSPACE_INFINITE_ADELE_MIXED_SPACE))
  THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_DUAL_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_SCHWARTZ_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_MAPS) THEN
  ASM_REWRITE_TAC[homeomorphic_maps] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> FIRST_ASSUM(ASSUME_TAC o BETA_RULE o
      MATCH_MP (REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) o CONJ th))
   (MP_TAC o SPEC `t:mixed_space_point` o
    CONJUNCT2 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_SHAPE_HAAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < extension_degree (subfield_generated (k:A ring)
      {},k) I}`;
                 `pushforward_measure
                     (\z:mixed_space_point.
      RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I}
        (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
              RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
      RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
          (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
              k {},k) I} ({}:num->bool))) mu`]
    LATTICE_POISSON_SHAPE_CONSTANT_TENT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tent")))) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
      {},k) I`; `w:num->A`; `w':num->A`; `g:mixed_space_point->complex`]
    LATTICE_POISSON_MIXED_BASIS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
  MP_TAC(GEN `kappa:num->int` (ISPECL
     [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
      `mu:mixed_space_point measure_space`; `g:mixed_space_point->complex`;
      `\j:num. real_of_int((kappa:num->int) j)`;
      `ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
          (subfield_generated k {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. real_of_int((kappa:num->int) j)),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(real_of_int((kappa:num->int) j)))) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w' j))))`]
     LATTICE_POISSON_MIXED_BASIS_FT)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `kappa:num->int` (ISPECL
     [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`; `t:mixed_space_point`;
      `\j:num. real_of_int((kappa:num->int) j)`]
     LATTICE_POISSON_MIXED_BASIS_PHASE)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
      {},k) I`; `w:num->A`; `w':num->A`; `{x | x IN ring_carrier (k:A
          ring) /\
        !y. y IN J
            ==> ?n. algebra_trace (subfield_generated k {},k) I
                      (ring_mul k x y) = ring_of_int k n}`;
                 `\z:mixed_space_point. measure_integral
                     mu
        (\x. cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places (k:A ring))
                         (\v. FST x v * FST (z) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND x v * SND (z) v))))) *
             g x)`]
    LATTICE_POISSON_DUAL_REINDEX) THEN
  ASM_SIMP_TAC[SUBSET_RESTRICT; LATTICE_POISSON_DUAL_FT_USUMMABLE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A ring)
      {},k) I`; `w:num->A`; `w':num->A`; `{x | x IN ring_carrier (k:A
          ring) /\
        !y. y IN J
            ==> ?n. algebra_trace (subfield_generated k {},k) I
                      (ring_mul k x y) = ring_of_int k n}`;
                 `\z:mixed_space_point. measure_integral
                     mu
        (\x. cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places (k:A ring))
                         (\v. FST x v * FST (z) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND x v * SND (z) v))))) *
             g x) * cexp(Cx(&2 * pi) * ii *
          Cx(sum (real_infinite_places (k:A ring))
               (\v. FST (t) v * FST (z) v) +
             sum (complex_infinite_places k)
               (\v. &2 * Re(SND (t) v * SND (z) v))))`]
    LATTICE_POISSON_DUAL_REINDEX) THEN
  ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `J:A->bool`; `w:num->A`; `w':num->A`;
                 `\z:mixed_space_point. g(ring_add
                     (mixed_space_ring (k:A ring)) t z):complex`]
    LATTICE_POISSON_LATTICE_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "tent" (MP_TAC o SPECL
   [`\x:(num->real)#(num->complex). g(ring_sum (mixed_space_ring (k:A ring))
       {j | j < extension_degree (subfield_generated k {},k) I} (\j.
           ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
               (real_infinite_places k) (\v. FST (x) j),
      RESTRICTION (complex_infinite_places k) (\v. Cx(FST (x) j)))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w
              j))))):complex`; `C0:real`; `RESTRICTION {j:num | j <
                  extension_degree (subfield_generated k {},k) I} (\j.
                      algebra_trace(real_ring,mixed_space_ring k) (\a.
                          RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) t (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j)))))`]) THEN
  ASM_SIMP_TAC[LATTICE_POISSON_MIXED_BASIS_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* The constant is the inverse of the covolume.                              *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_TENT_ENUM_INFSUM = prove
 (`!(rpl:num->bool) (E:num->num->int) (K0:num->bool) (y:num->real).
     FINITE rpl /\ IMAGE E K0 = cartesian_product rpl (\v:num. (:int)) /\
     (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j)
     ==> real_summable K0
           (\i. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(E i
               v))))) /\
         real_infsum K0
           (\i. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(E i
               v))))) =
         &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN K0 ==> (E:num->num->int) i IN cartesian_product rpl (\v:num.
       (:int))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (E:num->num->int) K0 = cartesian_product rpl (\v:num.
       (:int))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:num->bool`; `y:num->real`] LATTICE_POISSON_TENT_PARTITION)
  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(num->int)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n:num->int. n IN cartesian_product rpl (\v:num. (:int)) /\ ~(n IN P)
         ==> product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(n v)))) =
             &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; SUM_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \i. product rpl
              (\v. max (&0) (&1 - abs(y v - real_of_int((E:num->num->int) i
                  v))))` THEN
  ABBREV_TAC `S = {i | i IN K0 /\ (E:num->num->int) i IN P}` THEN
  SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (E:num->num->int) S = P` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    UNDISCH_TAC `P SUBSET cartesian_product rpl (\v:num. (:int))` THEN
    UNDISCH_TAC `IMAGE (E:num->num->int) K0 = cartesian_product rpl (\v:num.
        (:int))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((f:num->real) real_sums &1) K0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMS_EQ THEN
    EXISTS_TAC `\i. if i IN S then (f:num->real) i else &0` THEN CONJ_TAC
        THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN EXPAND_TAC "f" THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        UNDISCH_TAC `~((i:num) IN S)` THEN EXPAND_TAC "S" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i. if i IN S then (f:num->real) i else &0`;
        `S:num->bool`;
                   `K0:num->bool`] REAL_SERIES_FINITE_SUPPORT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_INTER]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_INTER] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(i:num) IN S` THEN EXPAND_TAC "S" THEN
          SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `S INTER K0 = (S:num->bool)` SUBST1_TAC THENL
     [EXPAND_TAC "S" THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `sum S (f:num->real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum (IMAGE (E:num->num->int) S)
          (\n. product rpl (\v. max (&0) (&1 - abs(y v - real_of_int(n v)))))`
              THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [EXPAND_TAC "S" THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[o_DEF];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[real_summable; REAL_INFSUM_UNIQUE]);;

let LATTICE_POISSON_FD_EXACT_COVER = prove
 (`!(G:B group) (L:B->bool) (m:B measure_space) (D:B->bool).
     left_invariant_measure G m /\ L subgroup_of G /\
     fundamental_domain L (group_mul G) m D
     ==> ?D1. fundamental_domain L (group_mul G) m D1 /\
              (D IN measure_finite m <=> D1 IN measure_finite m) /\
              measure_value m D = measure_value m D1 /\
              !(R:num->B) (K0:num->bool).
                (!z. z IN L ==> ?i. i IN K0 /\ R i = z) /\
                (!i. i IN K0 ==> R i IN L)
                ==> UNIONS {IMAGE (group_mul G (group_inv G (R i))) D1 | i IN
                    K0} =
                    group_carrier G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `L:B->bool`; `m:B measure_space`; `D:B->bool`]
    FUNDAMENTAL_DOMAIN_EXACT_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cov") STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `D1:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `D1:B->bool`; `D:B->bool`;
                 `D1 DIFF D:B->bool`] MEASURE_NULL_DIFF_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; fundamental_domain];
    STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "surj") (LABEL_TAC "inL")) THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; GROUP_MUL; subgroup_of; MEASURE_SETS_SUBSET_CARRIER;
      left_invariant_measure; fundamental_domain];
    DISCH_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `x:B`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "surj" (MP_TAC o SPEC `z:B`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `IMAGE (group_mul G (group_inv G ((R:num->B) i))) D1` THEN
    ASM_SMT_TAC[IN_IMAGE; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
      GROUP_MUL_LID; subgroup_of]]);;

let LATTICE_POISSON_MIXED_TENT_PULLBACK = prove
 (`!(k:A ring) J (w:num->A) (w':num->A)
    (mu:mixed_space_point measure_space).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==>
         (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
                     /\
     haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
         (mixed_space_topology k) mu
     ==> measure_real_integrable mu
           (\z. product {j:num | j < extension_degree (subfield_generated k
               {},k) I}
                  (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j <
                      extension_degree (subfield_generated k {},k) I}
                         (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                             RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))) v)))) /\
         measure_real_integral mu
           (\z. product {j:num | j < extension_degree (subfield_generated k
               {},k) I}
                  (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j <
                      extension_degree (subfield_generated k {},k) I}
                         (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
                             RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))) v)))) =
         measure_real_integral (pushforward_measure
             (\z:mixed_space_point.
      RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I}
        (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
              RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
             (infinite_adele_map k ((w':num->A) j))))),
      RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
          (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
              k {},k) I} ({}:num->bool))) mu)
           (\x. product {j:num | j < extension_degree (subfield_generated k
               {},k) I} (\v. max (&0) (&1 - abs(FST x v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_SHAPE_HAAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`\x:(num->real)#(num->complex). Cx(&1)`; `\v:num. &0:int`] o
    MATCH_MP (REWRITE_RULE[TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
      LATTICE_POISSON_TENTN_INT)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
                  IN_UNIV] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LATTICE_POISSON_CX_REAL_INTEGRABLE) THEN
  W(MP_TAC o PART_MATCH (lhand o rand o rand)
    MEASURE_REAL_INTEGRAL_PUSHFORWARD o rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LATTICE_POISSON_MIXED_HAAR_FACTS] THEN
    MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_BASIS_MAPS) THEN
    ASM_SMT_TAC[homeomorphic_maps; continuous_map; TOPSPACE_MIXED_SHAPE;
      MIXED_SPACE_TOPOLOGY_SHAPE; MIXED_SPACE_RING_SHAPE];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN ASM_SMT_TAC[]);;

let LATTICE_POISSON_ZINT_COUNTABLE = prove
 (`!n:num. COUNTABLE (cartesian_product {j:num | j < n} (\v:num. (:int)))`,
  GEN_TAC THEN REWRITE_TAC[COUNTABLE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
  REWRITE_TAC[INT_COUNTABLE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{j:num | j < n}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let LATTICE_POISSON_MIXED_LATTICE_ENUM = prove
 (`!(k:A ring) (J:A->bool) (w:num->A) (w':num->A).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
     (!i. i < extension_degree (subfield_generated k {},k) I ==>
         (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
     {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
         I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
      c IN (:num->int)} = J /\
     (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
         extension_degree (subfield_generated k {},k) I
            ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
             (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                 (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
     ==> ?(E:num->num->int) (K0:num->bool).
           IMAGE E K0 = cartesian_product {j:num | j < extension_degree
               (subfield_generated k {},k) I} (\v:num. (:int)) /\
           (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j) /\
           (!i. i IN K0 ==> ring_sum (mixed_space_ring (k:A ring)) {j | j <
               extension_degree (subfield_generated k {},k) I} (\j.
                   ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                       (real_infinite_places k) (\v. real_of_int(E i j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) IN IMAGE
              (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J)
                  /\
           (!z. z IN IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map
               k (a))) J ==> ?!i. i IN K0 /\ ring_sum (mixed_space_ring (k:A
                   ring)) {j | j < extension_degree (subfield_generated k
                       {},k) I} (\j. ring_mul (mixed_space_ring (k:A
                           ring)) (RESTRICTION (real_infinite_places k) (\v.
                               real_of_int(E i j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))) = z) /\
           (!i x j. i IN K0 /\ x IN ring_carrier (mixed_space_ring (k:A ring))
               /\ j < extension_degree (subfield_generated k {},k) I
                    ==> algebra_trace(real_ring,mixed_space_ring k) (\a.
                        RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
             (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                 (mixed_space_ring (k:A ring)) {j | j < extension_degree
                     (subfield_generated k {},k) I} (\j. ring_mul
                         (mixed_space_ring (k:A ring)) (RESTRICTION
                             (real_infinite_places k) (\v. real_of_int(E i
                                 j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) x)
                                  (mixed_space_map (k:A ring)
                                      (infinite_adele_map k (w' j)))) =
                        algebra_trace(real_ring,mixed_space_ring k) (\a.
                            RESTRICTION (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) x (mixed_space_map (k:A ring)
             (infinite_adele_map k (w' j)))) - real_of_int(E i j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (subfield_generated (k:A ring) {},k) I
       ==> (w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < extension_degree (subfield_generated (k:A ring)
      {},k) I ==> (w:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(ISPEC `k:A ring` LATTICE_POISSON_MAP_IN_CARRIER) THEN
  MP_TAC(GENL [`c:num->int`; `j:num`] (BETA_RULE(ISPECL
    [`k:A ring`; `extension_degree (subfield_generated (k:A ring) {},k) I`;
     `w:num->A`; `w':num->A`; `\j:num. real_of_int((c:num->int) j)`; `j:num`]
    LATTICE_POISSON_MIXED_COORD))) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "co") THEN
  MP_TAC(ISPEC `cartesian_product {j:num | j < extension_degree
      (subfield_generated (k:A ring) {},k) I} (\v:num. (:int))`
    COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
  REWRITE_TAC[LATTICE_POISSON_ZINT_COUNTABLE] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num->num->int`
    (X_CHOOSE_THEN `K0:num->bool` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`E:num->num->int`; `K0:num->bool`] THEN
  SUBGOAL_THEN
   `!i1 i2. i1 IN K0 /\ i2 IN K0 /\ ring_sum (mixed_space_ring (k:A ring)) {j
       | j < extension_degree (subfield_generated k {},k) I} (\j.
           ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
               (real_infinite_places k) (\v. real_of_int((E:num->num->int) i1
                   j)),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(real_of_int((E:num->num->int) i1 j)))) (mixed_space_map (k:A
              ring) (infinite_adele_map k (w j)))) = ring_sum
                  (mixed_space_ring (k:A ring)) {j | j < extension_degree
                      (subfield_generated k {},k) I} (\j. ring_mul
                          (mixed_space_ring (k:A ring)) (RESTRICTION
                              (real_infinite_places k) (\v. real_of_int(E i2
                                  j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i2 j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j))))
            ==> i1 = i2`
  (LABEL_TAC "yinj") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < extension_degree (subfield_generated (k:A ring) {},k) I` THENL
     [USE_THEN "co" (MP_TAC o SPECL [`(E:num->num->int) i1`; `j:num`]) THEN
      USE_THEN "co" (MP_TAC o SPECL [`(E:num->num->int) i2`; `j:num`]) THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `(E:num->num->int) i1 IN cartesian_product {j:num | j <
           extension_degree (subfield_generated (k:A ring) {},k) I}
               (\v:num. (:int)) /\
        E i2 IN cartesian_product {j:num | j < extension_degree
            (subfield_generated (k:A ring) {},k) I} (\v:num. (:int))`
      MP_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE];
        ALL_TAC] THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) LATTICE_POISSON_MIXED_Y_PHI o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (let tm = `J:A->bool` in fun th ->
      try rhs(concl th) = tm with Failure _ -> false)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_sum k {p | p < extension_degree (subfield_generated (k:A
        ring) {},k) I}
                  (\p. ring_mul k (ring_of_int k ((E:num->num->int) i p))
                                ((w:num->A) p))` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `(E:num->num->int) i` THEN REWRITE_TAC[];
    X_GEN_TAC `z:mixed_space_point` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (let tm = `J:A->bool` in fun th ->
      try rhs(concl th) = tm with Failure _ -> false)) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `c:num->int` SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `extension_degree (subfield_generated (k:A
        ring) {},k) I`; `w:num->A`; `c:num->int`]
      LATTICE_POISSON_MIXED_Y_PHI) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION {j:num | j < extension_degree (subfield_generated (k:A ring)
         {},k) I} (c:num->int) IN IMAGE (E:num->num->int) K0`
    MP_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:num`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `mixed_space_map (k:A ring) (infinite_adele_map k
        ((w':num->A) j)) IN ring_carrier (mixed_space_ring (k:A ring))`
            ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL_LNEG; ALGEBRA_TRACE_ADD; ALGEBRA_TRACE_NEG;
      LATTICE_POISSON_EMB_HOM; RING_NEG; RING_MUL; RING_SUM;
      ASSUME `(x:mixed_space_point) IN ring_carrier
      (mixed_space_ring (k:A ring))`; ASSUME `mixed_space_map (k:A ring)
      (infinite_adele_map k ((w':num->A) j)) IN ring_carrier (mixed_space_ring (k:A
      ring))`; REAL_RING_CLAUSES] THEN
    ASM_SMT_TAC[]]);;

let LATTICE_POISSON_RESTRICT_ONE_INTEGRAL = prove
 (`!(m:A measure_space) (s:A->bool) (g:A->real).
     s IN measure_sets m /\ (!x. x IN s ==> g x = &1) /\
     measure_real_integrable (restrict_measure m s) g
     ==> s IN measure_finite m /\
         measure_real_integral (restrict_measure m s) g = measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`;
    `\x:A. if x IN s then (g:A->real) x else &0`;
    `\x:A. if x IN s then &1 else (&0:real)`] MEASURE_REAL_INTEGRAL_EQ_ON))
        THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m (\x:A. if x IN s then &1 else &0)`
  MP_TAC THENL [ASM_MESON_TAC[MEASURE_REAL_INTEGRAL_RESTRICT]; ALL_TAC] THEN
  REWRITE_TAC[measure_real_integrable] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2` o CONJUNCT1 o CONJUNCT2) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ &1 / &2 < abs(if x IN s then &1 else &0)}
       = s`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST; REAL_MUL_LID;
    MEASURE_REAL_INTEGRAL_RESTRICT]);;

let LATTICE_POISSON_MIXED_TENT_TRANSLATES = prove
 (`!(k:A ring) (w:num->A) (w':num->A) (E:num->num->int) (K0:num->bool)
    (x:mixed_space_point).
     IMAGE E K0 = cartesian_product {j:num | j < extension_degree
         (subfield_generated k {},k) I} (\v:num. (:int)) /\
     (!i j. i IN K0 /\ j IN K0 /\ E i = E j ==> i = j) /\
     (!i x j. i IN K0 /\ x IN ring_carrier (mixed_space_ring (k:A ring)) /\ j
         < extension_degree (subfield_generated k {},k) I
              ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                  (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
             (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                 (mixed_space_ring (k:A ring)) {j | j < extension_degree
                     (subfield_generated k {},k) I} (\j. ring_mul
                         (mixed_space_ring (k:A ring)) (RESTRICTION
                             (real_infinite_places k) (\v. real_of_int(E i
                                 j)),
      RESTRICTION (complex_infinite_places k) (\v. Cx(real_of_int(E i j))))
          (mixed_space_map (k:A ring) (infinite_adele_map k (w j)))))) x)
                            (mixed_space_map (k:A ring) (infinite_adele_map k
                                (w' j)))) =
                  algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                      (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) x (mixed_space_map (k:A ring)
             (infinite_adele_map k (w' j)))) - real_of_int(E i j)) /\
     x IN ring_carrier (mixed_space_ring (k:A ring))
     ==> real_summable K0 (\i. product {j:num | j < extension_degree
         (subfield_generated (k:A ring) {},k) I}
        (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
            (subfield_generated (k:A ring) {},k) I}
           (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
               (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
             (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                 (mixed_space_ring (k:A ring)) {j | j < extension_degree
                     (subfield_generated k {},k) I} (\j. ring_mul
                         (mixed_space_ring (k:A ring)) (RESTRICTION
                             (real_infinite_places k) (\v.
                                 real_of_int((E:num->num->int) i j)),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w j))))))
                  (x:mixed_space_point))
                           (mixed_space_map (k:A ring) (infinite_adele_map k
                               ((w':num->A) j))))) v)))) /\
         real_infsum K0 (\i. product {j:num | j < extension_degree
             (subfield_generated (k:A ring) {},k) I}
        (\v. max (&0) (&1 - abs(RESTRICTION {j:num | j < extension_degree
            (subfield_generated (k:A ring) {},k) I}
           (\j. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
               (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring)) (ring_add (mixed_space_ring (k:A ring))
             (ring_neg (mixed_space_ring (k:A ring)) (ring_sum
                 (mixed_space_ring (k:A ring)) {j | j < extension_degree
                     (subfield_generated k {},k) I} (\j. ring_mul
                         (mixed_space_ring (k:A ring)) (RESTRICTION
                             (real_infinite_places k) (\v.
                                 real_of_int((E:num->num->int) i j)),
      RESTRICTION (complex_infinite_places k) (\v.
          Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w j))))))
                  (x:mixed_space_point))
                           (mixed_space_map (k:A ring) (infinite_adele_map k
                               ((w':num->A) j))))) v)))) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "tr") ASSUME_TAC))) THEN
  MP_TAC(BETA_RULE(ISPECL [`{j:num | j < extension_degree (subfield_generated
      (k:A ring) {},k) I}`; `E:num->num->int`; `K0:num->bool`;
     `\v:num. algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
         (real_infinite_places k) (\v. a),
     RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
         (mixed_space_ring (k:A ring))
             (x:mixed_space_point) (mixed_space_map (k:A
                 ring) (infinite_adele_map k ((w':num->A) v))))`]
     LATTICE_POISSON_TENT_ENUM_INFSUM)) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC(MESON[REAL_SUMMABLE_EQ; REAL_INFSUM_EQ]
   `(!i. i IN s ==> f i = g i)
    ==> real_summable s f /\ real_infsum s f = a
        ==> real_summable s g /\ real_infsum s g = a`) THEN
  ASM_SMT_TAC[PRODUCT_EQ; RESTRICTION]);;

let LATTICE_POISSON_MIXED_IDEAL_SUBGROUP = prove
 (`!(k:A ring) (J:A->bool).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J
     ==> IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J
         subgroup_of ring_additive_group (mixed_space_ring (k:A ring))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a))) J =
    IMAGE (mixed_space_map k o infinite_adele_map (k:A ring)) J`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `ring_additive_group(k:A ring)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_HOMOMORPHISM_COMPOSE;
      RING_HOMOMORPHISM_INFINITE_ADELE_MAP; RING_HOMOMORPHISM_MIXED_SPACE_MAP];
    ASM_SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP; FRACTIONAL_IDEAL_IMP_SUBSET;
      IN_FRACTIONAL_IDEAL_0; IN_FRACTIONAL_IDEAL_NEG; IN_FRACTIONAL_IDEAL_ADD]]);;

let LATTICE_POISSON_RING_NEG_ADD_SING = prove
 (`!(r:A ring) y z.
     y IN ring_carrier r /\ z IN ring_carrier r
     ==> (ring_add r (ring_neg r y) z IN {ring_0 r} <=> y = z)`,
  ASM_SMT_TAC[ring_sub; RING_ADD_SYM; RING_NEG; RING_SUB_EQ_0]);;

let LATTICE_POISSON_MIXED_COVOLUME = prove
  (`!(k:A ring) (mu:mixed_space_point measure_space)
      (J:A->bool) (D:mixed_space_point->bool) (w:num->A)
          (w':num->A).
      number_field k /\
      haar_measure (ring_additive_group(mixed_space_ring k))
                   (mixed_space_topology k) mu /\
      fractional_ideal (ring_of_integers k,k) I J /\
      fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
          (infinite_adele_map k (a))) J) (ring_add(mixed_space_ring k)) mu D /\
      (!i. i < extension_degree (subfield_generated k {},k) I ==>
          (w:num->A) i IN J /\ (w':num->A) i IN ring_carrier k) /\
      {ring_sum k {i | i < extension_degree (subfield_generated k {},k)
          I} (\i. ring_mul k (ring_of_int k (c i)) (w i)) |
       c IN (:num->int)} = J /\
      (!i j. i < extension_degree (subfield_generated k {},k) I /\ j <
          extension_degree (subfield_generated k {},k) I
             ==> algebra_trace(real_ring,mixed_space_ring k) (\a. RESTRICTION
                 (real_infinite_places k) (\v. a),
      RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
          (mixed_space_ring (k:A ring)) (mixed_space_map (k:A ring)
              (infinite_adele_map k (w i))) (mixed_space_map (k:A ring)
                  (infinite_adele_map k (w' j)))) = if i = j then &1 else &0)
      ==> measure_value mu D =
          measure_real_integral (pushforward_measure
              (\z:mixed_space_point.
       RESTRICTION {j:num | j < extension_degree (subfield_generated k {},k) I}
         (\j. algebra_trace(real_ring,mixed_space_ring k) (\a.
               RESTRICTION (real_infinite_places k) (\v. a),
      RESTRICTION (complex_infinite_places k) (\v. Cx a)) (ring_mul
          (mixed_space_ring (k:A ring)) z (mixed_space_map (k:A ring)
              (infinite_adele_map k ((w':num->A) j))))),
       RESTRICTION ({}:num->bool) (\j:num. Cx(&0))) (ring_carrier
           (mixed_shape_ring {j:num | j < extension_degree (subfield_generated
               k {},k) I} ({}:num->bool))) mu)
            (\x. product {j:num | j < extension_degree (subfield_generated k
                {},k) I} (\v. max (&0) (&1 - abs(FST x v))))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "car") STRIP_ASSUME_TAC o
     REWRITE_RULE[RING_ADDITIVE_GROUP] o
     MATCH_MP LATTICE_POISSON_MIXED_HAAR_FACTS) THEN
   MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_IDEAL_SUBGROUP) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sub") THEN
   USE_THEN "sub" (LABEL_TAC "Lc" o REWRITE_RULE[RING_ADDITIVE_GROUP] o
     MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
   MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_TENT_PULLBACK) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th -> MP_TAC th THEN
     ABBREV_TAC(mk_eq(`uu:mixed_space_point->real`,
         rand(concl(CONJUNCT1 th))))) THEN
   DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uint") (SUBST1_TAC o SYM)) THEN
   MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_LATTICE_ENUM) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `E:num->num->int` (X_CHOOSE_THEN `K0:num->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "im") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
       (CONJUNCTS_THEN2 (LABEL_TAC "inL") (CONJUNCTS_THEN2 (LABEL_TAC "uniq")
         (LABEL_TAC "tr"))))))) THEN
   MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring(k:A ring))`; `IMAGE
       (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a)))
           (J:A->bool)`; `mu:mixed_space_point measure_space`;
                      `D:mixed_space_point->bool`]
                          LATTICE_POISSON_FD_EXACT_COVER) THEN
   ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
   DISCH_THEN(X_CHOOSE_THEN `D1:mixed_space_point->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC
       (MP_TAC o SPECL [`\i. ring_sum (mixed_space_ring (k:A ring)) {j | j <
           extension_degree (subfield_generated k {},k) I} (\j.
               ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                   (real_infinite_places k) (\v. real_of_int((E:num->num->int)
                       i j)),
       RESTRICTION (complex_infinite_places k) (\v.
           Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j))))`; `K0:num->bool`]))))) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[];
     DISCH_THEN(LABEL_TAC "cov" o BETA_RULE)] THEN
   SUBGOAL_THEN `(D1:mixed_space_point->bool) IN
       measure_sets mu` ASSUME_TAC THENL
    [ASM_SMT_TAC[fundamental_domain];
     ALL_TAC] THEN
   SUBGOAL_THEN `(D1:mixed_space_point->bool) SUBSET
       ring_carrier (mixed_space_ring (k:A ring))` (LABEL_TAC "d1c") THENL
    [USE_THEN "car" (SUBST1_TAC o SYM) THEN
     ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `measure_real_integrable (restrict_measure mu (ring_carrier
        (mixed_space_ring (k:A ring))))
       (uu:mixed_space_point->real) /\
     measure_real_integral (restrict_measure mu (ring_carrier (mixed_space_ring
         (k:A ring)))) uu =
     measure_real_integral mu uu`
   STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; MEASURE_SETS_CARRIER;
      MEASURE_REAL_INTEGRAL_EQ_ON];
     ALL_TAC] THEN
   SUBGOAL_THEN `{ring_0 (mixed_space_ring (k:A ring))} subgroup_of
       ring_additive_group (mixed_space_ring (k:A ring))` ASSUME_TAC THENL
    [ASM_SMT_TAC[subgroup_of; RING_ADDITIVE_GROUP; RING_NEG_0; RING_ADD_LZERO];
     ALL_TAC] THEN
   SUBGOAL_THEN `{ring_0 (mixed_space_ring (k:A ring))} SUBSET IMAGE (\a.
       mixed_space_map (k:A ring) (infinite_adele_map k (a))) (J:A->bool)`
           ASSUME_TAC THENL
    [USE_THEN "sub" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
     REWRITE_TAC[RING_ADDITIVE_GROUP; SING_SUBSET];
     ALL_TAC] THEN
   SUBGOAL_THEN `COUNTABLE (IMAGE (\a. mixed_space_map (k:A ring)
       (infinite_adele_map k (a))) (J:A->bool))` ASSUME_TAC THENL
    [MATCH_MP_TAC COUNTABLE_SUBSET THEN
     EXISTS_TAC `IMAGE (\i. ring_sum (mixed_space_ring (k:A ring)) {j | j <
         extension_degree (subfield_generated k {},k) I} (\j. ring_mul
             (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                 k) (\v. real_of_int((E:num->num->int) i j)),
       RESTRICTION (complex_infinite_places k) (\v.
           Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j))))) K0` THEN CONJ_TAC THENL
      [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
       EXISTS_TAC `(:num)` THEN REWRITE_TAC[NUM_COUNTABLE; SUBSET_UNIV];
       ASM_SMT_TAC[IN_IMAGE]];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!z:mixed_space_point. z IN IMAGE (\a. mixed_space_map
        (k:A ring) (infinite_adele_map k (a))) (J:A->bool)
            ==> ?!i. i IN K0 /\
                     ring_add (mixed_space_ring (k:A ring)) (ring_neg
                         (mixed_space_ring (k:A ring)) (ring_sum
                             (mixed_space_ring (k:A ring)) {j | j <
                                 extension_degree (subfield_generated k {},k) I}
                                   (\j. ring_mul (mixed_space_ring
                                         (k:A ring)) (RESTRICTION
                                             (real_infinite_places k) (\v.
                                                 real_of_int((E:num->num->int)
                                                     i j)),
       RESTRICTION (complex_infinite_places k) (\v.
           Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j)))))) z IN
                     {ring_0 (mixed_space_ring (k:A ring))}`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[LATTICE_POISSON_RING_NEG_ADD_SING];
     ALL_TAC] THEN
   MP_TAC(BETA_RULE(ISPECL
     [`ring_additive_group(mixed_space_ring(k:A ring))`;
      `ring_add(mixed_space_ring(k:A ring))`;
          `mu:mixed_space_point measure_space`; `IMAGE
              (\a. mixed_space_map (k:A ring) (infinite_adele_map k (a)))
                  (J:A->bool)`;
      `{ring_0(mixed_space_ring(k:A ring))}`;
          `D1:mixed_space_point->bool`; `K0:num->bool`;
      `\i. ring_sum (mixed_space_ring (k:A ring)) {j | j < extension_degree
          (subfield_generated k {},k) I} (\j. ring_mul
              (mixed_space_ring (k:A ring)) (RESTRICTION (real_infinite_places
                  k) (\v. real_of_int((E:num->num->int) i j)),
       RESTRICTION (complex_infinite_places k) (\v.
           Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j))))`]
     FUNDAMENTAL_DOMAIN_SETLINTEGRAL_IUNION_INV_SMUL_EQ_AND_SETINTEGRAL_EQ))
         THEN
   REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPEC `uu:mixed_space_point->real` o
       CONJUNCT1) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [USE_THEN "uint" (ACCEPT_TAC o CONJUNCT1 o
         REWRITE_RULE[measure_real_integrable]);
       EXPAND_TAC "uu" THEN ASM_SIMP_TAC[PRODUCT_POS_LE; FINITE_NUMSEG_LT;
         REAL_LE_MAX; REAL_LE_REFL]];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`mu:mixed_space_point measure_space`;
       `D1:mixed_space_point->bool`;
           `\x:mixed_space_point. real_infsum K0 (\i.
               (uu:mixed_space_point->real)
         (ring_add (mixed_space_ring (k:A ring)) (ring_neg (mixed_space_ring
             (k:A ring)) (ring_sum (mixed_space_ring (k:A ring)) {j | j <
                 extension_degree (subfield_generated k {},k) I} (\j.
                     ring_mul (mixed_space_ring (k:A ring)) (RESTRICTION
                         (real_infinite_places k) (\v.
                             real_of_int((E:num->num->int) i j)),
       RESTRICTION (complex_infinite_places k) (\v.
           Cx(real_of_int((E:num->num->int) i j)))) (mixed_space_map (k:A ring)
               (infinite_adele_map k (w j)))))) x))`]
                   LATTICE_POISSON_RESTRICT_ONE_INTEGRAL) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:mixed_space_point` THEN DISCH_TAC THEN
     EXPAND_TAC "uu" THEN
     MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_TENT_TRANSLATES) THEN
     ASM_SMT_TAC[];
     STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A fractional ideal has a Z-basis with a trace-dual basis.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_POISSON_FRAC_IDEAL_BASIS = prove
 (`!(k:A ring) J.
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J
     ==> ?d v v'.
           d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
           free_basis (subfield_generated k {},k) I
             (extension_degree (subfield_generated k {},k) I) v /\
           (!i. i < extension_degree (subfield_generated k {},k) I
                ==> v i IN ring_carrier k /\ v' i IN ring_carrier k) /\
           {ring_sum k
              {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (v i)) | c IN (:num->int)}
                  =
           IMAGE (ring_mul k d) J /\
           (!i j. i < extension_degree (subfield_generated k {},k) I
               /\
                  j < extension_degree (subfield_generated k {},k) I
                  ==> algebra_trace (subfield_generated k {},k) I
                        (ring_mul k (v i) (v' j)) =
                      if i = j then ring_1 k else ring_0 k)`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM; IMAGE_I] o
    GEN_REWRITE_RULE I [fractional_ideal]) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I`) THEN
  (SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0 (k:A ring)`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBRING; SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(CONJUNCT1 RING_OF_INTEGERS_SUBRING) THEN
  DISCH_THEN(MP_TAC o SPEC `k:A ring`) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `ring_carrier(ring_of_integers k) subring_of (k:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS_SUBRING]; ALL_TAC] THEN
  ABBREV_TAC `S = ring_carrier(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `ring_of_integers (k:A ring) = subring_generated k S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_OF_INTEGERS_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN J ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN S ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg k (ring_1 k):A IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (IMAGE (ring_mul k (d:A)) J)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      EXISTS_TAC `ring_0 k:A` THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      ASM_SMT_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_MUL_RNEG];
      ASM_SMT_TAC[RING_ADD_LDISTRIB];
      ASM_SMT_TAC[RING_MUL_AC]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(IMAGE (ring_mul k (d:A)) J = {ring_0 k})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(J = {ring_0 (k:A ring)})` THEN
    REWRITE_TAC[EXTENSION; IN_SING; IN_IMAGE;
                NOT_FORALL_THM] THEN
    ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `IMAGE (ring_mul k (d:A)) J`]
    NUMBER_FIELD_IDEAL_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN IMAGE (ring_mul k d) J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `IMAGE (ring_mul k (d:A)) J`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `\m:num. if m = i then &1 else &0:int` THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {m | m < n} (\m. if m = i then (v:num->A) i else ring_0 k)`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
      ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
        RING_MUL_LZERO]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_unit (subfield_generated k {})
      (basis_discriminant (subfield_generated k {},k) I n
         (v:num->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `IMAGE (ring_mul k (d:A)) J`; `n:num`;
                   `v:num->A`]
      NUMBER_FIELD_IDEAL_INTEGRAL_BASIS_DISCRIMINANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
      RING_OF_INT_IN_SUBFIELD_GENERATED; SUBFIELD_GENERATED; RING_OF_INT_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`;
                INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ;
                ARITH_EQ; DE_MORGAN_THM] THEN
    ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO; IDEAL_NORM_POS;
      RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `n:num`; `v:num->A`]
    ALGEBRA_TRACE_DUAL_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':num->A`
    (STRIP_ASSUME_TAC o REWRITE_RULE[SUBFIELD_GENERATED])) THEN
  MAP_EVERY EXISTS_TAC [`d:A`; `v:num->A`; `v':num->A`] THEN
  ASM_SIMP_TAC[]));;

let LATTICE_POISSON_IDEAL_ZBASIS = prove
 (`!(k:A ring) J.
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J
     ==> ?w w'.
           (!i. i < extension_degree (subfield_generated k {},k) I
                ==> w i IN J /\ w' i IN ring_carrier k) /\
           {ring_sum k
              {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (w i)) | c IN (:num->int)}
                  =
           J /\
           (!i j. i < extension_degree (subfield_generated k {},k) I
               /\
                  j < extension_degree (subfield_generated k {},k) I
                  ==> algebra_trace (subfield_generated k {},k) I
                        (ring_mul k (w i) (w' j)) =
                      if i = j then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LATTICE_POISSON_FRAC_IDEAL_BASIS) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `v:num->A`
    (X_CHOOSE_THEN `v':num->A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONAL_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k d:A IN ring_carrier k /\
                ring_mul k (ring_inv k d) d = ring_1 k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (v:num->A) i IN IMAGE (ring_mul k d) J`
  (LABEL_TAC "vi") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `IMAGE (ring_mul k (d:A)) J`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    EXISTS_TAC `\m:num. if m = i then &1 else &0:int` THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {m | m < n} (\m. if m = i then (v:num->A) i else ring_0 k)`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
      ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_1; RING_OF_INT_0;
        RING_MUL_LID; RING_MUL_LZERO]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\i. ring_mul k (ring_inv k d) ((v:num->A) i)`;
                        `\i. ring_mul k d ((v':num->A) i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_MUL_ASSOC; RING_MUL_LID; RING_MUL];
    TRANS_TAC EQ_TRANS
     `IMAGE (ring_mul k (ring_inv k d))
        {ring_sum k {i | i < n}
           (\i. ring_mul k (ring_of_int k (c i)) ((v:num->A) i)) |
         c IN (:num->int)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
      `(!x:num->int. (f:(num->int)->A) x = g x) ==> IMAGE f s = IMAGE g s`)
          THEN
      X_GEN_TAC `c:num->int` THEN ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT;
        IN_ELIM_THM; RING_MUL; RING_OF_INT] THEN
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_ASSOC; RING_OF_INT;
        RING_MUL_SYM];
      ASM_REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->A) x = x) ==> IMAGE f s = s`) THEN
      ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_LID]];
    ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL; RING_MUL_SYM; RING_MUL_RID]]);;

let LATTICE_POISSON_MIXED_DUAL_DELTA = prove
 (`!(k:A ring) J.
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J
     ==> ?w w'.
           (!i. i < extension_degree (subfield_generated k {},k) I
                ==> w i IN J /\ w' i IN ring_carrier k) /\
           {ring_sum k
              {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (w i)) | c IN (:num->int)}
                  =
           J /\
           (!i j. i < extension_degree (subfield_generated k {},k) I
               /\
                  j < extension_degree (subfield_generated k {},k) I
                  ==> algebra_trace(real_ring,mixed_space_ring k)
                        (\a. RESTRICTION (real_infinite_places k) (\v. a),
                             RESTRICTION (complex_infinite_places k)
                                         (\v. Cx a))
                        (ring_mul (mixed_space_ring k)
                          (mixed_space_map k (infinite_adele_map k (w i)))
                          (mixed_space_map k (infinite_adele_map k (w' j)))) =
                      if i = j then &1 else &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LATTICE_POISSON_IDEAL_ZBASIS) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[LATTICE_POISSON_MAP_HOM;
    ring_homomorphism; o_THM; FRACTIONAL_IDEAL_IMP_SUBSET;
      LATTICE_POISSON_MIXED_TRACE_INT; RING_MUL; RING_OF_INT_1; RING_OF_INT_0]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for the lattice of a fractional ideal.                  *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_LATTICE_POISSON = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space)
    (g:mixed_space_point->complex)
    (J:A->bool) (D:mixed_space_point->bool)
    (t:mixed_space_point).
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
                  (mixed_space_topology k) mu /\
     mixed_schwartz k g /\
     fractional_ideal (ring_of_integers k,k) I J /\
     fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
         (infinite_adele_map k (a))) J) (ring_add(mixed_space_ring k))
                        mu D /\
     t IN ring_carrier(mixed_space_ring k)
     ==> &0 < measure_value mu D /\
         family_summable J
             (\a. g(ring_add (mixed_space_ring k) t (mixed_space_map
             (k:A ring) (infinite_adele_map k (a))))) /\
         family_summable
          {x | x IN ring_carrier k /\
               !y. y IN J
                   ==> ?n. algebra_trace (subfield_generated k {},k) I
                             (ring_mul k x y) = ring_of_int k n}
          (\b. measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v * FST (mixed_space_map (k:A
                                     ring) (infinite_adele_map k (b))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v * SND (mixed_space_map
                                     (k:A ring) (infinite_adele_map k (b)))
                                         v))))) *
                     g x) *
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                         (\v. FST t v * FST (mixed_space_map (k:A ring)
                             (infinite_adele_map k (b))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                             ring) (infinite_adele_map k (b))) v))))) /\
         family_sum J
             (\a. g(ring_add (mixed_space_ring k) t (mixed_space_map (k:A
             ring) (infinite_adele_map k (a))))) =
         Cx(inv(measure_value mu D)) *
         family_sum
          {x | x IN ring_carrier k /\
               !y. y IN J
                   ==> ?n. algebra_trace (subfield_generated k {},k) I
                             (ring_mul k x y) = ring_of_int k n}
          (\b. measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v * FST (mixed_space_map (k:A
                                     ring) (infinite_adele_map k (b))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v * SND (mixed_space_map
                                     (k:A ring) (infinite_adele_map k (b)))
                                         v))))) *
                     g x) *
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                         (\v. FST t v * FST (mixed_space_map (k:A ring)
                             (infinite_adele_map k (b))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND t v * SND (mixed_space_map (k:A
                             ring) (infinite_adele_map k (b))) v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_DUAL_DELTA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A` (X_CHOOSE_THEN `w':num->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_CONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL LATTICE_POISSON_MIXED_COVOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `measure_value mu
      (D:mixed_space_point->bool) = inv c` SUBST1_TAC
          THENL
   [MATCH_MP_TAC(REAL_FIELD `!c x. &0 < c /\ c * x = &1 ==> x = inv c`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_INV_INV; REAL_LT_INV_EQ; LATTICE_POISSON_DUAL_FT_USUMMABLE]);;
