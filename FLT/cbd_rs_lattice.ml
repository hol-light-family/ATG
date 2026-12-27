(* ========================================================================= *)
(* Lattice sums of Gaussian majorants uniform in the idele, on the adeles of *)
(* a number field k (Langlands-Tunnell).                                     *)
(*                                                                           *)
(* Notation of this header: A = adele_ring k, |u| = idele_norm k u for an    *)
(* idele u (a unit of A), |x|^2 = the sum over the complex embeddings e of k *)
(* of norm(FST x e) pow 2 for an adele x, O^ = integral_finite_adeles        *)
(* (ring_of_integers k). A Gaussian majorant is a pair (c,h) with c > 0 and  *)
(* h >= 0 on the finite adeles such that (\y. Cx(h y)) is schwartz_bruhat;   *)
(* its value at x is exp(--c * |x|^2) * h(SND x). The Gaussian tensor with   *)
(* parameters c > 0, d a finite idele and p a finite adele is                *)
(* x |-> Cx(exp(--c * |x|^2)) * (the indicator of SND x in p + d O^).        *)
(*                                                                           *)
(* The main statements:                                                      *)
(*                                                                           *)
(* ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND                                *)
(*     For f in adelic_schwartz_bruhat k the finite partial sums over a in k *)
(*     of norm(f(x + a)) are bounded by one constant for all adeles x.       *)
(* ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND                           *)
(*     For a Gaussian majorant and r >= 1 the finite partial sums over the   *)
(*     nonzero a in k of its values at a * u are at most                     *)
(*     b * |u| rpow (--r), for all ideles u.                                 *)
(* SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR                              *)
(*     The indicator of a coset p + d O^ is schwartz_bruhat.                 *)
(* ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT                                    *)
(*     A Gaussian tensor is in adelic_schwartz_bruhat k.                     *)
(*                                                                           *)
(* The routes are described at the head of each section. Loading: the needs  *)
(* lines below in this order (thetasum.ml first: its chain contains          *)
(* 100/fourier.ml, which loads only early); the file sets its numeral        *)
(* priorities and restores the interface at its end. One block of lemmas     *)
(* (the last section, on the Fourier transform of the Gaussian on a mixed    *)
(* shape; thirteen of its lemmas stand in the section before it) is in part  *)
(* a renamed copy of local lemmas of FLT/adelicinversion.ml and is read with *)
(* the numeral priorities of that file.                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 175 theorems of this file are kept. *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below       *)
(* them do not load with it. The value on entry is put back at the end of    *)
(* the file; the text of this file is read with the flag on.                 *)
(* ------------------------------------------------------------------------- *)

let cbd_rs_lattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_rs_lattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Type abbreviations of this file (removed at its end): the adeles and the  *)
(* finite adeles of a ring on the type A.                                    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("rst_ms",`:(J->real)#(J->complex)`);;

(* ========================================================================= *)
(* Topological rings and Schwartz-Bruhat functions.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a topological ring a translation and the multiplication by a unit are  *)
(* homeomorphisms (with their inverses): the two lemmas of                   *)
(* FLT/adelicschwartz.ml under the names that this file uses.                *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_TRANSLATE_HOMEOMORPHIC_MAPS = prove
 (`!(r:A ring) top b.
     topological_ring r top /\ b IN ring_carrier r
     ==> homeomorphic_maps (top,top)
          ((\a. ring_add r a b),(\a. ring_add r a (ring_neg r b)))`,
  MATCH_ACCEPT_TAC TOPOLOGICAL_RING_RADD_HOMEOMORPHIC_MAPS);;

let CBDRST_TOPOLOGICAL_RING_MUL_UNIT = prove
 (`!(r:A ring) top u.
     topological_ring r top /\ ring_unit r u
     ==> homeomorphic_maps (top,top)
          ((\a. ring_mul r u a),(\a. ring_mul r (ring_inv r u) a))`,
  MATCH_ACCEPT_TAC TOPOLOGICAL_RING_LMUL_UNIT_HOMEOMORPHIC_MAPS);;

(* ------------------------------------------------------------------------- *)
(* The image of a set s under z |-> p + d * z, d a unit: membership.         *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_AFFINE_IMAGE_MEMBER = prove
 (`!(r:A ring) d p s x.
     ring_unit r d /\ p IN ring_carrier r /\ s SUBSET ring_carrier r /\
     x IN ring_carrier r
     ==> ((?z. z IN s /\ x = ring_add r p (ring_mul r d z)) <=>
          ring_mul r (ring_inv r d) (ring_add r x (ring_neg r p)) IN s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_LINV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_RINV) THEN
  SUBGOAL_THEN `ring_inv r (d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `d' = ring_inv r (d:A)` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r d' (ring_add r (ring_add r p (ring_mul r d z))
                                (ring_neg r p)) = (z:A)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC_ALL(RING_RULE
       `ring_mul r d' d = ring_1 r
        ==> ring_mul r d' (ring_add r (ring_add r p (ring_mul r d z))
                                      (ring_neg r p)) = (z:A)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    EXISTS_TAC `ring_mul r d' (ring_add r x (ring_neg r p)):A` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul r d d' = ring_1 r
      ==> (x:A) = ring_add r p (ring_mul r d
                    (ring_mul r d' (ring_add r x (ring_neg r p))))`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* schwartz_bruhat depends on the values on the space only; the indicator of *)
(* a compact open and closed set is schwartz_bruhat.                         *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_EQ_ON = prove
 (`!(top:A topology) f h.
     (!x. x IN topspace top ==> f x = h x) /\ schwartz_bruhat top f
     ==> schwartz_bruhat top h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!s. {x:A | x IN topspace top /\ (h:A->complex) x IN s} =
         {x | x IN topspace top /\ (f:A->complex) x IN s}) /\
    {x:A | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))} =
    {x | x IN topspace top /\ ~((f:A->complex) x = Cx(&0))}`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[]);;

let SCHWARTZ_BRUHAT_INDICATOR = prove
 (`!(top:A topology) c.
     open_in top c /\ closed_in top c /\ compact_in top c
     ==> schwartz_bruhat top (\x. if x IN c then Cx(&1) else Cx(&0))`,
  MATCH_ACCEPT_TAC SCHWARTZ_BRUHAT_CLOPEN_INDICATOR);;

(* ========================================================================= *)
(* The indicator of a coset p0 + d O^ of the finite adeles (d a finite       *)
(* idele) is Schwartz-Bruhat: O^ is compact, open and closed, and            *)
(* y |-> inv d * (y - p0) is a homeomorphism.                                *)
(* ========================================================================= *)

let SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR = prove
 (`!(k:A ring) d (p0:finite_adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> schwartz_bruhat (finite_adele_topology (ring_of_integers k))
           (\y. if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                             (ring_mul (finite_adele_ring(ring_of_integers k))
                                d z)
                then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `far = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `fat = finite_adele_topology(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oh = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  MATCH_MP_TAC SCHWARTZ_BRUHAT_EQ_ON THEN
  EXISTS_TAC
   `\y:finite_adele. if ring_mul far (ring_inv far d)
                    (ring_add far y (ring_neg far p0)) IN oh
               then Cx(&1) else Cx(&0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_AFFINE_IMAGE_MEMBER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fat:finite_adele topology`;
    `\x:finite_adele. if x IN oh then Cx(&1) else Cx(&0)`;
    `\y:finite_adele. ring_mul far (ring_inv far d)
                  (ring_add far y (ring_neg far p0))`;
    `\y:finite_adele. ring_add far (ring_mul far (ring_inv far (ring_inv far
      d)) y) (ring_neg far (ring_neg far p0))`]
   SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`fat:finite_adele topology`; `fat:finite_adele topology`;
       `fat:finite_adele topology`;
      `\a:finite_adele. ring_add far a (ring_neg far p0)`;
      `\a:finite_adele. ring_mul far (ring_inv far d) a`;
      `\a:finite_adele. ring_add far a (ring_neg far (ring_neg far p0))`;
      `\a:finite_adele. ring_mul far (ring_inv far (ring_inv far d)) a`]
     HOMEOMORPHIC_MAPS_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_TRANSLATE_HOMEOMORPHIC_MAPS THEN
      ASM_SIMP_TAC[RING_NEG];
      ASM_SIMP_TAC[CBDRST_TOPOLOGICAL_RING_MUL_UNIT; RING_UNIT_INV]];
    MATCH_MP_TAC SCHWARTZ_BRUHAT_INDICATOR THEN
    ASM_SMT_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES;
      CLOSED_IN_INTEGRAL_FINITE_ADELES; COMPACT_IN_INTEGRAL_FINITE_ADELES]]);;

(* ========================================================================= *)
(* The Gaussian on a mixed space is a Schwartz function in the sense of      *)
(* mixed_shape_schwartz (FLT/adelicschwartz.ml).                             *)
(*                                                                           *)
(* Route: the criterion MIXED_SHAPE_SCHWARTZ_CLOSURE (a class of functions   *)
(* that contains g, is closed under directional derivatives and has the      *)
(* decay bounds) for the smallest class that contains the Gaussian and is    *)
(* closed under sums, constant multiples and multiplication by the linear    *)
(* forms x |-> B(x,e) of the polar form B of the exponent. Along a line the  *)
(* exponent is a quadratic polynomial in the parameter and B(.,e) is affine; *)
(* every member of the class is bounded by a constant times a Gaussian.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Real and complex analysis in one variable.                                *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POW_GAUSS_DECAY = prove
 (`!a n. &0 < a
         ==> ?bd. !t. &0 <= t ==> t pow n * exp(--(a * t pow 2)) <= bd`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `exp(&n pow 2 / (&4 * a))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `n:num`; `t:real`] GAUSSIAN_DECAY_POW) THEN
  SUBGOAL_THEN `&0 < (&1 + abs(t:real)) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(x:real) * e <= e * y ==> e * y <= b ==> x * e <= b`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_POW_LE2]);;

let CBDRST_CX_AFFINE_DERIV = prove
 (`!(a:complex) b t.
     ((\t. a + Cx(drop t) * b) has_vector_derivative b) (at t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. a + Cx(drop t) * b) = (\t. (\z. a + z * b) (Cx(drop t)))`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

(* The exponential of a quadratic polynomial along the real line: the        *)
(* derivative at parameter 0.                                                *)

let CBDRST_QUADRATIC_CEXP_LINE_DERIV = prove
 (`!a0 b0 c0.
     ((\t. cexp(--(a0 + Cx(drop t) * b0 + (Cx(drop t) * Cx(drop t)) * c0)))
      has_vector_derivative (--b0 * cexp(--a0))) (at (vec 0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!z. ((\z. cexp(--(a0 + z * b0 + (z * z) * c0))) has_complex_derivative
         (--(b0 + Cx(&2) * z * c0) * cexp(--(a0 + z * b0 + (z * z) * c0))))
        (at z)`
   (MP_TAC o SPEC `Cx(drop(vec 0:real^1))`) THENL
   [GEN_TAC THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_REAL_COMPLEX; DROP_VEC; COMPLEX_MUL_LZERO;
    COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]);;

(* The square of the norm along a real line in C.                            *)

let CBDRST_NORM_LINE_POW_2 = prove
 (`!z w t. norm(z + Cx t * w) pow 2 =
           norm z pow 2 + t * (&2 * Re(z * cnj w)) + (t * t) * norm w pow 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_SQNORM; complex_mul; RE; IM; RE_ADD; IM_ADD; RE_CX;
              IM_CX; RE_CNJ; IM_CNJ] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* A criterion for mixed_shape_schwartz (a class of functions that           *)
(* contains g, is closed under directional derivatives and has the decay     *)
(* bounds); and the point of a line at parameter 0.                          *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_SCHWARTZ_CLOSURE = prove
 (`!(rpl:J->bool) (cpl:J->bool) (g0:(J->real)#(J->complex)->complex) s.
       g0 IN s /\
       (!f e. f IN s
              ==> ?f'. f' IN s /\
                       !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                           ==> ((\t. f (RESTRICTION rpl
                                          (\v. FST x v + drop t * FST e v),
                                        RESTRICTION cpl
                                          (\v. SND x v +
                                               Cx(drop t) * SND e v)))
                                has_vector_derivative f' x) (at (vec 0))) /\
       (!f n v. f IN s
                ==> ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                            ==> (v IN rpl
                                 ==> abs(FST x v) pow n * norm(f x) <= b) /\
                                (v IN cpl
                                 ==> norm(SND x v) pow n * norm(f x) <= b))
       ==> mixed_shape_schwartz rpl cpl g0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `drv:((J->real)#(J->complex)->complex)->
        (J->real)#(J->complex)->
        (J->real)#(J->complex)->complex`) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(d:((J->real)#(J->complex))list->
       (J->real)#(J->complex)->complex) [] = g0 /\
    (!e l. d (CONS e l) = drv (d l) e)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` THEN
  SUBGOAL_THEN
   `!l. (d:((J->real)#(J->complex))list->
          (J->real)#(J->complex)->complex) l IN s`
  ASSUME_TAC THENL [LIST_INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let CBDRST_MIXED_LINE_0 = prove
 (`!(rpl:J->bool) (cpl:J->bool) x e.
     x IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> (RESTRICTION rpl (\v. FST x v + drop(vec 0) * FST e v),
          RESTRICTION cpl (\v. SND x v + Cx(drop(vec 0)) * SND e v)) = x`,
  SIMP_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
    IN_CROSS; IN_CARTESIAN_PRODUCT; PAIR_EQ; RESTRICTION_UNIQUE; DROP_VEC;
    REAL_MUL_LZERO; COMPLEX_MUL_LZERO; REAL_ADD_RID; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The smallest class of functions that contains g0 and is closed under      *)
(* sums, constant multiples and multiplication by the functions m e.         *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MULTIPLIER_CLASS = prove
 (`!(m:B->A->complex) (g0:A->complex).
     ?s. g0 IN s /\
         (!p q. p IN s /\ q IN s ==> (\x. p x + q x) IN s) /\
         (!c p. p IN s ==> (\x. c * p x) IN s) /\
         (!e p. p IN s ==> (\x. m e x * p x) IN s) /\
         (!u. g0 IN u /\
              (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
              (!c p. p IN u ==> (\x. c * p x) IN u) /\
              (!e p. p IN u ==> (\x. m e x * p x) IN u)
              ==> s SUBSET u)`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC
   `{h:A->complex |
     !u. g0 IN u /\
         (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
         (!c p. p IN u ==> (\x. c * p x) IN u) /\
         (!e p. p IN u ==> (\x. (m:B->A->complex) e x * p x) IN u)
         ==> h IN u}` THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of the Gaussian and its polar form along a line of a mixed   *)
(* shape: a quadratic polynomial and an affine function of the parameter.    *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_EXPONENT_LINE = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms) t.
     FINITE rpl /\ FINITE cpl
     ==> a * sum rpl
               (\v. RESTRICTION rpl (\v. FST x v + t * FST e v) v pow 2) +
         b * sum cpl
               (\v. norm(RESTRICTION cpl
                           (\v. SND x v + Cx t * SND e v) v) pow 2) =
         (a * sum rpl (\v. FST x v pow 2) +
          b * sum cpl (\v. norm(SND x v) pow 2)) +
         t * (a * sum rpl (\v. &2 * FST x v * FST e v) +
              b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v)))) +
         (t * t) * (a * sum rpl (\v. FST e v pow 2) +
                    b * sum cpl (\v. norm(SND e v) pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum rpl
      (\v:J. RESTRICTION rpl
               (\v. FST (x:rst_ms) v + t * FST (e:rst_ms) v) v pow 2) =
    sum rpl (\v. FST x v pow 2) +
    t * sum rpl (\v. &2 * FST x v * FST e v) +
    (t * t) * sum rpl (\v. FST e v pow 2) /\
    sum cpl
      (\v:J. norm(RESTRICTION cpl
                    (\v. SND (x:rst_ms) v + Cx t * SND (e:rst_ms) v) v)
             pow 2) =
    sum cpl (\v. norm(SND x v) pow 2) +
    t * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v))) +
    (t * t) * sum cpl (\v. norm(SND e v) pow 2)`
   (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[RESTRICTION; CBDRST_NORM_LINE_POW_2]);;

let CBDRST_GAUSS_FORM_LINE = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms) (ey:rst_ms) t.
     FINITE rpl /\ FINITE cpl
     ==> a * sum rpl
               (\v. &2 * RESTRICTION rpl (\v. FST x v + t * FST e v) v *
                         FST ey v) +
         b * sum cpl
               (\v. &2 * Re(RESTRICTION cpl
                              (\v. SND x v + Cx t * SND e v) v *
                            cnj(SND ey v))) =
         (a * sum rpl (\v. &2 * FST x v * FST ey v) +
          b * sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v)))) +
         t * (a * sum rpl (\v. &2 * FST e v * FST ey v) +
              b * sum cpl (\v. &2 * Re(SND e v * cnj(SND ey v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum rpl
      (\v:J. &2 * RESTRICTION rpl
                    (\v. FST (x:rst_ms) v + t * FST (e:rst_ms) v) v *
                  FST (ey:rst_ms) v) =
    sum rpl (\v. &2 * FST x v * FST ey v) +
    t * sum rpl (\v. &2 * FST e v * FST ey v) /\
    sum cpl
      (\v:J. &2 * Re(RESTRICTION cpl
                       (\v. SND (x:rst_ms) v + Cx t * SND (e:rst_ms) v) v *
                     cnj(SND (ey:rst_ms) v))) =
    sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v))) +
    t * sum cpl (\v. &2 * Re(SND e v * cnj(SND ey v)))`
   (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_ADD; SUM_EQ; RESTRICTION; COMPLEX_ADD_RDISTRIB;
    RE_ADD; COMPLEX_MUL_ASSOC; RE_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the Gaussian along a line, at parameter 0.              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_LINE_DERIV = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms).
     FINITE rpl /\ FINITE cpl
     ==> ((\t. Cx(exp(--(a * sum rpl
                               (\v. RESTRICTION rpl
                                      (\v. FST x v + drop t * FST e v) v
                                    pow 2) +
                         b * sum cpl
                               (\v. norm(RESTRICTION cpl
                                           (\v. SND x v +
                                                Cx(drop t) * SND e v) v)
                                    pow 2)))))
          has_vector_derivative
          (--Cx(a * sum rpl (\v. &2 * FST x v * FST e v) +
                b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v)))) *
           Cx(exp(--(a * sum rpl (\v. FST x v pow 2) +
                     b * sum cpl (\v. norm(SND x v) pow 2))))))
         (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Cx(a * sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
        b * sum cpl (\v. norm(SND x v) pow 2))`;
    `Cx(a * sum rpl (\v:J. &2 * FST (x:rst_ms) v * FST (e:rst_ms) v) +
        b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v))))`;
    `Cx(a * sum rpl (\v:J. FST (e:rst_ms) v pow 2) +
        b * sum cpl (\v. norm(SND e v) pow 2))`]
   CBDRST_QUADRATIC_CEXP_LINE_DERIV) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    ASM_SIMP_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_NEG; GSYM CX_EXP;
      CBDRST_GAUSS_EXPONENT_LINE];
    REWRITE_TAC[CX_EXP; CX_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* The polar form is bounded by a constant times 1 + the square of the norm. *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ABS_TWICE_MUL_LE = prove
 (`!p q. abs(&2 * p * q) <= p pow 2 + q pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `p - q:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `p + q:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let CBDRST_FORM_BOUND_ARITH = prove
 (`!a b s0 t0 sx tx se te.
     &0 < a /\ &0 < b /\ &0 <= sx /\ &0 <= tx /\ &0 <= se /\ &0 <= te /\
     abs s0 <= sx + se /\ abs t0 <= tx + te
     ==> abs(a * s0 + b * t0) <=
         ((a + b) + (a * se + b * te)) * (&1 + (sx + tx))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= b * sx /\ &0 <= a * tx /\
    &0 <= (a * se + b * te) * (sx + tx)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `a * (sx + se) + b * (tx + te)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs(a * s) <= a * p /\ abs(b * t) <= b * q
      ==> abs(a * s + b * t) <= a * p + b * q`) THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < a ==> abs a = a`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ASM_REAL_ARITH_TAC]);;

let CBDRST_GAUSS_FORM_BOUND = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (ey:rst_ms).
     FINITE rpl /\ FINITE cpl /\ &0 < a /\ &0 < b
     ==> ?kb. &0 <= kb /\
              !x:rst_ms.
                abs(a * sum rpl (\v. &2 * FST x v * FST ey v) +
                    b * sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v)))) <=
                kb * (&1 + (sum rpl (\v. FST x v pow 2) +
                            sum cpl (\v. norm(SND x v) pow 2)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(a + b) + (a * sum rpl (\v:J. FST (ey:rst_ms) v pow 2) +
               b * sum cpl (\v:J. norm(SND ey v) pow 2))` THEN
  ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE;
    REAL_LE_POW_2; CBDRST_FORM_BOUND_ARITH; SUM_ADD; SUM_ABS_LE;
      CBDRST_ABS_TWICE_MUL_LE; COMPLEX_NORM_GE_RE_IM; COMPLEX_NORM_MUL;
      COMPLEX_NORM_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* Real inequalities for the decay bounds.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_EXP_NEG_MONO = prove
 (`!bd c1 c2 r.
     &0 <= bd /\ c2 <= c1 /\ &0 <= r
     ==> bd * exp(--(c1 * r)) <= bd * exp(--(c2 * r))`,
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_LE_RMUL]);;

let CBDRST_LINEAR_EXP_DECAY = prove
 (`!d r. &0 < d /\ &0 <= r
         ==> (&1 + r) * exp(--(d * r)) <=
             (&1 + &2 / d) * exp(--(d / &2 * r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(d * r) = --(d / &2 * r) + --(d / &2 * r)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_EXP_POS_LE; REAL_EXP_NEG;
    GSYM real_div; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + &2 / d) * (&1 + d / &2 * r)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(&1 + &2 / d) * (&1 + d / &2 * r) =
      (&1 + r) + (d / &2 * r + &2 / d)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_LE_X; REAL_LE_DIV]]);;

let CBDRST_DECAY_STEP_ARITH = prove
 (`!kb b1 d1 r.
     &0 <= kb /\ &0 <= b1 /\ &0 < d1 /\ &0 <= r
     ==> (kb * (&1 + r)) * (b1 * exp(--(d1 * r))) <=
         ((kb * (&1 + &2 / d1)) * b1) * exp(--(d1 / &2 * r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d1:real`; `r:real`] CBDRST_LINEAR_EXP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= kb * b1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

(* A square of a coordinate is at most the sum of the squares.               *)

let CBDRST_SQUARE_LE_SUMS = prove
 (`!(rpl:J->bool) (cpl:J->bool) (x:rst_ms) v.
     FINITE rpl /\ FINITE cpl
     ==> (v IN rpl
          ==> FST x v pow 2 <=
              sum rpl (\v. FST x v pow 2) +
              sum cpl (\v. norm(SND x v) pow 2)) /\
         (v IN cpl
          ==> norm(SND x v) pow 2 <=
              sum rpl (\v. FST x v pow 2) +
              sum cpl (\v. norm(SND x v) pow 2))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; SING_SUBSET;
    REAL_LE_POW_2; SUM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian on a mixed shape is a Schwartz function.                     *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_SCHWARTZ_GAUSSIAN = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b.
     FINITE rpl /\ FINITE cpl /\ &0 < a /\ &0 < b
     ==> mixed_shape_schwartz rpl cpl
          (\x. Cx(exp(--(a * sum rpl (\v. FST x v pow 2) +
                         b * sum cpl (\v. norm(SND x v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `gf = \x:rst_ms. Cx(exp(--(a * sum rpl (\v:J. FST x v pow 2) +
                              b * sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
  SUBGOAL_THEN
   `!x:rst_ms. &0 <= sum rpl (\v:J. FST x v pow 2) +
                     sum cpl (\v:J. norm(SND x v) pow 2)`
  (LABEL_TAC "rpos") THENL
   [SIMP_TAC[REAL_LE_ADD; SUM_POS_LE; REAL_LE_POW_2]; ALL_TAC] THEN
  X_CHOOSE_THEN `s:(rst_ms->complex)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "gin") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "cmul") (CONJUNCTS_THEN2 (LABEL_TAC "mult")
       (LABEL_TAC "ind")))))
   (BETA_RULE(ISPECL
     [`\(e:rst_ms) (x:rst_ms).
          Cx(a * sum rpl (\v:J. &2 * FST x v * FST e v) +
             b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND e v))))`;
      `gf:rst_ms->complex`] CBDRST_MULTIPLIER_CLASS)) THEN
  MATCH_MP_TAC MIXED_SHAPE_SCHWARTZ_CLOSURE THEN
  EXISTS_TAC `s:(rst_ms->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* closed under directional derivatives *)
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `e:rst_ms` THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `{f:rst_ms->complex |
       f IN s /\
       ?f'. f' IN s /\
            !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                ==> ((\t. f (RESTRICTION rpl
                               (\v:J. FST x v + drop t * FST (e:rst_ms) v),
                             RESTRICTION cpl
                               (\v:J. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative f' x) (at (vec 0))}`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> GEN_TAC THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP th))] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [(* the Gaussian *)
      EXISTS_TAC
       `\x:rst_ms.
          --Cx(&1) *
          (Cx(a * sum rpl (\v:J. &2 * FST x v * FST (e:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND e v)))) *
           (gf:rst_ms->complex) x)` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:rst_ms` THEN DISCH_TAC THEN
      EXPAND_TAC "gf" THEN REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL CBDRST_GAUSS_LINE_DERIV) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      (* sums *)
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':rst_ms->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `q':rst_ms->complex` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `\x:rst_ms. (p' x:complex) + q' x` THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_ADD];
      (* constant multiples *)
      ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
      (* multiples by the linear forms *)
      MAP_EVERY X_GEN_TAC [`ey:rst_ms`; `p:rst_ms->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':rst_ms->complex` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[] THEN
      EXISTS_TAC
       `\x:rst_ms.
          Cx(a * sum rpl
                   (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
             b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v)))) *
          (p:rst_ms->complex) x +
          Cx(a * sum rpl (\v:J. &2 * FST x v * FST ey v) +
             b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND ey v)))) *
          (p':rst_ms->complex) x` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:rst_ms` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\t:real^1.
           Cx(a * sum rpl
                    (\v:J. &2 * FST (x:rst_ms) v * FST (ey:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND ey v)))) +
           Cx(drop t) *
           Cx(a * sum rpl
                    (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v))))`;
        `\t:real^1. (p:rst_ms->complex)
                    (RESTRICTION rpl
                       (\v:J. FST (x:rst_ms) v + drop t * FST (e:rst_ms) v),
                     RESTRICTION cpl
                       (\v:J. SND x v + Cx(drop t) * SND e v))`;
        `Cx(a * sum rpl
                  (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
            b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v))))`;
        `(p':rst_ms->complex) x`;
        `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; CBDRST_CX_AFFINE_DERIV;
        CBDRST_MIXED_LINE_0; DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[GSYM CX_MUL; GSYM CX_ADD; CBDRST_GAUSS_FORM_LINE];
        CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  (* every member of the class is dominated by a Gaussian *)
  SUBGOAL_THEN
   `!f:rst_ms->complex.
      f IN s
      ==> ?bd c1. &0 <= bd /\ &0 < c1 /\
                  !x. norm(f x) <=
                      bd * exp(--(c1 * (sum rpl (\v:J. FST x v pow 2) +
                                        sum cpl (\v:J. norm(SND x v) pow 2))))`
  (LABEL_TAC "dom") THENL
   [USE_THEN "ind" (MP_TAC o SPEC
     `{f:rst_ms->complex |
       ?bd c1. &0 <= bd /\ &0 < c1 /\
               !x. norm(f x) <=
                   bd * exp(--(c1 * (sum rpl (\v:J. FST x v pow 2) +
                                     sum cpl (\v:J. norm(SND x v) pow 2))))}`)
    THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `&1` THEN ASM_SMT_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP;
        REAL_MUL_LID; REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_ADD_LDISTRIB;
        REAL_LE_ADD2; REAL_LE_RMUL; SUM_POS_LE; REAL_LE_POW_2];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `b2:real` (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)))
      THEN
      EXISTS_TAC `b1 + b2:real` THEN EXISTS_TAC `min d1 d2` THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_LT_MIN] THEN X_GEN_TAC `x:rst_ms` THEN
      TRANS_TAC REAL_LE_TRANS `norm((p:rst_ms->complex) x) +
        norm((q:rst_ms->complex) x)` THEN
      REWRITE_TAC[NORM_TRIANGLE; REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
       (REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS) (SPEC `x:rst_ms` th))) THEN
      MATCH_MP_TAC CBDRST_EXP_NEG_MONO THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:real`
       (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `norm(c:complex) * b1` THEN ASM_SMT_TAC[REAL_LE_MUL;
        NORM_POS_LE; COMPLEX_NORM_MUL; REAL_MUL_ASSOC; REAL_LE_LMUL];
      MAP_EVERY X_GEN_TAC [`ey:rst_ms`; `p:rst_ms->complex`] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:real`
       (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPEC_ALL CBDRST_GAUSS_FORM_BOUND) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `kb:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(kb * (&1 + &2 / d1)) * b1` THEN
      EXISTS_TAC `d1 / &2` THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
        ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:rst_ms` THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
        TRANS_TAC REAL_LE_TRANS `(kb * (&1 + (sum rpl (\v:J. FST (x:rst_ms) v
          pow 2) + sum cpl (\v:J. norm(SND x v) pow 2)))) * (b1 * exp(--(d1 *
          (sum rpl (\v:J. FST x v pow 2) + sum cpl (\v:J. norm(SND x v) pow
          2)))))` THEN
        ASM_SIMP_TAC[REAL_LE_MUL2; REAL_ABS_POS; NORM_POS_LE;
          CBDRST_DECAY_STEP_ARITH]]];
    ALL_TAC] THEN
  (* the decay bounds of the definition *)
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPEC `f:rst_ms->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c1:real`; `n:num`] CBDRST_POW_GAUSS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bg:real`) THEN
  EXISTS_TAC `bd * bg:real` THEN X_GEN_TAC `x:rst_ms` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC_ALL CBDRST_SQUARE_LE_SUMS) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> p') /\ (q ==> q')
    ==> (r1 ==> p) /\ (r2 ==> q) ==> (r1 ==> p') /\ (r2 ==> q')`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs(FST (x:rst_ms) (v:J)) pow n * (bd * exp(--(c1
      * abs(FST x v) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
      ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL; REAL_EXP_MONO_LE;
        REAL_LE_NEG2; REAL_POW2_ABS];
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `t * bd * ex = bd * (t * ex):real`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_ABS_POS]];
    TRANS_TAC REAL_LE_TRANS `norm(SND (x:rst_ms) (v:J)) pow n * (bd * exp(--(c1
      * norm(SND x v) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL; REAL_EXP_MONO_LE;
        REAL_LE_NEG2];
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `t * bd * ex = bd * (t * ex):real`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian on the mixed space of a number field; the sum over the       *)
(* complex embeddings of the squares of the norms of the components of an    *)
(* infinite adele in mixed coordinates (the pattern of APSB_MSI_TR_SUM of    *)
(* FLT/adelicpoissonsb.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_GAUSSIAN = prove
 (`!(k:A ring) a b.
     number_field k /\ &0 < a /\ &0 < b
     ==> mixed_schwartz k
          (\x. Cx(exp(--(a * sum (real_infinite_places k)
                                 (\v. FST x v pow 2) +
                         b * sum (complex_infinite_places k)
                                 (\v. norm(SND x v) pow 2)))))`,
  ASM_SMT_TAC[MIXED_SCHWARTZ_SHAPE; MIXED_SHAPE_SCHWARTZ_GAUSSIAN;
    FINITE_SUBSET; FINITE_INFINITE_PLACES;
      REAL_COMPLEX_INFINITE_PLACES_SUBSET]);;

let INFINITE_ADELE_NORM_SUM_MIXED = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\e. norm(z e) pow 2) =
         sum (real_infinite_places k)
             (\v. FST(mixed_space_map k z) v pow 2) +
         sum (complex_infinite_places k)
             (\v. &2 * norm(SND(mixed_space_map k z) v) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                 `\h:A->complex. norm((z:(A->complex)->complex) h) pow 2`;
                 `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
         SUM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `infinite_places(k:A ring) =
    real_infinite_places k UNION complex_infinite_places k /\
    DISJOINT (real_infinite_places k) (complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN
    MP_TAC(SPEC_ALL REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
  ASM_SIMP_TAC[SUM_UNION] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
  (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
   ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
   ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS]) THENL
   [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
     [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    DISCH_THEN(fun th -> SUBST1_TAC(CONJUNCT2 th) THEN
                         ASSUME_TAC(CONJUNCT2 th)) THEN
    REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; SUM_SING] THEN
    UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; COMPLEX_SQNORM] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH `x = --x ==> x = &0`)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
     [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
      cnj(z s)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
      REWRITE_TAC[COMPLEX_NORM_CNJ] THEN REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* A Gaussian tensor is a pure tensor, hence in the adelic Schwartz-Bruhat   *)
(* space.                                                                    *)
(* ========================================================================= *)

let CBDRST_GAUSSIAN_MIXED_FORM = prove
 (`!(k:A ring) c (x:adele).
     number_field k /\ x IN ring_carrier(adele_ring k)
     ==> --c * sum (complex_embeddings k) (\e. norm(FST x e) pow 2) =
         --(c * sum (real_infinite_places k)
                    (\v. FST(mixed_space_map k (FST x)) v pow 2) +
            (&2 * c) * sum (complex_infinite_places k)
                    (\v. norm(SND(mixed_space_map k (FST x)) v) pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(x:adele)`]
    INFINITE_ADELE_NORM_SUM_MIXED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    REAL_ARITH_TAC]);;

let CBDRST_GAUSSIAN_TENSOR_PURE = prove
 (`!(k:A ring) c d (p0:finite_adele).
     number_field k /\ &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> adelic_pure_tensor k
          (\x:adele.
             Cx(exp(--c * sum (complex_embeddings k)
                              (\e. norm(FST x e) pow 2))) *
             (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                     SND x = ring_add (finite_adele_ring(ring_of_integers k))
                               p0
                               (ring_mul
                                 (finite_adele_ring(ring_of_integers k)) d z)
              then Cx(&1) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\y:mixed_space_point.
      Cx(exp(--(c * sum (real_infinite_places (k:A ring))
                        (\v. FST y v pow 2) +
                (&2 * c) * sum (complex_infinite_places k)
                               (\v. norm(SND y v) pow 2))))` THEN
  ASM_SMT_TAC[MIXED_SCHWARTZ_GAUSSIAN;
    SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR;
    CBDRST_GAUSSIAN_MIXED_FORM]);;

let ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) c d (p0:finite_adele).
     number_field k /\ &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> (\x:adele.
            (Cx(exp(--c * sum (complex_embeddings k)
                             (\e. norm(FST(x) e) pow 2))) *
             (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                     SND(x) =
                     ring_add (finite_adele_ring(ring_of_integers k)) p0
                       (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
              then Cx(&1) else Cx(&0)))) IN adelic_schwartz_bruhat k`,
  ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; CBDRST_GAUSSIAN_TENSOR_PURE]);;

(* The carrier of a Haar measure of the adeles; the components of sums and   *)
(* products of adeles (the clauses for sums have a twin,                     *)
(* ADELE_RING_ADD_PARTS of FLT/adelicschwartz.ml).                           *)

let CBDRST_HAAR_MEASURE_CARRIER = prove
 (`!(k:A ring) (m:adele measure_space).
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
     ==> measure_carrier m = ring_carrier(adele_ring k)`,
  ASM_SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP]);;

let CBDRST_ADELE_PARTS = prove
 (`!(k:A ring) (x:adele) (y:adele).
     (x IN ring_carrier(adele_ring k) <=>
      FST x IN ring_carrier(infinite_adele_ring k) /\
      SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
     FST(ring_add (adele_ring k) x y) =
     ring_add (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_add (adele_ring k) x y) =
     ring_add (finite_adele_ring(ring_of_integers k)) (SND x) (SND y) /\
     FST(ring_mul (adele_ring k) x y) =
     ring_mul (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_mul (adele_ring k) x y) =
     ring_mul (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS]);;

(* ========================================================================= *)
(* The sums of the translates of an adelic Schwartz-Bruhat function over k   *)
(* are bounded uniformly in the translate.                                   *)
(*                                                                           *)
(* Route: induction over the span. For a pure tensor g (x) h the sum is      *)
(* k-periodic in the translate x, so x may be taken in the adelic box of an  *)
(* integral basis: its finite part is integral and its components at the     *)
(* embeddings are bounded. Then norm(h) at the finite part of x + a is at    *)
(* most hh'(a) for one majorant hh' (THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES),   *)
(* and the value of g is at most a constant times the weight                 *)
(* prod (1 + v a)^-N of a (the sup decay APSB_AP_MIXED_SUP_DECAY of a        *)
(* Schwartz function, kept uniform over the bounded translates); the weights *)
(* are summable over a fractional ideal                                      *)
(* (MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The norm of a Schwartz-Bruhat function is one.                            *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_NORM = prove
 (`!(top:A topology) h.
     schwartz_bruhat top h ==> schwartz_bruhat top (\y. Cx(norm(h y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{c:complex | Cx(norm c) IN s}`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[CX_INJ; COMPLEX_NORM_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* From the sup decay to the product weights, with a bounded shift r.        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SUP_DECAY_ARITH = prove
 (`!c0 su r m1 m2 gy p1 p2.
     &0 <= su /\ &0 <= r /\ &0 <= gy /\
     (&1 + su) pow (m1 + m2) * gy <= c0 /\
     inv((&1 + (su + r)) pow m1) <= p1 /\
     inv((&1 + (su + r)) pow m2) <= p2
     ==> gy <= (abs c0 * (&1 + r) pow (m1 + m2)) * p1 * p2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < (&1 + (su + r)) pow m1 /\ &0 < (&1 + (su + r)) pow m2 /\
    &0 < (&1 + (su + r)) pow (m1 + m2) /\
    &0 <= (&1 + r) pow (m1 + m2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gy * (&1 + (su + r)) pow (m1 + m2) <=
    abs c0 * (&1 + r) pow (m1 + m2)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `gy * ((&1 + r) * (&1 + su)) pow (m1 + m2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      REWRITE_TAC[REAL_POW_MUL] THEN
      TRANS_TAC REAL_LE_TRANS `(&1 + r) pow (m1 + m2) * c0` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL];
        ASM_SMT_TAC[REAL_LE_RMUL]]];
    ALL_TAC] THEN
  ABBREV_TAC `kc = abs c0 * (&1 + r) pow (m1 + m2)` THEN
  TRANS_TAC REAL_LE_TRANS `kc * inv((&1 + (su + r)) pow (m1 + m2))` THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_ADD; REAL_INV_MUL;
    REAL_LE_MUL2; REAL_LE_INV_EQ; REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A Schwartz function at a principal point shifted by a bounded infinite    *)
(* adele is bounded by a constant times the weight of the principal point.   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MIXED_SCHWARTZ_TRANSLATE_WEIGHT = prove
 (`!(k:A ring) gs r nw.
     number_field k /\ mixed_schwartz k gs /\ &0 <= r
     ==> ?cb. &0 <= cb /\
              !a s. a IN ring_carrier k /\
                    s IN ring_carrier(infinite_adele_ring k) /\
                    (!e. e IN complex_embeddings k ==> norm(s e) <= r)
                    ==> norm(gs(mixed_space_map k
                               (ring_add (infinite_adele_ring k)
                                  (infinite_adele_map k a) s))) <=
                        cb * product (real_infinite_places k)
                                     (\v. inv((&1 + v a) pow nw)) *
                             product (complex_infinite_places k)
                                     (\v. inv((&1 + v a) pow (2 * nw)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gs:mixed_space_point->complex`;
    `nw * CARD(real_infinite_places (k:A ring)) +
     (2 * nw) * CARD(complex_infinite_places k)`]
   APSB_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  EXISTS_TAC
   `abs c0 * (&1 + r) pow
      (nw * CARD(real_infinite_places (k:A ring)) +
       (2 * nw) * CARD(complex_infinite_places k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
  ABBREV_TAC
   `zs = ring_add (infinite_adele_ring k)
           (infinite_adele_map k (a:A)) s` THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings (k:A ring)
        ==> (zs:(A->complex)->complex) f = f a + s f`
  ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN
    SIMP_TAC[INFINITE_ADELE_RING; infinite_adele_map; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zs:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `y = mixed_space_map k (zs:(A->complex)->complex)` THEN
  SUBGOAL_THEN `(y:mixed_space_point) IN topspace(mixed_space_topology k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                GSYM MIXED_SPACE_RING_SHAPE] THEN
    EXPAND_TAC "y" THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:mixed_space_point`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL APSB_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `su = sup({abs(FST (y:mixed_space_point) v) |
              v IN real_infinite_places (k:A ring)} UNION
             {norm(SND y w) | w IN complex_infinite_places k})` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  (* each place of a is at most su + r *)
  SUBGOAL_THEN
   `(!v. v IN real_infinite_places (k:A ring)
         ==> &0 <= v (a:A) /\ v a <= su + r) /\
    (!v. v IN complex_infinite_places (k:A ring)
         ==> &0 <= v (a:A) /\ v a <= su + r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `f = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
     REWRITE_TAC[NORM_POS_LE] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `f:A->complex` o
       check (fun th -> is_forall(concl th) &&
                        free_in `r:real` (concl th))) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `real_infinite_places (k:A ring)` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `real((f:A->complex) a)` MP_TAC THENL
       [SUBGOAL_THEN `(f:A->complex) IN real_embeddings k` MP_TAC THENL
         [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[REAL_NORM; RE_ADD; COMPLEX_NORM_GE_RE_IM];
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `complex_infinite_places (k:A ring)` (concl th)))
      THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      UNDISCH_TAC `norm((s:(A->complex)->complex) f) <= r` THEN
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_SUP_DECAY_ARITH THEN EXISTS_TAC `su:real` THEN
  ASM_SIMP_TAC[NORM_POS_LE; THSM_PRODUCT_INV_POW_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* The weights at scale y >= 1 times a majorant on the finite adeles have    *)
(* finite partial sums over k bounded uniformly in y.                        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SCALED_WEIGHT_LATTICE_SUM = prove
 (`!(k:A ring) hh.
     number_field k /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y))
     ==> ?nw bd.
           !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                 ==> sum t (\a. (product (real_infinite_places k)
                                   (\v. inv((&1 + y * v a) pow nw)) *
                                 product (complex_infinite_places k)
                                   (\v. inv((&1 + y * v a) pow (2 * nw)))) *
                                hh(finite_adele_map (ring_of_integers k,k)
                                     I a))
                     <= bd`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `\y:finite_adele. Cx(hh y)`]
   FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[schwartz_bruhat];
    REWRITE_TAC[CX_INJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP THSM_SCHWARTZ_BRUHAT_BOUNDED) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN DISCH_THEN(X_CHOOSE_TAC `bh:real`) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> hh(finite_adele_map (ring_of_integers k,k) I x) <= bh`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER; TOPSPACE_FINITE_ADELE_TOPOLOGY;
     adele_map; adele_ring; PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bh` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `jj0 = {x:A | x IN ring_carrier k /\
                 ring_mul k d x IN ring_carrier(ring_of_integers k)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `jj0:A->bool`; `0`; `0`; `&1`]
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[THSM_FRACTIONAL_IDEAL_DENOMINATOR];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cwt:real` MP_TAC) THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_INV_1; REAL_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "wt") THEN
  MAP_EVERY EXISTS_TAC [`n0:num`; `bh + bh * cwt`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\x:A. (if x = ring_0 k then bh else &0) + bh
    * (if x IN jj0 /\ ~(x = ring_0 k) then product (real_infinite_places k)
    (\v. inv((&1 + y * v x) pow n0)) * product (complex_infinite_places k) (\v.
    inv((&1 + y * v x) pow (2 * n0))) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n0:num`; `2 * n0`; `y:real`; `x:A`]
      MIXED_SPACE_SCALED_WEIGHT_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `wx = product (real_infinite_places (k:A ring))
                   (\v. inv((&1 + y * v (x:A)) pow n0)) *
           product (complex_infinite_places k)
                   (\v. inv((&1 + y * v x) pow (2 * n0)))` THEN
    ABBREV_TAC
     `hx = (hh:finite_adele->real)
           (finite_adele_map (ring_of_integers k,k) I (x:A))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= hx /\ hx <= bh` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hx" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      SUBGOAL_THEN `hx = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((x:A) IN jj0)` THEN EXPAND_TAC "jj0" THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]];
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL; SUM_DELTA; GSYM SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= bh /\ b <= c ==> a + b <= bh + c`) THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wt" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN SET_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* The case y = 1: the weights times a majorant on the finite adeles have    *)
(* bounded finite partial sums over k.                                       *)
(* ------------------------------------------------------------------------- *)

let CBDRST_WEIGHT_LATTICE_SUM = prove
 (`!(k:A ring) hh.
     number_field k /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y))
     ==> ?nw bd.
           !t. FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a. (product (real_infinite_places k)
                                       (\v. inv((&1 + v a) pow nw)) *
                               product (complex_infinite_places k)
                                       (\v. inv((&1 + v a) pow (2 * nw)))) *
                              hh(finite_adele_map (ring_of_integers k,k) I a))
                   <= bd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_SCALED_WEIGHT_LATTICE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The points of the adelic box: integral finite part, bounded components.   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ADELIC_BOX_BOUNDS = prove
 (`!(k:A ring) (w:num->A).
     number_field k
     ==> ?r. &0 <= r /\
             !x. x IN adelic_box k w
                 ==> x IN ring_carrier(adele_ring k) /\
                     SND x IN integral_finite_adeles(ring_of_integers k) /\
                     !e. e IN complex_embeddings k ==> norm(FST x e) <= r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  EXISTS_TAC
   `sum {i | i < n}
        (\i. sum (complex_embeddings k)
                 (\e:A->complex. norm(e((w:num->A) i))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_box; infinite_adele_box; IN_ELIM_THM] THEN
  X_GEN_TAC `x:adele` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((e:A->complex) ((w:num->A) i))` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE];
    ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A translate by a principal adele, rewritten with another base point.      *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ADELE_TRANSLATE_SHIFT = prove
 (`!(k:A ring) (x:adele) y a.
     number_field k /\ x IN ring_carrier(adele_ring k) /\
     y IN ring_carrier k /\ a IN ring_carrier k
     ==> ring_add (adele_ring k) x (adele_map k a) =
         ring_add (adele_ring k)
           (ring_add (adele_ring k) (adele_map k y) x)
           (adele_map k (ring_sub k a y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_map k (y:A)`; `x:adele`;
    `adele_map k (a:A)`]
   (RING_RULE
    `!r (p:A) q s.
       ring_add r q s = ring_add r (ring_add r p q) (ring_sub r s p)`)) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The bound for a pure tensor.                                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PURE_TENSOR_TRANSLATE_SUM_BOUND = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ adelic_pure_tensor k f
     ==> ?b. !x t. x IN ring_carrier(adele_ring k) /\
                   FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_add (adele_ring k) x
                                           (adele_map k a)))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  MP_TAC(SPEC_ALL CBDRST_ADELIC_BOX_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box"))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:mixed_space_point->complex`
   (X_CHOOSE_THEN `h:finite_adele->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ten"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  (* a majorant hh for the translates of norm(h) by integral adeles *)
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (k:A ring))`;
    `finite_adele_topology (ring_of_integers (k:A ring))`;
    `\(x:finite_adele) (u:finite_adele).
        ring_add (finite_adele_ring(ring_of_integers (k:A ring))) x u`;
    `\(x:finite_adele) (u:finite_adele).
        ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) x u`;
    `integral_finite_adeles (ring_of_integers (k:A ring))`;
    `\y:finite_adele. norm((h:finite_adele->complex) y)`]
   THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
                 COMPACT_IN_INTEGRAL_FINITE_ADELES; NORM_POS_LE;
                 SCHWARTZ_BRUHAT_NORM] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r x u) u = (x:A)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:finite_adele->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sup")))) THEN
  MP_TAC(SPEC_ALL CBDRST_WEIGHT_LATTICE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nw:num`
   (X_CHOOSE_THEN `bd:real` (LABEL_TAC "wsum"))) THEN
  MP_TAC(SPEC_ALL CBDRST_MIXED_SCHWARTZ_TRANSLATE_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gw"))) THEN
  EXISTS_TAC `cb * bd:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the translate of x in the box *)
  MP_TAC(SPEC_ALL ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "box" (MP_TAC o SPEC
   `ring_add (adele_ring k) (adele_map k (y:A)) (x:adele)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `x' = ring_add (adele_ring k) (adele_map k (y:A)) (x:adele)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  (* the bound for each term *)
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> norm((f:adele->complex)
                   (ring_add (adele_ring k) x (adele_map k a))) <=
              cb *
              (product (real_infinite_places k)
                       (\v. inv((&1 + v (ring_sub k a y)) pow nw)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + v (ring_sub k a y)) pow (2 * nw)))) *
              hh(finite_adele_map (ring_of_integers k,k) I
                   (ring_sub k a y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ABBREV_TAC `b:A = ring_sub k a y` THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL CBDRST_ADELE_TRANSLATE_SHIFT) THEN
    ASM_SMT_TAC[RING_ADD; COMPLEX_NORM_MUL; CBDRST_ADELE_PARTS; adele_map;
      REAL_MUL_ASSOC; REAL_LE_MUL2; NORM_POS_LE; RING_ADD_SYM];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\a:A. cb * (\b. (product
    (real_infinite_places k) (\v. inv((&1 + v b) pow nw)) * product
    (complex_infinite_places k) (\v. inv((&1 + v b) pow (2 * nw)))) *
    hh(finite_adele_map (ring_of_integers k,k) I b)) (ring_sub k a (y:A)))`
    THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\a:A. ring_sub k a (y:A)`;
    `\b:A. (product (real_infinite_places k)
                    (\v. inv((&1 + v b) pow nw)) *
            product (complex_infinite_places k)
                    (\v. inv((&1 + v b) pow (2 * nw)))) *
           (hh:finite_adele->real)
           (finite_adele_map (ring_of_integers k,k) I b)`;
    `t:A->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `y:A`]
     (RING_RULE
       `!r (p:A) q s. ring_sub r p s = ring_sub r q s ==> p = q`)) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "wsum" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* A bound for the sums of the norms of the pure tensors gives one for the   *)
(* whole span: q y t says which parameters y and finite sets t are summed    *)
(* over, pt y a is the point of the term of a.                               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SPAN_SUM_BOUND = prove
 (`!(k:A ring) (q:B->(A->bool)->bool) (pt:B->A->adele).
     (!y t. q y t ==> FINITE t) /\
     (!f. adelic_pure_tensor k f
          ==> ?b. !y t. q y t ==> sum t (\a. norm(f(pt y a))) <= b)
     ==> !f. f IN adelic_schwartz_bruhat k
             ==> ?b. !y t. q y t ==> sum t (\a. norm(f(pt y a))) <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `&0` THEN
    REWRITE_TAC[COMPLEX_NORM_0; SUM_0; REAL_LE_REFL];
    MAP_EVERY X_GEN_TAC [`f:adele->complex`; `f':adele->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`)
      (X_CHOOSE_TAC `b2:real`)) THEN
    EXISTS_TAC `b1 + b2:real` THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum t (\a:A. norm((f:adele->complex) (pt (y:B)
      a))) + sum t (\a:A. norm((f':adele->complex) (pt y a)))` THEN
    ASM_SMT_TAC[SUM_ADD; SUM_LE; NORM_TRIANGLE];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    EXISTS_TAC `norm(c:complex) * b1` THEN ASM_SIMP_TAC[COMPLEX_NORM_MUL;
      SUM_LMUL; REAL_LE_LMUL; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The main statement, by the bound for the span.                            *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> ?b. !x t. x IN ring_carrier(adele_ring k) /\
                   FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_add (adele_ring k) (x)
                                           (adele_map k a)))) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(x:adele) (t:A->bool).
        x IN ring_carrier(adele_ring k) /\ FINITE t /\
        t SUBSET ring_carrier k`;
    `\(x:adele) (a:A). ring_add (adele_ring k) x (adele_map k a)`]
   CBDRST_SPAN_SUM_BOUND) THEN
  ASM_SIMP_TAC[CBDRST_PURE_TENSOR_TRANSLATE_SUM_BOUND]);;

(* ========================================================================= *)
(* Lattice sums of Gaussian majorants, uniform in the idele.                 *)
(*                                                                           *)
(* Route. An idele is c0 * w * r_y with c0 principal, w in a fixed compact   *)
(* set of norm-one ideles (NORM_ONE_IDELE_COMPACT_COVER) and r_y the scalar  *)
(* idele (y at the infinite places, 1 at the finite ones), of norm y pow n.  *)
(* The sum over k is unchanged by c0, and THSM_MAJORANT_IDELE_TRANSLATE      *)
(* removes w. For r_y with y >= 1 a term is at most the term for y = 1, and  *)
(* the translates of an adelic Schwartz-Bruhat function have bounded sums    *)
(* (the statement above). For y <= 1 the Poisson summation formula of        *)
(* FLT/adelicpoissonsb.ml turns the sum into inv(y pow n) times a sum        *)
(* of the Fourier transform at the points a * r_(1/y), and the sums of a     *)
(* Schwartz-Bruhat function over the points a * r_y, y >= 1, are bounded     *)
(* uniformly in y (the weights at scale y are summable uniformly in y >= 1:  *)
(* MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND). For the nonzero a the    *)
(* product of the norm(e a) is bounded below                                 *)
(* (THSM_NORM_PRODUCT_LOWER_BOUND), which gives the decay in the norm of     *)
(* the idele.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The weights at a scale y (THSM_PRODUCT_INV_POW_LOWER of                   *)
(* FLT/thetasum.ml for a general function of the place).                     *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PRODUCT_INV_POW_LOWER = prove
 (`!(s:B->bool) (f:B->real) r n.
      FINITE s /\ (!v. v IN s ==> &0 <= f v /\ f v <= r)
      ==> inv((&1 + r) pow (n * CARD s))
          <= product s (\v. inv((&1 + f v) pow n))`,
  ASM_SMT_TAC[REAL_POW_POW; REAL_INV_POW; PRODUCT_CONST; PRODUCT_LE;
    REAL_LE_INV_EQ; REAL_POW_LE; REAL_POW_LE2; REAL_LE_INV2]);;

(* ------------------------------------------------------------------------- *)
(* A Schwartz function at y times a principal point is bounded by a constant *)
(* times the weight at scale y.                                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MIXED_SCHWARTZ_SCALE_WEIGHT = prove
 (`!(k:A ring) gs nw.
     number_field k /\ mixed_schwartz k gs
     ==> ?cb. &0 <= cb /\
              !a y zs. a IN ring_carrier k /\ &0 <= y /\
                       zs IN ring_carrier(infinite_adele_ring k) /\
                       (!e. e IN complex_embeddings k ==> zs e = e a * Cx y)
                       ==> norm(gs(mixed_space_map k zs)) <=
                           cb * product (real_infinite_places k)
                                        (\v. inv((&1 + y * v a) pow nw)) *
                                product (complex_infinite_places k)
                                        (\v. inv((&1 + y * v a) pow
                                                 (2 * nw)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `gs:mixed_space_point->complex`;
    `nw * CARD(real_infinite_places (k:A ring)) +
     (2 * nw) * CARD(complex_infinite_places k)`]
   APSB_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  EXISTS_TAC
   `abs c0 * (&1 + &0) pow
      (nw * CARD(real_infinite_places (k:A ring)) +
       (2 * nw) * CARD(complex_infinite_places k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
  ABBREV_TAC `ym = mixed_space_map k (zs:(A->complex)->complex)` THEN
  SUBGOAL_THEN `(ym:mixed_space_point) IN topspace(mixed_space_topology k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                GSYM MIXED_SPACE_RING_SHAPE] THEN
    EXPAND_TAC "ym" THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ym:mixed_space_point`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ym:mixed_space_point`] APSB_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `su = sup({abs(FST (ym:mixed_space_point) v) |
              v IN real_infinite_places (k:A ring)} UNION
             {norm(SND ym w) | w IN complex_infinite_places k})` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!v. v IN real_infinite_places (k:A ring)
         ==> &0 <= y * v (a:A) /\ y * v a <= su + &0) /\
    (!v. v IN complex_infinite_places (k:A ring)
         ==> &0 <= y * v (a:A) /\ y * v a <= su + &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `f = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
     REWRITE_TAC[] THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
       ALL_TAC]) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `real_infinite_places (k:A ring)` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "ym" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `real((f:A->complex) a)` MP_TAC THENL
       [SUBGOAL_THEN `(f:A->complex) IN real_embeddings k` MP_TAC THENL
         [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_NORM) THEN
      ASM_SIMP_TAC[RE_MUL_CX; REAL_ABS_MUL; REAL_ADD_RID;
        REAL_ARITH `&0 <= y ==> abs y = y`] THEN
      REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `complex_infinite_places (k:A ring)` (concl th)))
      THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "ym" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ADD_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_SUP_DECAY_ARITH THEN EXISTS_TAC `su:real` THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; CBDRST_PRODUCT_INV_POW_LOWER]);;


(* ------------------------------------------------------------------------- *)
(* The scalar idele: y > 0 at every infinite place, 1 at the finite places.  *)
(* (IDELE_NORM_CONTINUOUS_SECTION of FLT/ideles.ml has such a section        *)
(* under an existential quantifier; here the components are needed.)         *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SCALAR_IDELE = prove
 (`!(k:A ring) y.
     number_field k /\ &0 < y
     ==> ring_unit (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k))) /\
         idele_norm k
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k))) =
         y pow CARD(complex_embeddings k) /\
         ring_mul (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k)))
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
           ring_1(finite_adele_ring(ring_of_integers k))) =
         ring_1(adele_ring k)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
      RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING; IN_ELIM_THM;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION;
      COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; CX_INJ; REAL_LT_IMP_NZ];
    ASM_SMT_TAC[idele_norm; FINITE_IDELE_NORM_INTEGRAL_UNITS;
      DEDEKIND_RING_OF_INTEGERS; RING_UNIT_1; SUBRING_GENERATED; REAL_MUL_RID;
      infinite_idele_norm; PRODUCT_EQ; RESTRICTION; COMPLEX_NORM_CX;
      PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS];
    ASM_SIMP_TAC[adele_ring; PROD_RING; PAIR_EQ; RING_MUL_LID; RING_1;
      INFINITE_ADELE_RING; RESTRICTION_EXTENSION; RESTRICTION; GSYM CX_MUL;
      REAL_MUL_RINV; REAL_LT_IMP_NZ]]);;

let CBDRST_SCALAR_IDELE_MUL = prove
 (`!(k:A ring) y (z:adele).
     number_field k /\ &0 < y /\ z IN ring_carrier(adele_ring k)
     ==> ring_mul (adele_ring k) z
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k)))
         IN ring_carrier(adele_ring k) /\
         FST(ring_mul (adele_ring k) z
              (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
               ring_1(finite_adele_ring(ring_of_integers k))))
         IN ring_carrier(infinite_adele_ring k) /\
         (!e. e IN complex_embeddings k
              ==> FST(ring_mul (adele_ring k) z
                       (RESTRICTION (complex_embeddings k)
                          (\e:A->complex. Cx y),
                        ring_1(finite_adele_ring(ring_of_integers k)))) e =
                  FST z e * Cx y) /\
         SND(ring_mul (adele_ring k) z
              (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
               ring_1(finite_adele_ring(ring_of_integers k)))) = SND z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  UNDISCH_TAC `(z:adele) IN ring_carrier(adele_ring k)` THEN
  REWRITE_TAC[CBDRST_ADELE_PARTS] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL; INFINITE_ADELE_RING; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The sums of an adelic Schwartz-Bruhat function over the principal adeles  *)
(* times the scalar idele of y >= 1 are bounded uniformly in y.              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PURE_TENSOR_SCALED_SUM_BOUND = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ adelic_pure_tensor k f
     ==> ?b. !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                                (adele_map k a)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k)))))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:mixed_space_point->complex`
   (X_CHOOSE_THEN `h:finite_adele->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ten"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `\y:finite_adele. norm((h:finite_adele->complex)
    y)`] CBDRST_SCALED_WEIGHT_LATTICE_SUM) THEN
  ASM_SIMP_TAC[NORM_POS_LE; SCHWARTZ_BRUHAT_NORM] THEN
  DISCH_THEN(X_CHOOSE_THEN `nw:num`
   (X_CHOOSE_THEN `bd:real` (LABEL_TAC "wsum"))) THEN
  MP_TAC(SPEC_ALL CBDRST_MIXED_SCHWARTZ_SCALE_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gw"))) THEN
  EXISTS_TAC `cb * bd:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= y /\ &0 < y` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\a:A. cb * (product (real_infinite_places k)
    (\v. inv((&1 + y * v a) pow nw)) * product (complex_infinite_places k) (\v.
    inv((&1 + y * v a) pow (2 * nw)))) * norm((h:finite_adele->complex)
    (finite_adele_map (ring_of_integers k,k) I a)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `y:real`; `adele_map k (a:A)`]
      CBDRST_SCALAR_IDELE_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_mul (adele_ring k) (adele_map k (a:A))
           (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
            ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    SIMP_TAC[adele_map; infinite_adele_map; RESTRICTION] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_MUL_ASSOC; REAL_LE_RMUL; NORM_POS_LE];
    ASM_SIMP_TAC[SUM_LMUL; REAL_LE_LMUL]]);;

let CBDRST_SCALED_SUM_BOUND = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> ?b. !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                                (adele_map k a)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k)))))) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(y:real) (t:A->bool).
        &1 <= y /\ FINITE t /\ t SUBSET ring_carrier (k:A ring)`;
    `\(y:real) (a:A).
        ring_mul (adele_ring k) (adele_map k a)
         (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
          ring_1(finite_adele_ring(ring_of_integers k)))`]
   CBDRST_SPAN_SUM_BOUND) THEN
  ASM_SIMP_TAC[CBDRST_PURE_TENSOR_SCALED_SUM_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* A Gaussian times a Schwartz-Bruhat function of the finite part is in the  *)
(* adelic Schwartz-Bruhat space (the majorants of FLT/thetasum.ml).          *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_MAJORANT_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) c h.
     number_field k /\ &0 < c /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> (\x:adele.
            Cx(exp(--c * sum (complex_embeddings k)
                             (\e. norm(FST x e) pow 2)) *
               h(SND x))) IN adelic_schwartz_bruhat k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\y:mixed_space_point.
      Cx(exp(--(c * sum (real_infinite_places (k:A ring))
                        (\v. FST y v pow 2) +
                (&2 * c) * sum (complex_infinite_places k)
                               (\v. norm(SND y v) pow 2))))` THEN
  EXISTS_TAC `\y:finite_adele. Cx(h y)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MIXED_SCHWARTZ_GAUSSIAN];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CX_MUL; CBDRST_GAUSSIAN_MIXED_FORM]]);;

(* ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT of FLT/adelicschwartz.ml with IN.    *)

let CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT = prove
 (`!(k:A ring) y (f:adele->complex).
     number_field k /\ ring_unit (adele_ring k) y /\
     f IN adelic_schwartz_bruhat k
     ==> (\x. f(ring_mul (adele_ring k) y x)) IN adelic_schwartz_bruhat k`,
  REWRITE_TAC[IN; ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a function composed with the scalar idele.       *)
(* ------------------------------------------------------------------------- *)

let CBDRST_FOURIER_SCALAR_IDELE = prove
 (`!(k:A ring) m (psi:adele->complex) (f:adele->complex) y w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     &0 < y /\ w IN ring_carrier(adele_ring k)
     ==> measure_integral m
          (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               f(ring_mul (adele_ring k)
                  (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                   ring_1(finite_adele_ring(ring_of_integers k))) v)) =
         Cx(inv(y pow CARD(complex_embeddings k))) *
         measure_integral m
          (\v. psi(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v
                   (ring_mul (adele_ring k) w
                     (RESTRICTION (complex_embeddings k)
                        (\e:A->complex. Cx(inv y)),
                      ring_1(finite_adele_ring(ring_of_integers k)))))) *
               f v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  MP_TAC(ISPECL [`k:A ring`; `inv y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ABBREV_TAC
   `ry:adele =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  ABBREV_TAC
   `ri:adele =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT;
    HAAR_MODULUS_ADELE_MUL] THEN
  SUBGOAL_THEN `ring_inv (adele_ring k) (ry:adele) = ri` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ri:adele) w = ring_mul (adele_ring k) w ri`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Small scales: by the Poisson summation formula the sum of the values of a *)
(* nonnegative Schwartz-Bruhat function at r_y * (x + a), y <= 1, is at most *)
(* a constant times inv(y pow n).                                            *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POISSON_SCALE_SUM_BOUND = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k /\
     (!z. Cx(norm(f z)) = f z)
     ==> ?b. &0 <= b /\
             !x y t.
               x IN ring_carrier(adele_ring k) /\ &0 < y /\ y <= &1 /\
               FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                        (RESTRICTION (complex_embeddings k)
                           (\e:A->complex. Cx y),
                         ring_1(finite_adele_ring(ring_of_integers k)))
                        (ring_add (adele_ring k) x (adele_map k a)))))
                   <= b * inv(y pow CARD(complex_embeddings k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:adele measure_space` o
    MATCH_MP ADELE_RING_HAAR_EXISTS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ABBREV_TAC `psi:adele->complex = standard_adelic_character (k:A ring)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(!x:adele. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELIC_FOURIER_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ft = \w:adele.
           measure_integral m
            (\v. (psi:adele->complex)
                 (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                 (f:adele->complex) v)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ft:adele->complex`] CBDRST_SCALED_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real` (LABEL_TAC "sc")) THEN
  ABBREV_TAC `vbx = measure_value m (adelic_box (k:A ring) w)` THEN
  EXISTS_TAC `norm(inv(Cx vbx)) * abs b0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ry:adele =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `m:adele measure_space`;
    `psi:adele->complex`;
    `\z:adele. (f:adele->complex)(ring_mul (adele_ring k) ry z)`;
    `x:adele`] ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE) THEN
  ASM_SIMP_TAC[CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "pe"))) THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\a:A. (f:adele->complex)
           (ring_mul (adele_ring k) ry
             (ring_add (adele_ring k) x (adele_map k a)))`]
   THSM_USUM_NORM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC USUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum u (\a:A. inv(y pow CARD(complex_embeddings (k:A
    ring))) * norm((ft:adele->complex) (ring_mul (adele_ring k) (adele_map k
    a) (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
    ring_1(finite_adele_ring (ring_of_integers k))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`;
      `ring_mul (adele_ring k) (adele_map k (a:A)) x`]
     ADELIC_ADDITIVE_CHARACTER_NORM) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_MUL_RID] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`; `psi:adele->complex`;
      `f:adele->complex`; `y:real`; `adele_map k (a:A)`]
     CBDRST_FOURIER_SCALAR_IDELE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
      REAL_ABS_INV; REAL_ABS_POW];
    REWRITE_TAC[SUM_LMUL] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_POW_LE;
      REAL_INV_1_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Large scales: the Gaussian majorant only decreases.                       *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_SCALE_LE = prove
 (`!(k:A ring) c y hval (s1:(A->complex)->complex) s2.
     number_field k /\ &0 < c /\ &1 <= y /\ &0 <= hval /\
     (!e. e IN complex_embeddings k ==> s2 e = s1 e * Cx y)
     ==> exp(--c * sum (complex_embeddings k) (\e. norm(s2 e) pow 2)) * hval
         <= exp(--c * sum (complex_embeddings k) (\e. norm(s1 e) pow 2)) *
            hval`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_ARITH `--c * a <= --c * b <=> c * b <=
    c * a`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The lattice sums of a Gaussian majorant at the scalar ideles.             *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_LATTICE_SUM_SCALAR_BOUND = prove
 (`!(k:A ring) c h.
     number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> ?b. &0 <= b /\
             !x y t.
               x IN ring_carrier(adele_ring k) /\ &0 < y /\
               FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a.
                     exp(--c * sum (complex_embeddings k)
                          (\e. norm(FST(ring_mul (adele_ring k)
                                 (ring_add (adele_ring k) (adele_map k a) x)
                                 (RESTRICTION (complex_embeddings k)
                                    (\e:A->complex. Cx y),
                                  ring_1(finite_adele_ring
                                          (ring_of_integers k)))) e)
                               pow 2)) *
                     h(SND(ring_mul (adele_ring k)
                            (ring_add (adele_ring k) (adele_map k a) x)
                            (RESTRICTION (complex_embeddings k)
                               (\e:A->complex. Cx y),
                             ring_1(finite_adele_ring
                                     (ring_of_integers k))))))
                   <= b * (&1 + inv(y pow CARD(complex_embeddings k)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `gf = \z:adele.
           Cx(exp(--c * sum (complex_embeddings (k:A ring))
                            (\e. norm(FST z e) pow 2)) *
              h(SND z))` THEN
  SUBGOAL_THEN `(gf:adele->complex) IN adelic_schwartz_bruhat k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CBDRST_GAUSSIAN_MAJORANT_SCHWARTZ_BRUHAT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:adele.
      norm((gf:adele->complex) z) =
      exp(--c * sum (complex_embeddings (k:A ring))
                    (\e. norm(FST z e) pow 2)) *
      h(SND z)`
  (LABEL_TAC "gn") THENL
   [ASM_SMT_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP; REAL_ABS_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:adele. Cx(norm((gf:adele->complex) z)) = gf z`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gf:adele->complex`]
    CBDRST_POISSON_SCALE_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gf:adele->complex`]
    ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "big")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small"))) THEN
  EXISTS_TAC `abs b1 + b2` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv(y pow CARD(complex_embeddings (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN t ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `&1 <= y \/ y <= &1`) THENL
   [TRANS_TAC REAL_LE_TRANS `b1:real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `b1 <= bx /\ &0 <= bx * i ==> b1 <= bx * (&1 + i)`) THEN
      ASM_SMT_TAC[REAL_LE_MUL]] THEN
    TRANS_TAC REAL_LE_TRANS `sum t (\a:A. exp(--c * sum (complex_embeddings k)
      (\e. norm(FST(ring_add (adele_ring k) x (adele_map k a)) e) pow 2)) *
      h(SND(ring_add (adele_ring k) x (adele_map k a))))` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "big" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k) x (adele_map k (a:A)) =
      ring_add (adele_ring k) (adele_map k a) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k) (adele_map k (a:A)) x IN
      ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    ABBREV_TAC `z:adele = ring_add (adele_ring k) (adele_map k (a:A)) x` THEN
    ASM_SIMP_TAC[CBDRST_SCALAR_IDELE_MUL] THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_SCALE_LE THEN
    EXISTS_TAC `y:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `b2 * inv(y pow CARD(complex_embeddings (k:A ring)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\a:A. exp(--c * sum (complex_embeddings k)
    (\e. norm(FST(ring_mul (adele_ring k) (RESTRICTION (complex_embeddings k)
    (\e:A->complex. Cx y), ring_1(finite_adele_ring(ring_of_integers k)))
    (ring_add (adele_ring k) x (adele_map k a))) e) pow 2)) * h(SND(ring_mul
    (adele_ring k) (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
    ring_1(finite_adele_ring(ring_of_integers k))) (ring_add (adele_ring k) x
    (adele_map k a)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_map k (a:A)`; `x:adele`;
    `(RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
      ring_1(finite_adele_ring(ring_of_integers (k:A ring)))):adele`]
   (RING_RULE
     `!r (p:A) q s.
        ring_mul r (ring_add r p q) s = ring_mul r s (ring_add r q p)`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every idele is a principal idele times a scalar idele times an element of *)
(* a fixed compact set (NORM_ONE_IDELE_COMPACT_COVER of FLT/ideles.ml).      *)
(* ------------------------------------------------------------------------- *)

let CBDRST_IDELE_DECOMPOSITION = prove
 (`!k:A ring.
     number_field k
     ==> ?w0. compact_in (idele_topology k) w0 /\
              !u. ring_unit (adele_ring k) u
                  ==> ?c0 w y.
                        ring_unit k c0 /\ w IN w0 /\ &0 < y /\
                        y pow CARD(complex_embeddings k) = idele_norm k u /\
                        w IN ring_carrier(adele_ring k) /\
                        u = ring_mul (adele_ring k)
                              (ring_mul (adele_ring k) (adele_map k c0)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k))))
                              w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w0:adele->bool` STRIP_ASSUME_TAC o
    MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
  EXISTS_TAC `w0:adele->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(complex_embeddings (k:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:adele`] IDELE_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k))) /\
    (idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k)))) pow
    CARD(complex_embeddings k) = idele_norm k u`
  MP_TAC THENL
   [ASM_SMT_TAC[RPOW_POS_LT; RPOW_POW; RPOW_RPOW; REAL_MUL_LINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k)))` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  MP_TAC(ISPECL [`k:A ring`; `inv y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ABBREV_TAC
   `ry:adele =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  ABBREV_TAC
   `ri:adele =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (ring_mul (adele_ring k) u (ri:adele)) /\
    idele_norm k (ring_mul (adele_ring k) u ri) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; IDELE_NORM_MUL; REAL_POW_INV; REAL_MUL_RINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (adele_ring k) u (ri:adele)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (ring_inv k (c1:A)))
                            (adele_map k c1) =
    ring_1(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_INV; RING_UNIT_IN_CARRIER;
     RING_MUL_LINV; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv k (c1:A)`;
    `ring_mul (adele_ring k) (adele_map k (c1:A))
       (ring_mul (adele_ring k) u (ri:adele))`; `y:real`] THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL; RING_UNIT_IN_CARRIER;
               APSB_ADELE_MAP_CARRIER] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (ring_inv k (c1:A))`;
    `adele_map k (c1:A)`; `ry:adele`; `ri:adele`; `u:adele`] (RING_RULE
     `!r (p:A) q s s' x.
        ring_mul r p q = ring_1 r /\ ring_mul r s s' = ring_1 r
        ==> x = ring_mul r (ring_mul r p s)
                  (ring_mul r q (ring_mul r x s'))`)) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; APSB_ADELE_MAP_CARRIER; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The sums over the nonzero principal adeles.                               *)
(*                                                                           *)
(* For a nonzero a of k at which the finite majorant does not vanish the     *)
(* product of the norm(e a) is bounded below (THSM_NORM_PRODUCT_LOWER_BOUND  *)
(* of FLT/thetasum.ml), so the sum of their squares is bounded below.        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_NONZERO_SQUARE_SUM_LOWER = prove
 (`!(k:A ring) h.
     number_field k /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> ?s0. &0 < s0 /\
              !a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  ~(h(finite_adele_map (ring_of_integers k,k) I a) = &0)
                  ==> s0 <= sum (complex_embeddings k)
                                (\e. norm(e a) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_NORM_PRODUCT_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nu"))) THEN
  ABBREV_TAC `q = min (&1) nu / &2` THEN
  SUBGOAL_THEN `&0 < q /\ q <= &1 /\ q < nu` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `q pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `!e:A->complex. e IN complex_embeddings k
                   ==> &0 <= norm(e (a:A)) /\ norm(e a) <= q`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_POS_LE; GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{e:A->complex}`; `complex_embeddings (k:A ring)`;
      `\e:A->complex. norm(e (a:A)) pow 2`] SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; REAL_LE_POW_2] THEN
    MP_TAC(ISPECL [`2`; `q:real`; `norm((e:A->complex) a)`]
      REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "nu" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `!p q nu. p <= q /\ q < nu ==> ~(nu <= p)`) THEN
  EXISTS_TAC `q:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product (complex_embeddings (k:A ring)) (\e. q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[PRODUCT_CONST] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                 CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* A Gaussian in y beats every power of y pow n, at both ends.               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_NORM_POWER_DECAY = prove
 (`!d n r. &0 < d /\ &1 <= r
           ==> ?bd. &0 <= bd /\
                    !y. &0 < y
                        ==> exp(--(d * y pow 2)) * (&1 + inv(y pow n))
                            <= bd * (y pow n) rpow (--r)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `m:num` (SPEC `r:real` REAL_ARCH_SIMPLE) THEN
  MP_TAC(SPECL [`d:real`; `n * m:num`] CBDRST_POW_GAUSS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bd0:real`) THEN
  EXISTS_TAC `&2 + &2 * abs bd0` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  SUBGOAL_THEN `&0 < y pow n` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < exp(--(d * y pow 2)) /\ exp(--(d * y pow 2)) <= &1`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_0; REAL_EXP_MONO_LE; REAL_LE_MUL;
     REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC `yn = y pow n` THEN
  ABBREV_TAC `ex = exp(--(d * y pow 2))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < yn rpow r` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + inv yn) * yn rpow r <= &2 + &2 * yn pow m`
  MP_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `&1 <= yn \/ yn <= &1`) THENL
     [TRANS_TAC REAL_LE_TRANS `&2 * yn pow m` THEN
      ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_INV_EQ; REAL_INV_LE_1;
        RPOW_POS_LE; RPOW_POW; RPOW_MONO_LE];
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
      SUBGOAL_THEN `yn rpow r <= yn` ASSUME_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
        ASM_SMT_TAC[RPOW_POW; RPOW_MONO_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `inv yn * yn rpow r <= &1` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_MUL_LINV];
        ALL_TAC] THEN
      MP_TAC(SPECL [`yn:real`; `m:num`] REAL_POW_LE) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; GSYM real_div] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_TRANS; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The majorant at a principal adele times a scalar idele, and the shape of  *)
(* a principal adele times a decomposed idele.                               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_SCALAR_PRINCIPAL = prove
 (`!(k:A ring) c h y a.
     number_field k /\ &0 < y /\ a IN ring_carrier k
     ==> exp(--c * sum (complex_embeddings k)
              (\e. norm(FST(ring_mul (adele_ring k) (adele_map k a)
                     (RESTRICTION (complex_embeddings k)
                        (\e:A->complex. Cx y),
                      ring_1(finite_adele_ring(ring_of_integers k)))) e)
                   pow 2)) *
         h(SND(ring_mul (adele_ring k) (adele_map k a)
                (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                 ring_1(finite_adele_ring(ring_of_integers k))))) =
         exp(--c * (y pow 2 * sum (complex_embeddings k)
                                  (\e. norm(e a) pow 2))) *
         h(finite_adele_map (ring_of_integers k,k) I a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`; `adele_map k (a:A)`]
    CBDRST_SCALAR_IDELE_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[adele_map; infinite_adele_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[SUM_LMUL;
    SUM_EQ; RESTRICTION; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL]);;

let CBDRST_IDELE_PRINCIPAL_SHAPE = prove
 (`!(k:A ring) a c0 (s:adele) w.
     number_field k /\ a IN ring_carrier k /\ c0 IN ring_carrier k /\
     s IN ring_carrier(adele_ring k) /\ w IN ring_carrier(adele_ring k)
     ==> ring_mul (adele_ring k) (adele_map k a)
           (ring_mul (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k c0) s) w) =
         ring_mul (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k (ring_mul k a c0)) s) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (a:A)`; `adele_map k (c0:A)`;
    `s:adele`; `w:adele`] (RING_RULE
     `!r (p:A) q s w.
        ring_mul r p (ring_mul r (ring_mul r q s) w) =
        ring_mul r (ring_mul r (ring_mul r p q) s) w`)) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* Arithmetic of the splitting of the Gaussian.                              *)

let CBDRST_GAUSS_SPLIT_ARITH = prove
 (`!c1 s0 y2 s hv.
     &0 < c1 /\ &0 <= y2 /\ &0 <= hv /\ (~(hv = &0) ==> s0 <= s)
     ==> exp(--c1 * (y2 * s)) * hv
         <= exp(--((c1 / &2 * s0) * y2)) *
            (exp(--(c1 / &2) * (y2 * s)) * hv)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `hv = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[GSYM REAL_EXP_ADD;
    REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(c1 / &2 * y2) * s0 <= (c1 / &2 * y2) * s
    ==> --c1 * (y2 * s) <=
        --((c1 / &2 * s0) * y2) + --(c1 / &2) * (y2 * s)`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]);;

let CBDRST_LMUL_SWAP_LE = prove
 (`!e b1 i bd rv.
     &0 <= b1 /\ e * i <= bd * rv ==> e * (b1 * i) <= (b1 * bd) * rv`,
  ASM_SMT_TAC[REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND = prove
 (`!(k:A ring) c h r.
     number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y)) /\
     &1 <= r
     ==> ?b. !u t.
            ring_unit (adele_ring k) u /\
            FINITE t /\ t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
            ==> sum t (\a.
                  exp(--c * sum (complex_embeddings k)
                       (\e. norm(FST(ring_mul (adele_ring k)
                              (adele_map k a) (u)) e) pow 2)) *
                  h(SND(ring_mul (adele_ring k) (adele_map k a) (u))))
                <= b * idele_norm k u rpow (--r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w0:adele->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")) o
   MATCH_MP CBDRST_IDELE_DECOMPOSITION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `h:finite_adele->real`; `w0:adele->bool`]
   THSM_MAJORANT_IDELE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `h1:finite_adele->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "maj")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h1:finite_adele->real`]
    CBDRST_NONZERO_SQUARE_SUM_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1 / &2`; `h1:finite_adele->real`]
    CBDRST_GAUSSIAN_LATTICE_SUM_SCALAR_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sca"))) THEN
  MP_TAC(SPECL
   [`c1 / &2 * s0`; `CARD(complex_embeddings (k:A ring))`; `r:real`]
   CBDRST_GAUSS_NORM_POWER_DECAY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcy"))) THEN
  EXISTS_TAC `b1 * bd:real` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "dec" (MP_TAC o SPEC `u:adele`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `w:adele`
   (X_CHOOSE_THEN `y:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))))) THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN t ==> a IN ring_carrier k /\ ~(a = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  (* the sums at the scalar idele, without translate *)
  SUBGOAL_THEN
   `!t':A->bool.
      FINITE t' /\ t' SUBSET ring_carrier k
      ==> sum t' (\a. exp(--(c1 / &2) *
                          (y pow 2 * sum (complex_embeddings k)
                                         (\e. norm(e a) pow 2))) *
                      h1(finite_adele_map (ring_of_integers k,k) I a))
          <= b1 * (&1 + inv(y pow CARD(complex_embeddings k)))`
  (LABEL_TAC "sc0") THENL
   [X_GEN_TAC `t':A->bool` THEN STRIP_TAC THEN
    USE_THEN "sca" (MP_TAC o SPECL
     [`ring_0(adele_ring (k:A ring))`; `y:real`; `t':A->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; APSB_ADELE_MAP_CARRIER;
      CBDRST_GAUSSIAN_SCALAR_PRINCIPAL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\a:A. exp(--((c1 / &2 * s0) * y pow 2)) *
    (exp(--(c1 / &2) * (y pow 2 * sum (complex_embeddings k) (\e. norm(e
    (ring_mul k a c0)) pow 2))) * h1(finite_adele_map (ring_of_integers k,k) I
    (ring_mul k a c0))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (a:A) c0 IN ring_carrier k /\
      ~(ring_mul k a c0 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_UNIT;
        FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a:A`; `c0:A`;
      `(RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
        ring_1(finite_adele_ring(ring_of_integers (k:A ring)))):adele`;
      `w:adele`] CBDRST_IDELE_PRINCIPAL_SHAPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `exp(--c1 * sum (complex_embeddings k) (\e.
      norm(FST(ring_mul (adele_ring k) (adele_map k (ring_mul k (a:A) c0))
      (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
      ring_1(finite_adele_ring(ring_of_integers k)))) e) pow 2)) *
      (h1:finite_adele->real) (SND(ring_mul (adele_ring k) (adele_map k
        (ring_mul k a
      c0)) (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
      ring_1(finite_adele_ring(ring_of_integers k)))))` THEN
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER;
      CBDRST_GAUSSIAN_SCALAR_PRINCIPAL; CBDRST_GAUSS_SPLIT_ARITH;
      REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC(ISPECL
   [`\a:A. ring_mul k a (c0:A)`;
    `\a:A. exp(--(c1 / &2) *
               (y pow 2 * sum (complex_embeddings (k:A ring))
                              (\e. norm(e a) pow 2))) *
           (h1:finite_adele->real)
           (finite_adele_map (ring_of_integers k,k) I a)`;
    `t:A->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c0:A`; `ring_inv k (c0:A)`; `a1:A`; `a2:A`]
     (RING_RULE
       `!r (c:A) ci p q.
          ring_mul r c ci = ring_1 r /\ ring_mul r p c = ring_mul r q c
          ==> p = q`)) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS `exp(--((c1 / &2 * s0) * y pow 2)) * (b1 * (&1 +
    inv(y pow CARD(complex_embeddings (k:A ring)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; FINITE_IMAGE;
      SUBSET; FORALL_IN_IMAGE; RING_MUL];
    ASM_SMT_TAC[CBDRST_LMUL_SWAP_LE]]);;

(* ========================================================================= *)
(* A Schwartz function of a mixed shape times a character of the mixed       *)
(* space; the sum of an adelic Schwartz-Bruhat function over k; the Fourier  *)
(* transform of a function composed with an idele.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function of mixed_shape_schwartz times a character of the mixed space.  *)
(* These thirteen lemmas belong to the copy of local lemmas of               *)
(* FLT/adelicinversion.ml that is described at the head of the section       *)
(* on the Fourier transform of the Gaussian below, which uses the last of    *)
(* them; they are read with the numeral priorities of that copy.             *)
(* ------------------------------------------------------------------------- *)

prioritize_complex();;
prioritize_num();;
prioritize_int();;
prioritize_real();;

let CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT = prove
 (`!(c:complex) (f:real^1->complex) f' x.
     (f has_vector_derivative f') (at x)
     ==> ((\t. c * f t) has_vector_derivative c * f') (at x)`,
  (* Multivariate/canal.ml *)
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL);;

let CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE);;

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The sum of an adelic Schwartz-Bruhat function over k.                     *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PRINCIPAL_SUMMABLE = prove
 (`!(k:A ring) (f:adele->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  MP_TAC(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (MP_TAC o SPEC `ring_0(adele_ring (k:A ring))`)) THEN
  REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  EXISTS_TAC `b:real` THEN ASM_SMT_TAC[SUM_EQ; APSB_ADELE_MAP_CARRIER;
    RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a function composed with an idele.               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_FOURIER_IDELE_SCALE = prove
 (`!(k:A ring) m (psi:adele->complex) (f:adele->complex) u w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     ring_unit (adele_ring k) u /\ w IN ring_carrier(adele_ring k)
     ==> measure_integral m
          (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               f(ring_mul (adele_ring k) u v)) =
         Cx(inv(idele_norm k u)) *
         measure_integral m
          (\v. psi(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v
                   (ring_mul (adele_ring k) w (ring_inv (adele_ring k) u)))) *
               f v)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT;
    HAAR_MODULUS_ADELE_MUL] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ring_inv (adele_ring k) (u:adele)) w =
    ring_mul (adele_ring k) w (ring_inv (adele_ring k) u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    REFL_TAC]);;

(* ========================================================================= *)
(* The Fourier transform of the Gaussian on a mixed shape.                   *)
(*                                                                           *)
(* The next block of lemmas, with the prefix CBDRST_, shows that for every   *)
(* Haar measure of a mixed shape the Fourier transform of exp(--(pi * Q)) is *)
(* a positive constant times exp(--(pi * Q)) (CBDRST_MSI_FT_GAU_C). Its      *)
(* lemmas as far as CBDRST_MIXED_FOURIER_TOWER_DUAL are a COPY, renamed, of  *)
(* local lemmas of the proof of MIXED_SHAPE_FOURIER_SCHWARTZ in              *)
(* FLT/adelicinversion.ml. The text is read with the numeral priorities of   *)
(* that file (real, int, num, complex). Two more lemmas of the copy,         *)
(* CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT and                          *)
(* CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL, stand above. CBDRST_MSI_GAU_PATH  *)
(* and CBDRST_MSI_GAU_SCHWARTZ are the instances a = pi, b = 2 pi of         *)
(* CBDRST_GAUSS_LINE_DERIV and MIXED_SHAPE_SCHWARTZ_GAUSSIAN above.          *)
(* ========================================================================= *)

prioritize_complex();;
prioritize_num();;
prioritize_int();;
prioritize_real();;

(* A pair of restrictions lies in the carrier of the mixed shape.            *)

let CBDRST_MIXED_SHAPE_RESTRICTION = prove
 (`!(rpl:I->bool) (cpl:I->bool) f g.
     (RESTRICTION rpl f,RESTRICTION cpl g) IN
     ring_carrier(mixed_shape_ring rpl cpl)`,
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
              IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar gvf.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)))
                (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
   mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
   ==> continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclidean) gvf /\
       measure_integrable mhaar gvf`,
  MATCH_ACCEPT_TAC
   MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE);;

let CBDRST_MIXED_SCHWARTZ_LINEAR_MUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) gvf e.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
       (rpl:I->bool) (cpl:I->bool) gvf /\
   e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
        (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
                sum ((cpl:I->bool))
                    (\v. &2 * Re(SND x v * SND e v))) * gvf x)`,
  MATCH_ACCEPT_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_LINEAR_MUL);;

let CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:mixed_point measure_space)
   (gvf:mixed_point->complex)
     (y:mixed_point)
       (e:mixed_point).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
     (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf /\ e IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> ((\t. measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
       ((rpl:I->bool)) (\v. FST
         (y:mixed_point) v + drop t * FST
           (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (RESTRICTION ((rpl:I->bool)) (\v. FST
           (y:mixed_point) v + drop t * FST
             (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v))))) * gvf x)) has_vector_derivative
        measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
          ((rpl:I->bool)) (\v. FST x v * FST
            (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:mixed_point) v))))) * (--(Cx(&2 * pi)
           * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
             (e:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (e:mixed_point) v)))) * gvf x))) (at (vec
           0))`,
  MATCH_ACCEPT_TAC
   MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE);;

let CBDRST_MIXED_FOURIER_TOWER_DUAL = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar (gvf:mixed_point->complex)
   (d:mixed_point list->mixed_point->complex)
       (e:mixed_point)
       (y:mixed_point).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
     (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
   d [] = gvf /\
   (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       /\ x IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
        (x:mixed_point) v + drop t * FST
          (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool))
      ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
        <= b) /\
          (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
            x) <= b)) /\
   e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST
       (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:mixed_point) v))))) * d [e] x) =
       Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST e
         v * FST (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:mixed_point) v))) * measure_integral
           mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
             FST
               x v * FST
               (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:mixed_point) v))))) * gvf x)`,
  MATCH_ACCEPT_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TOWER_DUAL);;

let CBDRST_MSI_GAU_PATH = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) e.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
     ==> ((\t. (\y:mixed_point.
                 Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v
                   pow 2) +
                                 sum ((cpl:I->bool))
                                     (\v. &2 * norm(SND y v) pow 2))))))
               (RESTRICTION ((rpl:I->bool))
                  (\v. FST x v + drop t * FST e v),
                RESTRICTION ((cpl:I->bool))
                  (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative
          (Cx(--(&2 * pi) *
              (sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
               sum ((cpl:I->bool))
                   (\v. &2 * Re(SND x v * cnj(SND e v))))) *
           Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2) +
                           sum ((cpl:I->bool))
                               (\v. &2 * norm(SND x v) pow 2)))))))
         (at (vec 0))`,
  REWRITE_TAC[mixed_shape_admissible] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rpl:I->bool`; `cpl:I->bool`; `pi`; `&2 * pi`;
    `x:mixed_point`; `e:mixed_point`] CBDRST_GAUSS_LINE_DERIV) THEN
  ASM_REWRITE_TAC[SUM_LMUL; GSYM CX_NEG] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ABS_TAC THEN REPEAT AP_TERM_TAC THEN REAL_ARITH_TAC;
    BINOP_TAC THEN REPEAT AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let CBDRST_MSI_GAU_SCHWARTZ = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
   (\y:mixed_point. Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST y v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))`,
  REWRITE_TAC[mixed_shape_admissible] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `pi`; `&2 * pi`]
    MIXED_SHAPE_SCHWARTZ_GAUSSIAN) THEN
  ASM_SIMP_TAC[PI_POS; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; REAL_ADD_LDISTRIB;
    SUM_LMUL; REAL_MUL_AC]);;

let CBDRST_MSI_CJ = prove
 (`!(rpl:I->bool) (cpl:I->bool) (e:mixed_point). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
   (!x:mixed_point. (sum ((rpl:I->bool)) (\v. FST x v * FST (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v))) = (sum
   ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND e v))))) /\
   (!y:mixed_point. (sum ((rpl:I->bool)) (\v. FST (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v * SND y v))) = (sum
   ((rpl:I->bool)) (\v. FST y v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND y v * cnj(SND e v))))) /\
   (!x:mixed_point. (sum ((rpl:I->bool)) (\v. FST x v * FST (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND (FST
   (e:mixed_point),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v)))) = (sum
   ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[IN_CROSS];
    GEN_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[SUM_EQ; RESTRICTION];
    GEN_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION; REAL_MUL_SYM;
      COMPLEX_MUL_SYM];
    ASM_SIMP_TAC[RESTRICTION; CNJ_CNJ]]);;

let CBDRST_MSI_GAU_TOWER = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:mixed_point list->mixed_point->complex).
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ d [] =
   (\y:mixed_point. Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST y v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))) /\ (!l
   (e:mixed_point)
   (x:mixed_point). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ x IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t. d l
       (RESTRICTION
   ((rpl:I->bool)) (\v. FST x v + drop t * FST e v),
   RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e
   v))) has_vector_derivative d (CONS e l) x) (at (vec 0))) ==>
   !(e:mixed_point)
   (x:mixed_point). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ x IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> d [e] x =
       Cx(--(&2 * pi) *
   (sum ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND e v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:mixed_point list`; `e:mixed_point`;
    `x:mixed_point`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_GAU_PATH) THEN
    ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[VECTOR_DERIVATIVE_UNIQUE_AT]);;

let CBDRST_MSI_FT_DERIV = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:mixed_point measure_space)
   (y:mixed_point)
   (e:mixed_point). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:mixed_point measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t.
       measure_integral mhaar
   (\x:mixed_point. cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
   ((rpl:I->bool)) (\v. FST y v + drop t * FST e v),
   RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) * SND e
   v)) v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
   (RESTRICTION ((rpl:I->bool)) (\v. FST y v + drop t * FST
   e v), RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
   SND e v)) v))))) * Cx(exp(--(pi * (sum ((rpl:I->bool))
   (\v. FST x v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND x
   v) pow 2))))))) has_vector_derivative (Cx(--(&2 * pi) * (sum
   ((rpl:I->bool)) (\v. FST y v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND y v * cnj(SND e v))))) *
   measure_integral mhaar (\x:mixed_point.
   cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
   FST x v * FST y v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v
   * SND y v))))) * Cx(exp(--(pi * (sum ((rpl:I->bool))
   (\v. FST x v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND x
   v) pow 2)))))))) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mhaar:mixed_point measure_space) =
    ring_carrier(mixed_shape_ring rpl cpl)` ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE];
     ALL_TAC] THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_GAU_SCHWARTZ) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:mixed_point measure_space`;
    `(\y:mixed_point. Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2) +
      sum cpl (\v. &2 * norm(SND y v) pow 2))))))`; `y:mixed_point`;
    `e:mixed_point`]
    CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `!f (a:complex) b n. a = b ==> (f
    has_vector_derivative a) n ==> (f has_vector_derivative b) n`) THEN
  UNDISCH_TAC `mixed_shape_schwartz rpl cpl (\y:mixed_point.
    Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2) + sum cpl (\v. &2 * norm(SND y
    v) pow 2))))))` THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN `(d:mixed_point list->mixed_point->complex)`
        STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_CJ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_GAU_TOWER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:mixed_point measure_space`;
    `(\y:mixed_point. Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2) +
      sum cpl (\v. &2 * norm(SND y v) pow 2))))))`;
    `(d:mixed_point list->mixed_point->complex)`; `(FST
      (e:mixed_point),RESTRICTION cpl (\v. cnj(SND e v)))`; `y:mixed_point`]
    CBDRST_MIXED_FOURIER_TOWER_DUAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  TRANS_TAC EQ_TRANS `measure_integral mhaar (\x:mixed_point. ii *
    (cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST y v) + sum cpl
    (\v. &2 * Re(SND x v * SND y v))))) * d [(FST
    (e:mixed_point),RESTRICTION cpl (\v. cnj(SND e v)))]
    x))` THEN CONJ_TAC THENL
   [
   MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:mixed_point->complex) gvf. (!x. x IN measure_carrier m
       ==> f x = gvf x) ==> measure_integral m f = measure_integral m
       gvf`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
      MATCH_MP_TAC(prove(`!evf T G ddv. ddv = Cx(--(&2 * pi) * T) * G ==> evf *
        --(Cx(&2 * pi) * ii * Cx T) * G = ii * evf * ddv`,
      REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_MUL;
        CX_NEG] THEN CONV_TAC COMPLEX_RING)) THEN
    ASM_SIMP_TAC[];

    ASM_REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; CX_MUL; CX_NEG;
      COMPLEX_MUL_ASSOC] THEN
    CONV_TAC COMPLEX_RING]);;

let CBDRST_MSI_ODE = prove
 (`!(gvf:real^1->complex) (Q:real).
     (!s. (gvf has_vector_derivative (Cx(--(&2 * pi) * drop s * Q) * gvf s))
       (at
       s))
     ==> !s. gvf s = gvf (vec 0) * Cx(exp(--(pi * drop s pow 2 * Q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real^1. gvf s * cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)`;
                 `(:real^1)`] HAS_DERIVATIVE_ZERO_CONSTANT) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:real^1` THEN
    SUBGOAL_THEN `(\h:real^1. vec 0:complex) = (\h. drop h % vec 0)`
      SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_RZERO]; ALL_TAC] THEN
    REWRITE_TAC[GSYM has_vector_derivative] THEN
    SUBGOAL_THEN
     `vec 0:complex = gvf s * (Cx(&2) * Cx pi * Cx(drop s) * Cx Q * cexp(Cx pi
       * Cx(drop s) pow 2 * Cx Q)) + (Cx(--(&2 * pi) * drop s * Q) * gvf s) *
       cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_NEG; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
       ALL_TAC] THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `gvf:real^1->complex`;
                   `\s:real^1. cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)`;
                   `Cx(--(&2 * pi) * drop s * Q) * gvf s`;
                   `Cx(&2) * Cx pi * Cx(drop s) * Cx Q * cexp(Cx pi * Cx(drop
                     s) pow 2 * Cx Q)`;
                   `s:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `(\s:real^1. cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)) =
                  (\s. (\z. cexp(Cx pi * z pow 2 * Cx Q)) (Cx(drop s)))`
    SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:real^1`) THEN FIRST_X_ASSUM(MP_TAC o SPEC
      `vec 0:real^1`) THEN
    REWRITE_TAC[DROP_VEC; COMPLEX_POW_2; COMPLEX_MUL_LZERO;
      COMPLEX_MUL_RZERO; CEXP_0;
                COMPLEX_MUL_RID] THEN
    ASM_SMT_TAC[CX_EXP; CX_NEG; CX_MUL; COMPLEX_MUL_ASSOC;
      CEXP_NEG_RMUL; COMPLEX_MUL_RID]]);;

let CBDRST_MSI_VD_SHIFT = prove
 (`!(f:real^1->complex) f' s.
     ((\t. f(s + t)) has_vector_derivative f') (at (vec 0))
     ==> (f has_vector_derivative f') (at s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
  ONCE_REWRITE_TAC[LIM_AT_ZERO] THEN
  REWRITE_TAC[VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_ADD_SUB]);;

let CBDRST_MSI_FT_LINE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:mixed_point measure_space)
   (y:mixed_point). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:mixed_point measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> !s:real^1.
       measure_integral
   mhaar (\x:mixed_point. cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
   ((rpl:I->bool)) (\v. drop(s) * FST
   (y:mixed_point) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
   ((rpl:I->bool)) (\v. drop(s) * FST
   (y:mixed_point) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) =
   measure_integral mhaar (\x:mixed_point.
   cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
   FST x v * FST (RESTRICTION ((rpl:I->bool)) (\v. drop(vec
   0) * FST (y:mixed_point) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
   ((rpl:I->bool)) (\v. drop(vec 0) * FST
   (y:mixed_point) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) *
   Cx(exp(--(pi * drop s pow 2 * (sum ((rpl:I->bool)) (\v.
   FST y v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v)
   pow 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real^1. measure_integral mhaar (\x:mixed_point.
    cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST (RESTRICTION rpl
    (\v. drop(s) * FST y v), RESTRICTION cpl (\v. Cx(drop(s)) * SND y v)) v) +
    sum cpl (\v. &2 * Re(SND x v * SND (RESTRICTION rpl (\v. drop(s) * FST y
    v), RESTRICTION cpl (\v. Cx(drop(s)) * SND y v)) v))))) * Cx(exp(--(pi *
    (sum rpl (\v. FST x v pow 2) + sum cpl (\v. &2 * norm(SND x v) pow
    2))))))`;
    `(sum rpl (\v. FST (y:mixed_point) v pow 2) + sum cpl (\v. &2 *
      norm(SND y v) pow 2))`] CBDRST_MSI_ODE) THEN
    BETA_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `s:real^1` THEN MATCH_MP_TAC
    CBDRST_MSI_VD_SHIFT THEN BETA_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:mixed_point measure_space`; `(RESTRICTION rpl (\v.
      drop(s) * FST (y:mixed_point) v), RESTRICTION cpl (\v.
      Cx(drop(s)) * SND y v))`; `y:mixed_point`] CBDRST_MSI_FT_DERIV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CBDRST_MIXED_SHAPE_RESTRICTION];
    ALL_TAC] THEN
  PURE_REWRITE_TAC[prove(`!t:real^1. (RESTRICTION rpl (\v. FST (RESTRICTION rpl
    (\v. drop(s) * FST (y:mixed_point) v), RESTRICTION cpl (\v.
    Cx(drop(s)) * SND y v)) v + drop t * FST y v), RESTRICTION cpl (\v. SND
    (RESTRICTION rpl (\v. drop(s) * FST y v), RESTRICTION cpl (\v. Cx(drop(s))
    * SND y v)) v + Cx(drop t) * SND y v)) = (RESTRICTION rpl (\v. drop(s + t)
    * FST y v), RESTRICTION cpl (\v. Cx(drop(s + t)) * SND y v))`,
    GEN_TAC THEN SIMP_TAC[PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION;
      DROP_ADD; CX_ADD; REAL_ADD_RDISTRIB; COMPLEX_ADD_RDISTRIB])] THEN
  PURE_REWRITE_TAC[prove(`(sum rpl (\v. FST (RESTRICTION rpl (\v. drop(s) * FST
    (y:mixed_point) v), RESTRICTION cpl (\v. Cx(drop(s)) * SND y v))
    v * FST y v) + sum cpl (\v. &2 * Re(SND (RESTRICTION rpl (\v. drop(s) * FST
    y v), RESTRICTION cpl (\v. Cx(drop(s)) * SND y v)) v * cnj(SND y v)))) =
    drop s * (sum rpl (\v. FST y v pow 2) + sum cpl (\v. &2 * norm(SND y v) pow
    2))`,
    REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN BINOP_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[RESTRICTION; GSYM COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM
      CX_POW; GSYM CX_MUL; RE_CX] THEN REPEAT STRIP_TAC THEN
      REAL_ARITH_TAC)] THEN
  DISCH_THEN ACCEPT_TAC);;

let CBDRST_MSI_FT_GAU = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:mixed_point measure_space)
   (y:mixed_point). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:mixed_point measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
       measure_integral mhaar
   (\x:mixed_point. cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) =
   measure_integral mhaar (\x:mixed_point.
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CBDRST_MSI_FT_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC
    `lift(&1)`)] THEN
  PURE_REWRITE_TAC[MP (SPEC `y:mixed_point`
    (prove(`!y:mixed_point. y IN ring_carrier(mixed_shape_ring rpl
      cpl) ==> (RESTRICTION rpl (\v. drop(lift(&1)) * FST y v), RESTRICTION cpl
      (\v. Cx(drop(lift(&1))) * SND y v)) = y`,
      SIMP_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
        REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
        IN_ELIM_THM; IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
        PAIR_EQ; RESTRICTION_UNIQUE; LIFT_DROP; REAL_MUL_LID;
        COMPLEX_MUL_LID])))
    (ASSUME `y IN ring_carrier(mixed_shape_ring (rpl:I->bool) cpl)`)] THEN
  PURE_REWRITE_TAC[prove(`measure_integral mhaar (\x:mixed_point.
    cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST (RESTRICTION rpl
    (\v. drop(vec 0) * FST y v), RESTRICTION cpl (\v. Cx(drop(vec 0)) * SND y
    v)) v) + sum cpl (\v. &2 * Re(SND x v * SND (RESTRICTION rpl (\v. drop(vec
    0) * FST y v), RESTRICTION cpl (\v. Cx(drop(vec 0)) * SND y v)) v))))) *
    Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) + sum cpl (\v. &2 * norm(SND x
    v) pow 2)))))) = measure_integral mhaar (\x:mixed_point.
    Cx(exp(--(pi * (sum rpl (\v. FST x v pow 2) + sum cpl (\v. &2 * norm(SND x
    v) pow 2))))))`,
    AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[DROP_VEC] THEN
    SUBGOAL_THEN `sum rpl (\v. FST (x:mixed_point) v * RESTRICTION
      rpl (\v. &0 * FST y v) v) + sum cpl (\v. &2 * Re(SND x v * RESTRICTION
      cpl (\v. Cx(&0) * SND y v) v)) = &0` (fun th ->
      REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC(REAL_ARITH `a = &0 /\ b = &0 ==> a + b = &0`) THEN
       ASM_SIMP_TAC[SUM_EQ_0; RESTRICTION; REAL_MUL_LZERO; REAL_MUL_RZERO;
         COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; RE_CX];
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
        COMPLEX_MUL_LID]])] THEN
  REWRITE_TAC[LIFT_DROP; REAL_POW_ONE; REAL_MUL_LID]);;

let CBDRST_MSI_INT_POS = prove
   (`!(m:A measure_space) (gvf:A->real) u c.
       measure_real_integrable m gvf /\
       (!x. x IN measure_carrier m ==> &0 <= gvf x) /\
       u IN measure_finite m /\ u SUBSET measure_carrier m /\
       ~measure_null m u /\ &0 < c /\ (!x. x IN u ==> c <= gvf x)
       ==> &0 < measure_real_integral m gvf`,
  MATCH_ACCEPT_TAC
  EXISTS_CONTINUOUS_INTEGRAL_SUBGROUP_MUL_EQ_ONE_OF_SHIFT_INVARIANT_INT_POS);;

let CBDRST_MSI_INT_POS_STRICT = prove
 (`!(m:A measure_space) (gvf:A->real).
     measure_real_integrable m gvf /\ (!x. x IN measure_carrier m ==> &0 < gvf
       x)
       /\
     ~measure_null m (measure_carrier m)
     ==> &0 < measure_real_integral m gvf`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. ~measure_null m {x | x IN measure_carrier m /\ inv(&n +
    &1) < (gvf:A->real) x}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n. {x | x IN measure_carrier m /\ inv(&n + &1) <
                     (gvf:A->real) x}`]
      MEASURE_NULL_COUNTABLE_UNIONS) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `UNIONS {{x | x IN measure_carrier m /\ inv(&n + &1) <
      (gvf:A->real) x} |
                          n IN (:num)} = measure_carrier m` (fun th ->
                            ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; EXTENSION; IN_ELIM_THM;
      IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `!x. x IN measure_carrier m ==> &0 < (gvf:A->real) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN ASM_SMT_TAC[REAL_LE_INV2];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_MSI_INT_POS THEN
  MAP_EVERY EXISTS_TAC [`{x | x IN measure_carrier m /\ inv(&n + &1) <
    (gvf:A->real) x}`; `inv(&n + &1)`] THEN
  ASM_SIMP_TAC[MEASURE_REAL_MARKOV_POS; REAL_LT_INV_EQ; REAL_ARITH `!n. &0 <
    &n + (&1:real)`; SUBSET;
               IN_ELIM_THM; REAL_LT_IMP_LE]);;

let CBDRST_MSI_FT_GAU_C = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:mixed_point measure_space).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
           (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
   (mhaar:mixed_point measure_space) ==> ?c:real. &0
   < (c:real) /\ !y:mixed_point. y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
       measure_integral mhaar
   (\x:mixed_point. cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) = Cx
   c * Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v pow
   2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `measure_real_integral mhaar (\x:mixed_point. exp(--(pi
    * (sum rpl (\v. FST x v pow 2) + sum cpl (\v. &2 * norm(SND x v) pow
    2)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDRST_MSI_INT_POS_STRICT THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
       `(mhaar:mixed_point measure_space)`;
       `(\y:mixed_point. Cx(exp(--(pi * (sum rpl (\v. FST y v pow 2)
         + sum cpl (\v. &2 * norm(SND y v) pow 2))))))`]
       CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
      ASM_SIMP_TAC[CBDRST_MSI_GAU_SCHWARTZ; measure_integrable;
        DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT2) THEN
      REWRITE_TAC[ARITH; GSYM RE_DEF; RE_CX];
      REWRITE_TAC[REAL_EXP_POS_LT];
      ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE;
        RING_ADDITIVE_GROUP]];
    ASM_SIMP_TAC[CBDRST_MSI_FT_GAU; MEASURE_INTEGRAL_CX]]);;

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
(* ------------------------------------------------------------------------- *)
(* A function of a Schwartz-Bruhat function that fixes 0 is Schwartz-Bruhat. *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_POSTCOMPOSE = prove
 (`!(top:A topology) h (p:complex->complex).
     schwartz_bruhat top h /\ p(Cx(&0)) = Cx(&0)
     ==> schwartz_bruhat top (\y. p(h y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{c:complex | (p:complex->complex) c IN s}`)
    THEN REWRITE_TAC[IN_ELIM_THM];
    ASM_SMT_TAC[CLOSED_COMPACT_IN; CLOSED_IN_CLOSURE_OF; CLOSURE_OF_MONO]]);;

remove_type_abbrev "rst_ms";;

the_interface := cbd_rs_lattice_saved_interface;;
type_invention_error := cbd_rs_lattice_saved_tie;;
