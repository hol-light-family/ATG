(* ========================================================================= *)
(* Adelic Schwartz functions: pure tensors and the adelic Schwartz-Bruhat    *)
(* space (adelic Fourier analysis). For a ring k, mixed_schwartz k g says    *)
(* that g is a Schwartz function on the mixed space of k (the product of R   *)
(* over the real places and C over the complex places,                       *)
(* FLT/infinite_adele_mixed.ml): an explicit family of iterated directional  *)
(* derivatives along mixed-space vectors, each with polynomial decay bounds  *)
(* in every coordinate, modelled on the schwartz of                          *)
(* Autoformalization/fourier_transform.ml. adelic_pure_tensor k f says that  *)
(* f(x) = g(x_inf) * h(x_fin) on the adeles of k, with g mixed_schwartz and  *)
(* h a schwartz_bruhat function (FLT/tatelocal_fourier.ml) for the finite    *)
(* adele topology. adelic_schwartz_bruhat k (the complex span of the pure    *)
(* tensors) is the least set of functions containing the pure tensors and 0  *)
(* and closed under sums and complex multiples (new_inductive_set).          *)
(* SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC: schwartz_bruhat is preserved by     *)
(* composition with a self-homeomorphism. ADELIC_PURE_TENSOR_TRANSLATE: for  *)
(* a number field k and an adele y, the translate x -> f(x + y) of a pure    *)
(* tensor f is a pure tensor. ADELIC_PURE_TENSOR_MUL_UNIT: for an idele y (a *)
(* unit of the adele ring), x -> f(y * x) of a pure tensor is a pure tensor  *)
(* (scale both factors; multiplication by a unit is a homeomorphism).        *)
(* ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT: the adelic                               *)
(* Schwartz-Bruhat space is stable under x -> f(y * x) for an idele y.       *)
(* MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE: for a number field k, a        *)
(* mixed-space Schwartz function g, a point x of the mixed space and an      *)
(* injective enumeration E of the ring of integers of k, the norms of the    *)
(* translates g(x + a), a = E n, are summable over n (the weight prod_v      *)
(* (1+v(a))^(-N), exponent -2N at the complex places, is summable over the   *)
(* integers by MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND; Peetre's      *)
(* inequality at each place and the product decay of g give the comparison). *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 47 theorems of this file are kept.  *)

needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/tatelocal_fourier.ml";;

(* ------------------------------------------------------------------------- *)
(* Mixed-space Schwartz functions, pure tensors, adelic Schwartz-Bruhat.     *)
(* ------------------------------------------------------------------------- *)

let mixed_schwartz = new_definition
 `mixed_schwartz (k:A ring)
    (g:mixed_space_point->complex) <=>
    ?d:mixed_space_point list->
       mixed_space_point->complex.
      d [] = g /\
      (!l e x.
         e IN ring_carrier(mixed_space_ring k) /\
         x IN ring_carrier(mixed_space_ring k)
         ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                          (\v. FST x v + drop t * FST e v),
                        RESTRICTION (complex_infinite_places k)
                          (\v. SND x v + Cx(drop t) * SND e v)))
              has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
      (!l n v. ?b. !x.
         x IN ring_carrier(mixed_space_ring k)
         ==> (v IN real_infinite_places k
              ==> abs(FST x v) pow n * norm(d l x) <= b) /\
             (v IN complex_infinite_places k
              ==> norm(SND x v) pow n * norm(d l x) <= b))`;;

let mixed_shape_schwartz = new_definition
 `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
    (g:mixed_point->complex) <=>
    ?d:mixed_point list->mixed_point->complex.
      d [] = g /\
      (!l e x.
         e IN ring_carrier(mixed_shape_ring rpl cpl) /\
         x IN ring_carrier(mixed_shape_ring rpl cpl)
         ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
              has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
      (!l n v. ?b. !x.
         x IN ring_carrier(mixed_shape_ring rpl cpl)
         ==> (v IN rpl ==> abs(FST x v) pow n * norm(d l x) <= b) /\
             (v IN cpl ==> norm(SND x v) pow n * norm(d l x) <= b))`;;

let adelic_pure_tensor = new_definition
 `adelic_pure_tensor (k:A ring) f <=>
    ?g h. mixed_schwartz k g /\
          schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h /\
          !x. x IN ring_carrier(adele_ring k)
              ==> f x = g(mixed_space_map k (FST x)) * h(SND x)`;;

let ADELIC_SCHWARTZ_BRUHAT_RULES,ADELIC_SCHWARTZ_BRUHAT_INDUCT,
    ADELIC_SCHWARTZ_BRUHAT_CASES = new_inductive_set
 `(!f. adelic_pure_tensor (k:A ring) f ==> f IN adelic_schwartz_bruhat k) /\
  (\x. Cx(&0)) IN adelic_schwartz_bruhat k /\
  (!f g. f IN adelic_schwartz_bruhat k /\ g IN adelic_schwartz_bruhat k
         ==> (\x. f x + g x) IN adelic_schwartz_bruhat k) /\
  (!c f. f IN adelic_schwartz_bruhat k
         ==> (\x. c * f x) IN adelic_schwartz_bruhat k)`;;

(* ------------------------------------------------------------------------- *)
(* Summability of Schwartz translates over the integers.                     *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_SHAPE = prove
 (`!k:A ring.
     mixed_schwartz k =
     mixed_shape_schwartz (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[FUN_EQ_THM; mixed_schwartz; mixed_shape_schwartz;
              MIXED_SPACE_RING_SHAPE]);;

let MIXED_SCHWARTZ_AMGM_STEP = prove
 (`!a p h b D:real.
     &0 <= a /\ &0 <= p /\ &0 <= h /\ a pow 2 * h <= b /\ p pow 2 * h <= D
     ==> (a * p) * h <= b + D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `a pow 2 * h + p pow 2 * h:real` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `a - p:real` REAL_LE_POW_2) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PRODUCT_DECAY = prove
 (`!(c:B->C->real) (h:C->real) (P:C->bool).
     (!y. P y ==> &0 <= h y) /\ (?b. !y. P y ==> h y <= b)
     ==> !S. FINITE S
             ==> (!v y. v IN S /\ P y ==> &0 <= c v y) /\
                 (!v M. v IN S ==> ?b. !y. P y ==> c v y pow M * h y <= b)
                 ==> !M. ?D. !y. P y ==> product S (\v. c v y pow M) * h y <=
                     D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_CLAUSES; REAL_MUL_LID] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:B`; `u:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nn") (LABEL_TAC "pb")) THEN
  X_GEN_TAC `M:num` THEN REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `D:real` o SPEC `2 * (M:num)`) THEN
  USE_THEN "pb" (MP_TAC o SPECL [`w:B`; `2 * (M:num)`]) THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_THEN(X_CHOOSE_TAC `b':real`) THEN
  EXISTS_TAC `b' + D:real` THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN MATCH_MP_TAC MIXED_SCHWARTZ_AMGM_STEP THEN
  ASM_SIMP_TAC[REAL_POW_LE; PRODUCT_POS_LE; IN_INSERT] THEN
  REWRITE_TAC[REAL_POW_POW; ARITH_RULE `M * 2 = 2 * M`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_2; GSYM PRODUCT_MUL; GSYM REAL_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE `M + M = 2 * M`] THEN ASM_SMT_TAC[]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_ONE_PLUS_POW = prove
 (`!(t:real) M. &0 <= t ==> (&1 + t) pow M <= &2 pow M * (&1 + t pow M)`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `(t:real) <= &1 \/ &1 <= t`)
      THENL
   [TRANS_TAC REAL_LE_TRANS `(&2:real) pow M` THEN CONJ_TAC
       THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `(a:real) <= a * (&1 + x) <=> &0 <= a * x`;
        REAL_LE_MUL; REAL_POW_LE; REAL_POS]];
    TRANS_TAC REAL_LE_TRANS `(&2 * (t:real)) pow M` THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_MUL; REAL_POW_LE]]);;

(* Decay of a Schwartz function on a mixed space of shape (rpl,cpl) at one   *)
(* place and against the product of the weights of all places; the number   *)
(* field forms below are the instances at the infinite places.              *)
let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_AMGM_STEP = prove
 (`!a p h b D:real.
     &0 <= a /\ &0 <= p /\ &0 <= h /\ a pow 2 * h <= b /\ p pow 2 * h <= D
     ==> (a * p) * h <= b + D`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_AMGM_STEP);;

let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_PRODUCT_DECAY = prove
 (`!(c:B->C->real) (h:C->real) (P:C->bool).
     (!y. P y ==> &0 <= h y) /\ (?b. !y. P y ==> h y <= b)
     ==> !S. FINITE S
             ==> (!v y. v IN S /\ P y ==> &0 <= c v y) /\
                 (!v M. v IN S ==> ?b. !y. P y ==> c v y pow M * h y <= b)
                 ==> !M. ?D. !y. P y ==> product S (\v. c v y pow M) * h y <=
                     D`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PRODUCT_DECAY);;

let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_ONE_PLUS_POW = prove
 (`!(t:real) M. &0 <= t ==> (&1 + t) pow M <= &2 pow M * (&1 + t pow M)`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_ONE_PLUS_POW);;

let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_PLACE_DECAY =
  prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex).
     mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
     ==> (!v M. v IN (rpl:I->bool)
                ==> ?B. !y. y IN
                  ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                            ==> (&1 + abs(FST y v)) pow M * norm(g y) <= B) /\
         (!v M. v IN (cpl:I->bool)
                ==> ?B. !y. y IN
                  ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                            ==> (&1 + norm(SND y v)) pow M * norm(g y) <= B)`,
  REWRITE_TAC[mixed_shape_schwartz] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:mixed_point list-> mixed_point->complex`
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "dec")))) THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`v:I`; `M:num`] THEN DISCH_TAC THEN
  USE_THEN "dec" (MP_TAC o SPECL [`[]:mixed_point list`; `0:num`; `v:I`]) THEN
  REMOVE_THEN "dec" (MP_TAC o SPECL [`[]:mixed_point list`; `M:num`;
    `v:I`]) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  EXISTS_TAC `&2 pow M * ((b0:real) + b1)` THEN
  X_GEN_TAC `y:mixed_point` THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 pow M * (&1 + abs(FST
        (y:mixed_point) (v:I)) pow M)) *
                norm((d:mixed_point list->
                      mixed_point->complex) [] y)`;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 pow M * (&1 + norm(SND
        (y:mixed_point) (v:I)) pow M)) *
                norm((d:mixed_point list->
                      mixed_point->complex) [] y)`]
                          THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_RMUL THEN
     SIMP_TAC[NORM_POS_LE;
       MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_ONE_PLUS_POW;
              REAL_ABS_POS];
     REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
     SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
     REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
     MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_MESON_TAC[]]));;

let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_BOUNDED = prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex).
     mixed_shape_admissible rpl cpl /\ mixed_shape_schwartz rpl cpl g
     ==> ?b. !y. y IN ring_carrier(mixed_shape_ring rpl cpl)
                 ==> norm(g y) <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_admissible] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_PLACE_DECAY)
    THEN
  SUBGOAL_THEN `?v:I. v IN rpl \/ v IN cpl` MP_TAC THENL
   [ASM SET_TAC[]; STRIP_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPECL [`v:I`; `0:num`])
                             (MP_TAC o SPECL [`v:I`; `0:num`])) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[]);;

let MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_PRODUCT_DECAY =
  prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
       mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
     ==> !N. ?D. !y.
           y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
           ==> (product ((rpl:I->bool))
                  (\v. (&1 + abs(FST y v)) pow N) *
                product ((cpl:I->bool))
                  (\v. (&1 + norm(SND y v)) pow (2 * N))) * norm(g y) <= D`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    MIXED_SHAPE_ADMISSIBLE_FINITE o
              CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_BOUNDED) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_PLACE_DECAY o
              CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r") (LABEL_TAC "c")) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\v (y:mixed_point). &1 + abs(FST y v)`;
    `\y:mixed_point. norm((g:mixed_point->complex) y)`;
    `\y. y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`]
      MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_PRODUCT_DECAY)
        THEN
  MP_TAC(ISPECL [`\v (y:mixed_point). &1 + norm(SND y v)`;
    `\y:mixed_point. norm((g:mixed_point->complex) y)`;
    `\y. y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`]
      MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_PRODUCT_DECAY)
        THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  DISCH_THEN(MP_TAC o SPEC `(cpl:I->bool)`) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
  DISCH_THEN(X_CHOOSE_TAC `D2:real` o SPEC `4 * (N:num)`) THEN
  DISCH_THEN(MP_TAC o SPEC `(rpl:I->bool)`) THEN
  ASM_SIMP_TAC[REAL_ABS_POS; REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`]
    THEN
  DISCH_THEN(X_CHOOSE_TAC `D1:real` o SPEC `2 * (N:num)`) THEN
  EXISTS_TAC `D1 + D2:real` THEN
  X_GEN_TAC `y:mixed_point` THEN DISCH_TAC THEN
  MATCH_MP_TAC MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_AMGM_STEP THEN
  ASM_SIMP_TAC[NORM_POS_LE; PRODUCT_POS_LE; REAL_POW_LE; REAL_ABS_POS;
               REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`] THEN
  ASM_SIMP_TAC[REAL_POW_2; GSYM PRODUCT_MUL; GSYM REAL_POW_ADD] THEN
  REWRITE_TAC[ARITH_RULE `N + N = 2 * N /\ 2 * N + 2 * N = 4 * N`] THEN
  ASM_SMT_TAC[]);;

let FINITE_REAL_COMPLEX_INFINITE_PLACES = prove
 (`!k:A ring. number_field k
              ==> FINITE(real_infinite_places k) /\
                  FINITE(complex_infinite_places k)`,
  MATCH_ACCEPT_TAC FINITE_INFINITE_PLACES_REAL_COMPLEX);;

(* An infinite place takes nonnegative values.                               *)
let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_POS = prove
 (`!(k:A ring) v x. v IN infinite_places k ==> &0 <= v x`,
  ASM_SMT_TAC[infinite_places; IN_IMAGE; NORM_POS_LE]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_SCHWARTZ_PRODUCT_DECAY =
  prove
 (`!(k:A ring) g.
     number_field k /\ mixed_schwartz k g
     ==> !N. ?D. !y.
           y IN ring_carrier(mixed_space_ring k)
           ==> (product (real_infinite_places k)
                  (\v. (&1 + abs(FST y v)) pow N) *
                product (complex_infinite_places k)
                  (\v. (&1 + norm(SND y v)) pow (2 * N))) * norm(g y) <= D`,
  SIMP_TAC[MIXED_SCHWARTZ_SHAPE; MIXED_SPACE_RING_SHAPE; NUMBER_FIELD_MIXED_SHAPE;
    MIXED_SPACE_PAIR_FOURIER_DUAL_LATTICE_SUMMABLE_MPD_SCHWARTZ_PRODUCT_DECAY]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_MIXED_ADD_COORDS = prove
 (`!(k:A ring) x z v.
     (v IN real_infinite_places k
      ==> FST(ring_add (mixed_space_ring k) x z) v = FST x v + FST z v) /\
     (v IN complex_infinite_places k
      ==> SND(ring_add (mixed_space_ring k) x z) v = SND x v + SND z v)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; RESTRICTION]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PEETRE_REAL = prove
 (`!x r:real. &1 + abs r <= (&1 + abs x) * (&1 + abs(x + r))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`abs(x:real)`; `abs(x + r:real)`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PEETRE_COMPLEX = prove
 (`!w z:complex. &1 + norm z <= (&1 + norm w) * (&1 + norm(w + z))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`norm(w:complex)`; `norm(w + z:complex)`] REAL_LE_MUL) THEN
  REWRITE_TAC[NORM_POS_LE; REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB;
              REAL_MUL_LID; REAL_MUL_RID] THEN
  MP_TAC(NORM_ARITH `norm(z:complex) <= norm(w:complex) + norm(w + z)`) THEN
  REAL_ARITH_TAC);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_PEETRE =
  let tac0 =
   DISCH_TAC THEN
   SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
    [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET]; ALL_TAC] THEN
   DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
   FIRST_X_ASSUM(MP_TAC o BETA_RULE o C AP_THM `a:A`) THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   ASM_SIMP_TAC[MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_MIXED_ADD_COORDS;
                mixed_space_map; RESTRICTION;
                infinite_adele_map] in
  prove
 (`!(k:A ring) x a v.
     a IN ring_carrier k
     ==> (v IN real_infinite_places k
          ==> &1 + v a <=
              (&1 + abs(FST x v)) *
              (&1 + abs(FST(ring_add (mixed_space_ring k) x
                             (mixed_space_map k (infinite_adele_map k a)))
                                 v))) /\
         (v IN complex_infinite_places k
          ==> &1 + v a <=
              (&1 + norm(SND x v)) *
              (&1 + norm(SND(ring_add (mixed_space_ring k) x
                             (mixed_space_map k (infinite_adele_map k a)))
                                 v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [tac0 THEN
    SUBGOAL_THEN `real(infinite_place_embedding k v (a:A))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
      REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[REAL_NORM;
                   MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PEETRE_REAL]];
    tac0 THEN
      REWRITE_TAC[MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PEETRE_COMPLEX]]);;

let MIXED_SPACE_SCALED_WEIGHT_BOUNDS = prove
 (`!(k:A ring) n m y x.
     number_field k /\ &0 <= y
     ==> &0 <= product (real_infinite_places k)
                       (\v. inv((&1 + y * v x) pow n)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + y * v x) pow m)) /\
         product (real_infinite_places k) (\v. inv((&1 + y * v x) pow n)) *
         product (complex_infinite_places k)
                 (\v. inv((&1 + y * v x) pow m)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
  SUBGOAL_THEN
   `!j s. FINITE s /\ s SUBSET infinite_places (k:A ring)
          ==> &0 <= product s (\v. inv((&1 + y * v (x:A)) pow j)) /\
              product s (\v. inv((&1 + y * v x) pow j)) <= &1`
   (fun th ->
      MP_TAC(SPECL [`n:num`; `real_infinite_places (k:A ring)`] th) THEN
      MP_TAC(SPECL [`m:num`; `complex_infinite_places (k:A ring)`] th)) THENL
   [ASM_SMT_TAC[PRODUCT_POS_LE; PRODUCT_LE_1; REAL_LE_MUL;
     MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_POS;
     REAL_LE_INV_EQ; REAL_INV_LE_1; REAL_POW_LE_1];
    ASM_REWRITE_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]]);;

let MIXED_SPACE_WEIGHT_BOUNDS = prove
 (`!(k:A ring) n m x.
     number_field k
     ==> &0 <= product (real_infinite_places k)
                       (\v. inv((&1 + v x) pow n)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + v x) pow m)) /\
         product (real_infinite_places k) (\v. inv((&1 + v x) pow n)) *
         product (complex_infinite_places k) (\v. inv((&1 + v x) pow m))
         <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `n:num`; `m:num`; `&1`; `x:A`]
    MIXED_SPACE_SCALED_WEIGHT_BOUNDS) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_INTEGER_WEIGHT_SUMMABLE =
  prove
 (`!(k:A ring) (E:num->A).
     number_field k /\
     IMAGE E (:num) = ring_carrier(ring_of_integers k) /\
     (!i j. E i = E j ==> i = j)
     ==> ?N0. !N. N0 <= N
                  ==> real_summable (from 0)
                       (\n. product (real_infinite_places k) (\v. inv((&1 + v
                           (E n)) pow N)) *
                         product (complex_infinite_places k) (\v. inv((&1 + v
                             (E n)) pow (2 * N))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`;
                 `0:num`; `0:num`; `&1:real`]
         MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_IDEAL_CARRIER; IMAGE_I;
     RING_OF_INTEGERS_FRACTION_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N0:num` THEN DISCH_TAC THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC `&1:real`)) THEN
  REWRITE_TAC[REAL_LE_REFL; real_pow; REAL_MUL_LID; REAL_INV_1;
              REAL_MUL_RID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. sum(0..m) (\n. product (real_infinite_places k) (\v. inv((&1 + v
       ((E:num->A) n)) pow N)) *
        product (complex_infinite_places k) (\v. inv((&1 + v ((E:num->A) n))
            pow (2 * N)))) <= C + &1`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`\n. product (real_infinite_places k) (\v. inv((&1 + v
        ((E:num->A) n)) pow N)) *
        product (complex_infinite_places k) (\v. inv((&1 + v ((E:num->A) n))
            pow (2 * N)))`; `0:num`; `(C:real) + &1`]
                  REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
    ASM_SIMP_TAC[MIXED_SPACE_WEIGHT_BOUNDS] THEN MESON_TAC[]] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`E:num->A`;
                 `\x:A. product (real_infinite_places k) (\v. inv((&1 + v x)
                     pow N)) *
                       product (complex_infinite_places k) (\v. inv((&1 + v x)
                           pow (2 * N)))`;
                 `0..m`] SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[o_DEF]) THEN
  MP_TAC(ISPECL [`\x:A. product (real_infinite_places k) (\v. inv((&1 + v x)
      pow N)) *
                       product (complex_infinite_places k) (\v. inv((&1 + v x)
                           pow (2 * N)))`;
                 `IMAGE (E:num->A) (0..m)`; `ring_0 k:A`] SUM_DELETE_CASES) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (E:num->A) (0..m) DELETE ring_0 k`) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_DELETE; FINITE_IMAGE; FINITE_NUMSEG] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `N:num`; `2 * N`; `ring_0 k:A`]
         MIXED_SPACE_WEIGHT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PRODUCT_PEETRE = prove
 (`!(k:A ring) x a N.
     number_field k /\ a IN ring_carrier k
     ==> product (real_infinite_places k) (\v. (&1 + v a) pow N) *
         product (complex_infinite_places k) (\v. (&1 + v a) pow (2 * N)) <=
         (product (real_infinite_places k) (\v. (&1 + abs(FST x v)) pow N) *
          product (complex_infinite_places k)
            (\v. (&1 + norm(SND x v)) pow (2 * N))) *
         (product (real_infinite_places k) (\v. (&1 + abs(FST (ring_add
             (mixed_space_ring k) x (mixed_space_map k (infinite_adele_map k
                 a))) v)) pow N) *
          product (complex_infinite_places k)
            (\v. (&1 + norm(SND (ring_add (mixed_space_ring k) x
                (mixed_space_map k (infinite_adele_map k a))) v)) pow (2 *
                    N)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
              FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * (c * d) = (a * c) * (b * d):real`] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL; GSYM REAL_POW_MUL] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; PRODUCT_POS_LE; PRODUCT_LE;
    MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_POS;
    REAL_COMPLEX_INFINITE_PLACES_SUBSET; REAL_POW_LE; REAL_POW_LE2;
    MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_PEETRE]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_FINAL_ARITH = prove
 (`!h V X Y D:real.
     &0 <= h /\ &0 < V /\ &0 <= X
     ==> Y * h <= D ==> V <= X * Y ==> h <= (X * D) * inv V`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `h * (X * Y):real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[REAL_ARITH `h * (X * Y) = X * (Y * h):real`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

let MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE =
  prove
   (`!(k:A ring) g x (E:num->A).
       number_field k /\ mixed_schwartz k g /\
       x IN ring_carrier(mixed_space_ring k) /\
       IMAGE E (:num) = ring_carrier(ring_of_integers k) /\
       (!i j. E i = E j ==> i = j)
       ==> real_summable (from 0)
            (\n. norm(g(ring_add (mixed_space_ring k) x
                       (mixed_space_map k (infinite_adele_map k (E n))))))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      FINITE_REAL_COMPLEX_INFINITE_PLACES) THEN
    MP_TAC(SPEC_ALL
      MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_INTEGER_WEIGHT_SUMMABLE)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL
      MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_SCHWARTZ_PRODUCT_DECAY)
                    THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` (LABEL_TAC "dec") o SPEC `N:num`) THEN
    MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\n. ((product (real_infinite_places (k:A ring))
                      (\v. (&1 + abs(FST
                          (x:mixed_space_point) v)) pow N)
                            *
                   product (complex_infinite_places k)
                    (\v. (&1 + norm(SND x v)) pow (2 * N))) * D) *
                  (product (real_infinite_places k) (\v. inv((&1 + v((E:num->A)
                      n)) pow N)) *
                  product (complex_infinite_places k)
                   (\v. inv((&1 + v(E n)) pow (2 * N))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `0:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_NORM] THEN
    SUBGOAL_THEN `(E:num->A) n IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (mixed_space_ring k) x
                   (mixed_space_map k (infinite_adele_map k ((E:num->A) n))) IN
                       ring_carrier(mixed_space_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:mixed_space_point`; `(E:num->A) n`; `N:num`]
                  MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PRODUCT_PEETRE)
                    THEN
    ASM_SMT_TAC[PRODUCT_INV; REAL_INV_MUL;
      MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_FINAL_ARITH; NORM_POS_LE;
      REAL_LT_MUL; PRODUCT_POS_LT; REAL_POW_LT;
      MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE_MSIT_PLACE_POS;
      REAL_COMPLEX_INFINITE_PLACES_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Composition with a homeomorphism.                                         *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC = prove
 (`!(top:A topology) (h:A->complex) t g.
     homeomorphic_maps (top,top) (t,g) /\ schwartz_bruhat top h
     ==> schwartz_bruhat top (\x. h(t x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP])
      THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN topspace top ==> t x IN topspace top /\
                                            g x IN topspace top`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE; IN_IMAGE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[schwartz_bruhat]) THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    MP_TAC(ISPECL [`t:A->A`; `top:A topology`; `top:A topology`;
                   `{x | x IN topspace top /\ (h:A->complex) x IN s}`]
           OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM SET_TAC[];
    SUBGOAL_THEN
     `{x | x IN topspace top /\ ~((h:A->complex)(t x) = Cx(&0))} =
      IMAGE (g:A->A) {y | y IN topspace top /\ ~(h y = Cx(&0))}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[HOMEOMORPHIC_MAP_CLOSURE_OF; IMAGE_COMPACT_IN]]);;

let ADELIC_PURE_TENSOR_TRANSLATE_APT_POW_LE_SUM = prove
 (`!x p q (n:num). &0 <= (x:real) /\ &0 <= (p:real) /\ &0 <= (q:real) /\
             x <= p + q ==> x pow n <= &2 pow n * (p pow n + q pow n)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * max (p:real) q) pow n` THEN
  ASM_SMT_TAC[REAL_POW_LE2; REAL_POW_MUL; REAL_LE_LMUL; REAL_POW_LE]);;

let ADELIC_PURE_TENSOR_TRANSLATE_APT_MIXED_SPACE_ADD = prove
 (`!(k:A ring) x y.
     ring_add (mixed_space_ring k) x y =
     (RESTRICTION (real_infinite_places k) (\v. FST x v + FST y v),
      RESTRICTION (complex_infinite_places k) (\v. SND x v + SND y v))`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]);;

let ADELIC_PURE_TENSOR_TRANSLATE_APT_DECAY_STEP = prove
 (`!(X:real) (P:real) (Q:real) (R:real) (D:real) (b0:real) (b1:real) (n:num).
     &0 <= X /\ &0 <= P /\ &0 <= Q /\ &0 <= R /\ &0 <= D /\ X <= P + Q /\
     P pow n * D <= b1 /\ D <= b0
     ==> X pow n * D <= &2 pow n * (b1 + (Q pow n + R pow n) * b0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X:real`; `P:real`; `Q:real`; `n:num`]
         ADELIC_PURE_TENSOR_TRANSLATE_APT_POW_LE_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(X:real) pow n * D <= (&2 pow n * (P pow n + Q pow n)) * D`
  ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[];
                    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow n * ((P:real) pow n * D) <= &2 pow n * b1 /\
                &2 pow n * (Q pow n * D) <= &2 pow n * (Q pow n * b0) /\
                &0 <= &2 pow n * (R pow n * b0)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_POW_LE];
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_ARITH]);;

let ADELIC_PURE_TENSOR_TRANSLATE_APT_MIXED_SCHWARTZ_TRANSLATE = prove
 (`!(k:A ring) g y.
     mixed_schwartz k g /\ y IN ring_carrier(mixed_space_ring k)
     ==> mixed_schwartz k (\x. g(ring_add (mixed_space_ring k) x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:mixed_space_point list-> mixed_space_point->complex`
     STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `\l x. (d:mixed_space_point list->
                      mixed_space_point->complex) l
                     (ring_add (mixed_space_ring k) x y)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:mixed_space_point list`;
      `e:mixed_space_point`;
      `ring_add (mixed_space_ring k) x (y:mixed_space_point)`]) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[ADELIC_PURE_TENSOR_TRANSLATE_APT_MIXED_SPACE_ADD; PAIR_EQ;
      RESTRICTION_EXTENSION; RESTRICTION] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING);
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`l:mixed_space_point list`; `n:num`; `v:A->real`] th) THEN
      MP_TAC(SPECL [`l:mixed_space_point list`; `0`; `v:A->real`] th)) THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    EXISTS_TAC `&2 pow n *
                (b1 + (abs(FST (y:mixed_space_point) v)
                       pow n + norm(SND y v) pow n) * b0)` THEN
    X_GEN_TAC `x:mixed_space_point` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC
      `ring_add (mixed_space_ring k) x (y:mixed_space_point)`)) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    ABBREV_TAC `D = norm((d:mixed_space_point list->
                     mixed_space_point->complex) l
                    (ring_add (mixed_space_ring k) x y))` THEN
    SIMP_TAC[ADELIC_PURE_TENSOR_TRANSLATE_APT_MIXED_SPACE_ADD; RESTRICTION] THEN
    SUBGOAL_THEN `&0 <= (D:real)` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    REPEAT STRIP_TAC THENL
     [MP_TAC(SPECL [`abs(FST (x:mixed_space_point) v)`;
                    `abs(FST (x:mixed_space_point) v +
                    FST (y:mixed_space_point) v)`;
                    `abs(FST (y:mixed_space_point) v)`;
                    `norm(SND (y:mixed_space_point) v)`;
                    `D:real`; `b0:real`; `b1:real`; `n:num`]
                      ADELIC_PURE_TENSOR_TRANSLATE_APT_DECAY_STEP);
      MP_TAC(SPECL [`norm(SND (x:mixed_space_point) v)`;
                    `norm(SND (x:mixed_space_point) v +
                    SND (y:mixed_space_point) v)`;
                    `norm(SND (y:mixed_space_point) v)`;
                    `abs(FST (y:mixed_space_point) v)`;
                    `D:real`; `b0:real`; `b1:real`; `n:num`]
                    ADELIC_PURE_TENSOR_TRANSLATE_APT_DECAY_STEP)] THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_ADD_AC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    (REAL_ARITH_TAC ORELSE CONV_TAC NORM_ARITH)]);;

let TOPOLOGICAL_RING_RADD_HOMEOMORPHIC_MAPS = prove
 (`!(r:A ring) top b.
     topological_ring r top /\ b IN ring_carrier r
     ==> homeomorphic_maps (top,top)
          ((\a. ring_add r a b),(\a. ring_add r a (ring_neg r b)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r
                    ==> continuous_map (top,top) (\a:A. ring_add r a c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\a:A. ring_add r a c) =
                  (\z. ring_add r (FST z) (SND z)) o (\a. a,c)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
      CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[homeomorphic_maps; RING_NEG; RING_ADD_ASSOC; RING_ADD_RNEG;
    RING_ADD_LNEG; RING_ADD_RZERO]);;

let ADELE_RING_ADD_PARTS = prove
 (`!(k:A ring) x y.
     (x IN ring_carrier(adele_ring k) <=>
      FST x IN ring_carrier(infinite_adele_ring k) /\
      SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
     FST(ring_add (adele_ring k) x y) =
     ring_add (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_add (adele_ring k) x y) =
     ring_add (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Translates of pure tensors are pure tensors.                              *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_TRANSLATE =
  prove
   (`!(k:A ring) y f.
       number_field k /\ y IN ring_carrier(adele_ring k) /\
       adelic_pure_tensor k f
       ==> adelic_pure_tensor k (\x. f(ring_add (adele_ring k) x y))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:mixed_space_point->complex` (X_CHOOSE_THEN
         `h:finite_adele->complex` STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ADELE_RING_ADD_PARTS]) THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    EXISTS_TAC `\z. (g:mixed_space_point->complex)
                     (ring_add (mixed_space_ring k) z
                       (mixed_space_map k
                        (FST (y:adele))))` THEN
    EXISTS_TAC `\a. (h (ring_add (finite_adele_ring(ring_of_integers k)) a
                      (SND
                      (y:adele))):complex)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_PURE_TENSOR_TRANSLATE_APT_MIXED_SCHWARTZ_TRANSLATE
      THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC;
        TOPOLOGICAL_RING_RADD_HOMEOMORPHIC_MAPS; TOPOLOGICAL_RING_FINITE_ADELE_RING;
        DEDEKIND_RING_OF_INTEGERS];
      ASM_SMT_TAC[ADELE_RING_ADD_PARTS; RING_ADD]]);;

let ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_MUL = prove
 (`!(k:A ring) x y.
     ring_mul (mixed_space_ring k) x y =
     (RESTRICTION (real_infinite_places k) (\v. FST x v * FST y v),
      RESTRICTION (complex_infinite_places k) (\v. SND x v * SND y v))`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]);;

let ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SCHWARTZ_SCALE = prove
 (`!(k:A ring) g m.
     mixed_schwartz k g /\ m IN ring_carrier(mixed_space_ring k) /\
     (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
     (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))
     ==> mixed_schwartz k (\x. g(ring_mul (mixed_space_ring k) m x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:mixed_space_point list-> mixed_space_point->complex`
     STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\l x. (d:mixed_space_point list->
                      mixed_space_point->complex)
                     (MAP (\e. ring_mul (mixed_space_ring k) m e) l)
                     (ring_mul (mixed_space_ring k) m x)` THEN
  ASM_REWRITE_TAC[MAP] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`MAP (\e. ring_mul (mixed_space_ring k) m e) (l:mixed_space_point list)`;
      `ring_mul (mixed_space_ring k) m (e:mixed_space_point)`;
      `ring_mul (mixed_space_ring k) m (x:mixed_space_point)`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_MUL; PAIR_EQ;
      RESTRICTION_EXTENSION; RESTRICTION] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    (CONV_TAC REAL_RING ORELSE CONV_TAC COMPLEX_RING);
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL
     [`MAP (\e. ring_mul (mixed_space_ring k) m e) (l:mixed_space_point list)`;
      `n:num`; `v:A->real`]) THEN
    EXISTS_TAC `if v IN real_infinite_places (k:A ring)
                then b / abs(FST (m:mixed_space_point) v)
                         pow n
                else b / norm(SND m v) pow n` THEN
    X_GEN_TAC `x:mixed_space_point` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (mixed_space_ring k)
       (m:mixed_space_point) x`) THEN
    ASM_SIMP_TAC[RING_MUL; ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_MUL;
      RESTRICTION] THEN
    ASM_SMT_TAC[complex_infinite_places; REAL_LE_RDIV_EQ; REAL_POW_LT;
      REAL_ABS_NZ; COMPLEX_NORM_NZ; REAL_ABS_MUL; COMPLEX_NORM_MUL;
      REAL_POW_MUL]]);;

let ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_UNIT = prove
 (`!(k:A ring) m.
     ring_unit (mixed_space_ring k) m
     ==> (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
         (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))`,
  ASM_SMT_TAC[ring_unit; ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_MUL;
    mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
    COMPLEX_RING_CLAUSES; RESTRICTION_EXTENSION; COMPLEX_MUL_LZERO; CX_INJ]);;

let TOPOLOGICAL_RING_LMUL_UNIT_HOMEOMORPHIC_MAPS = prove
 (`!(r:A ring) top u.
     topological_ring r top /\ ring_unit r u
     ==> homeomorphic_maps (top,top)
          ((\a. ring_mul r u a),(\a. ring_mul r (ring_inv r u) a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r
                    ==> continuous_map (top,top) (\a:A. ring_mul r c a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\a:A. ring_mul r c a) =
                  (\z. ring_mul r (FST z) (SND z)) o (\a. c,a)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST;
      CONTINUOUS_MAP_ID];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_unit; homeomorphic_maps; RING_INV; RING_MUL_ASSOC;
    RING_MUL_LINV; RING_MUL_RINV; RING_MUL_LID]);;

let ADELIC_PURE_TENSOR_MUL_UNIT_APT_ADELE_MUL_PARTS = prove
 (`!(k:A ring) x y.
     FST(ring_mul (adele_ring k) x y) =
     ring_mul (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_mul (adele_ring k) x y) =
     ring_mul (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by ideles.                                                 *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_MUL_UNIT =
  prove
   (`!(k:A ring) y f.
       number_field k /\ ring_unit (adele_ring k) y /\ adelic_pure_tensor k f
       ==> adelic_pure_tensor k (\x. f(ring_mul (adele_ring k) y x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:mixed_space_point->complex`
       (X_CHOOSE_THEN `h:finite_adele->complex` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `ring_unit (infinite_adele_ring k) (FST (y:adele)) /\
      ring_unit (finite_adele_ring(ring_of_integers k)) (SND
          (y:adele))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    EXISTS_TAC `\z. (g:mixed_space_point->complex)
      (ring_mul (mixed_space_ring k) (mixed_space_map k (FST
          (y:adele))) z)` THEN
    EXISTS_TAC `\a. (h:finite_adele->complex)
      (ring_mul (finite_adele_ring(ring_of_integers k)) (SND
          (y:adele)) a)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SCHWARTZ_SCALE;
       ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_UNIT; ring_unit];
      ASM_SMT_TAC[SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC;
        TOPOLOGICAL_RING_LMUL_UNIT_HOMEOMORPHIC_MAPS;
        TOPOLOGICAL_RING_FINITE_ADELE_RING; DEDEKIND_RING_OF_INTEGERS];
      ASM_SMT_TAC[ring_unit; RING_MUL;
        ADELIC_PURE_TENSOR_MUL_UNIT_APT_ADELE_MUL_PARTS; ADELE_RING_ADD_PARTS]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic Schwartz-Bruhat space is stable under ideles.                  *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT = prove
 (`!(k:A ring) y f.
     number_field k /\ ring_unit (adele_ring k) y /\
     adelic_schwartz_bruhat k f
     ==> adelic_schwartz_bruhat k (\x. f(ring_mul (adele_ring k) y x))`,
  let rules = SPEC_ALL(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_RULES) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
  SPEC_TAC(`f:adele->complex`, `f:adele->complex`) THEN
  MATCH_MP_TAC(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_INDUCT) THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST [MATCH_MP_TAC(CONJUNCT1 rules) THEN
         MATCH_MP_TAC ADELIC_PURE_TENSOR_MUL_UNIT THEN ASM_REWRITE_TAC[];
         ACCEPT_TAC(CONJUNCT1(CONJUNCT2 rules));
         MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 rules))) THEN
         ASM_REWRITE_TAC[];
         MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 rules))) THEN
         ASM_REWRITE_TAC[]]);;
