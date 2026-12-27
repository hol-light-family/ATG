(* ========================================================================= *)
(* A fixed cost for switching between integral coordinates and embeddings,   *)
(* for a general number field K.                                             *)
(*                                                                           *)
(* Encodings:                                                                *)
(*  - The integral basis is the choice erh_integral_basis k : num->A (a      *)
(*    chosen Z-basis of O_K), indexed by the i < n with                      *)
(*    n = extension_degree (subfield_generated k {},k) I (a free_basis of    *)
(*    ring_of_integers k over integer_ring, Library/ring_det.ml; it exists   *)
(*    by RING_OF_INTEGERS_FREE of ANT/ring_of_integers.ml). The integer      *)
(*    coordinates of x are erh_integral_coord k x i : int, chosen to be 0    *)
(*    for i >= n (so that they are unique, ERH_INTEGRAL_COORD_UNIQUE). The   *)
(*    integral basis is also a Q-basis of K.                                 *)
(*  - erh_width_coord_cost k is a positive real chosen so that the two       *)
(*    integral transfer bounds (ERH_WIDTH_LE_COORD and                       *)
(*    ERH_WIDTH_LE_OF_COORD) hold, which is all that users need.             *)
(*  - ERH_WIDTH_LE_OF_COORD_K (x in K with rational coordinates bounded by   *)
(*    exp h) is stated with a common denominator: if d x = sum of a_i w_i    *)
(*    for a positive integer d and integers a_i with |a_i| <= d exp h        *)
(*    (that is, the rational coordinates a_i / d of x are bounded by exp h), *)
(*    then erh_width_le k x (h + cost). Every element of K has such a        *)
(*    representation, the integral basis being a Q-basis of K.               *)
(*  - The two integral bounds are for integers x of k (x IN ring_carrier     *)
(*    (ring_of_integers k)); ERH_WIDTH_LE_COORD holds for every i (the       *)
(*    coordinates vanish for i >= n), ERH_WIDTH_LE_OF_COORD assumes the      *)
(*    bounds for i < n.                                                      *)
(*  - The laws of the basis and of the coordinates, for the users of the     *)
(*    coordinates: ERH_INTEGRAL_BASIS, ERH_INTEGRAL_COORD,                   *)
(*    ERH_INTEGRAL_COORD_UNIQUE, ERH_INTEGRAL_COORD_ADD,                     *)
(*    ERH_INTEGRAL_COORD_SUB.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ring_det.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/infinite_places.ml";;
needs "RH/erh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A chosen integral basis and the integer coordinates.                      *)
(* ------------------------------------------------------------------------- *)

let erh_integral_basis = new_definition
 `erh_integral_basis (k:A ring) =
        @w:num->A.
           free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                      (extension_degree (subfield_generated k {},k) I) w`;;

let erh_integral_coord = new_definition
 `erh_integral_coord (k:A ring) (x:A) =
        @c:num->int.
           (!i. extension_degree (subfield_generated k {},k) I <= i
                ==> c i = &0) /\
           x = ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
                 (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i))`;;

let ERH_INTEGRAL_BASIS = prove
 (`!(k:A ring).
        number_field k
        ==> free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I)
              (erh_integral_basis k)`,
  ASM_SMT_TAC[RING_OF_INTEGERS_FREE; erh_integral_basis]);;

let ERH_INTEGRAL_LINCOMB = prove
 (`!(k:A ring) (c:num->int).
        number_field k
        ==> (!i. i < extension_degree (subfield_generated k {},k) I
                 ==> ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i) IN
                     ring_carrier(ring_of_integers k)) /\
            ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i)) =
            ring_sum (ring_of_integers k)
              {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul (ring_of_integers k)
                     (ring_of_int (ring_of_integers k) (c i))
                     (erh_integral_basis k i)) /\
            ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i)) IN
            ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_INTEGRAL_BASIS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[free_basis]) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_SUM; RING_OF_INTEGERS; RING_MUL;
    RING_OF_INT]);;

let ERH_INTEGRAL_LINCOMB_INJ = prove
 (`!(k:A ring) (c:num->int) d.
        number_field k /\
        ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
          (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i)) =
        ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
          (\i. ring_mul k (ring_of_int k (d i)) (erh_integral_basis k i))
        ==> !i. i < extension_degree (subfield_generated k {},k) I
                ==> c i = d i`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC_ALL ERH_INTEGRAL_LINCOMB) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num->int`] ERH_INTEGRAL_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_INTEGRAL_BASIS) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `w = erh_integral_basis (k:A ring)` THEN
  REWRITE_TAC[free_basis] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->int) i - d i`) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_SUB_0] THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> b) ==> b`) THEN
  TRANS_TAC EQ_TRANS
   `ring_sub (ring_of_integers k)
      (ring_sum (ring_of_integers k) {i | i < n}
         (\i. ring_mul (ring_of_integers k)
                (ring_of_int (ring_of_integers k) ((c:num->int) i)) (w i)))
      (ring_sum (ring_of_integers k) {i | i < n}
         (\i. ring_mul (ring_of_integers k)
                (ring_of_int (ring_of_integers k) ((d:num->int) i))
                ((w:num->A) i)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_OF_INT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INTEGERS; RING_OF_INT_SUB;
      RING_SUB_RDISTRIB; RING_OF_INT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUB_REFL]);;

let ERH_INTEGRAL_COORD = prove
 (`!(k:A ring) x.
        number_field k /\ x IN ring_carrier(ring_of_integers k)
        ==> (!i. extension_degree (subfield_generated k {},k) I <= i
                 ==> erh_integral_coord k x i = &0) /\
            x = ring_sum k
                  {i | i < extension_degree (subfield_generated k {},k) I}
                  (\i. ring_mul k (ring_of_int k (erh_integral_coord k x i))
                                  (erh_integral_basis k i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[erh_integral_coord] THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_INTEGRAL_BASIS) THEN
  REWRITE_TAC[free_basis] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i < extension_degree (subfield_generated (k:A ring) {},k) I
                  then (c:num->int) i else &0` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [SIMP_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `\i. if i < extension_degree (subfield_generated (k:A ring) {},k) I
                      then (c:num->int) i else &0`] ERH_INTEGRAL_LINCOMB) THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INTEGERS]);;

let ERH_INTEGRAL_COORD_UNIQUE = prove
 (`!(k:A ring) x (c:num->int).
        number_field k /\
        (!i. extension_degree (subfield_generated k {},k) I <= i ==> c i = &0) /\
        x = ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. ring_mul k (ring_of_int k (c i)) (erh_integral_basis k i))
        ==> erh_integral_coord k x = c`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[ERH_INTEGRAL_COORD; FUN_EQ_THM; ERH_INTEGRAL_LINCOMB_INJ;
    ERH_INTEGRAL_LINCOMB]);;

let ERH_INTEGRAL_COORD_ADD = prove
 (`!(k:A ring) x y.
        number_field k /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> erh_integral_coord k (ring_add k x y) =
            \i. erh_integral_coord k x i + erh_integral_coord k y i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_INTEGRAL_COORD_UNIQUE THEN
  ASM_SIMP_TAC[ERH_INTEGRAL_COORD; INT_ADD_LID] THEN
  MAP_EVERY (fun (t,c) ->
    MP_TAC(ISPECL [`k:A ring`; t] ERH_INTEGRAL_COORD) THEN
    MP_TAC(ISPECL [`k:A ring`; c] ERH_INTEGRAL_LINCOMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2))
   [`x:A`,`erh_integral_coord (k:A ring) x`;
    `y:A`,`erh_integral_coord (k:A ring) y`] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
      (\i. ring_add k
             (ring_mul k (ring_of_int k (erh_integral_coord k x i))
                (erh_integral_basis k i))
             (ring_mul k (ring_of_int k (erh_integral_coord k y i))
                (erh_integral_basis (k:A ring) i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_OF_INT_ADD; RING_ADD_RDISTRIB; RING_OF_INT;
     ERH_INTEGRAL_BASIS; FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]);;

let ERH_INTEGRAL_COORD_SUB = prove
 (`!(k:A ring) x y.
        number_field k /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> erh_integral_coord k (ring_sub k x y) =
            \i. erh_integral_coord k x i - erh_integral_coord k y i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x y:A`; `y:A`]
    ERH_INTEGRAL_COORD_ADD) THEN
  ASM_SIMP_TAC(map (REWRITE_RULE[RING_OF_INTEGERS] o
                    ISPEC `ring_of_integers (k:A ring)`)
   [RING_SUB; RING_RULE `!r:A ring. ring_add r (ring_sub r x y) y = x`]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cost of switching between coordinates and embeddings, specified by    *)
(* the transfer bounds.                                                      *)
(* ------------------------------------------------------------------------- *)

let erh_width_coord_cost = new_definition
 `erh_width_coord_cost (k:A ring) =
        @cc. &0 < cc /\
             (!x h. erh_width_le (ring_of_integers k) x h
                    ==> !i. abs(real_of_int(erh_integral_coord k x i)) <=
                            exp(h + cc)) /\
             (!x h. x IN ring_carrier(ring_of_integers k) /\
                    (!i. i < extension_degree (subfield_generated k {},k) I
                         ==> abs(real_of_int(erh_integral_coord k x i)) <=
                             exp h)
                    ==> erh_width_le (ring_of_integers k) x (h + cc))`;;

let ERH_COORD_HOM_LINCOMB = prove
 (`!(k:A ring) (ph:A->complex) (c:num->int) n.
        ring_homomorphism(ring_of_integers k,complex_ring) ph /\
        (!j. j < n
             ==> erh_integral_basis k j IN ring_carrier(ring_of_integers k))
        ==> ph(ring_sum k {j | j < n}
                 (\j. ring_mul k (ring_of_int k (c j)) (erh_integral_basis k j))) =
            vsum {j | j < n}
                 (\j. Cx(real_of_int(c j)) * ph(erh_integral_basis k j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `complex_ring`; `ph:A->complex`;
    `{j:num | j < n}`; `\j. ring_of_int (k:A ring) ((c:num->int) j)`;
    `erh_integral_basis (k:A ring)`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_OF_INT_IN_RING_OF_INTEGERS;
    RING_OF_INTEGERS; RING_SUM_RING_OF_INTEGERS; ERH_RING_OF_INTEGERS_CLOSED;
    COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[VSUM_EQ; RING_OF_INTEGERS; RING_HOMOMORPHISM_RING_OF_INT;
    COMPLEX_RING_OF_INT]);;

let ERH_WIDTH_FROM_COORD_EXISTS = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. &0 < C /\
                !x h. x IN ring_carrier(ring_of_integers k) /\
                      (!i. i < extension_degree (subfield_generated k {},k) I
                           ==> abs(real_of_int(erh_integral_coord k x i)) <=
                               exp h)
                      ==> !emb. ring_homomorphism(ring_of_integers k,
                                                  complex_ring) emb
                                ==> norm(emb x) <= C * exp h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_INTEGRAL_BASIS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[free_basis]) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `w = erh_integral_basis (k:A ring)` THEN
  ABBREV_TAC
   `F0 = \g:A->complex. sum {i | i < n} (\i. norm(g((w:num->A) i)))` THEN
  EXISTS_TAC `sum (complex_embeddings (k:A ring)) F0 + &1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ERH_EXISTS_EMBEDDING_OF_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) (g0:A->complex) IN complex_embeddings k`
  ASSUME_TAC THENL
   [REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_EQ; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_INTEGRAL_COORD) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [CONJUNCT2 th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `emb:A->complex`;
                 `erh_integral_coord (k:A ring) x`; `n:num`]
    ERH_COORD_HOM_LINCOMB) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum {j | j < (n:num)} (\j. exp h * norm((emb:A->complex)
    ((w:num->A) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_LE_RMUL; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= b + &1`) THEN
  TRANS_TAC REAL_LE_TRANS `(F0:(A->complex)->real) (RESTRICTION (ring_carrier k) g0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EQ_IMP_LE; SUM_EQ; RESTRICTION; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; SUM_POS_LE; NORM_POS_LE]);;

let ERH_COORD_FROM_WIDTH_EXISTS = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. &0 < C /\
                !x h. erh_width_le (ring_of_integers k) x h
                      ==> !i. abs(real_of_int(erh_integral_coord k x i)) <=
                              C * exp h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_INTEGRAL_BASIS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `w = erh_integral_basis (k:A ring)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_det complex_ring {i | i < n}
                    (\i j. (e:num->A->complex) i ((w:num->A) j))` THEN
  SUBGOAL_THEN `~(d = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS; NUMBER_FIELD_DISCRIMINANT_NONZERO;
     COMPLEX_POW_2; COMPLEX_MUL_LZERO; CX_INJ];
    ALL_TAC] THEN
  UNDISCH_THEN `!i j. i < n /\ j < n /\ (e:num->A->complex) i = e j ==> i = j`
   (K ALL_TAC) THEN
  ABBREV_TAC `cof = ring_cofactor complex_ring {i | i < n}
                      (\i j. (e:num->A->complex) i ((w:num->A) j))` THEN
  ABBREV_TAC `S = sum {l | l < n} (\l. sum {i | i < n}
                   (\i. norm((cof:num->num->complex) i l)))` THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[SUM_POS_LE; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(d:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  EXISTS_TAC `S / norm(d:complex) + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a ==> &0 < a + &1`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `l:num` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_WIDTH_LE_IN_CARRIER) THEN
  MP_TAC(SPEC_ALL ERH_INTEGRAL_COORD) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = erh_integral_coord (k:A ring) x` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xs" o SYM)) THEN
  ASM_CASES_TAC `(l:num) < n` THENL
   [ALL_TAC;
    ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_DIV]] THEN
  SUBGOAL_THEN `!i. i < n ==> ring_homomorphism(k,complex_ring)
                                ((e:num->A->complex) i)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!m. m < n ==> (e:num->A->complex) m IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> ring_homomorphism(ring_of_integers k,complex_ring)
                                ((e:num->A->complex) i)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_of_integers; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> norm((e:num->A->complex) i x) <= exp h`
  ASSUME_TAC THENL [ASM_MESON_TAC[ERH_WIDTH_LE_EMBEDDING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> vsum {j | j < n} (\j. (e:num->A->complex) i ((w:num->A) j) *
                                        Cx(real_of_int((c:num->int) j))) =
                  e i x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "xs" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `(e:num->A->complex) i`; `c:num->int`; `n:num`]
      ERH_COORD_HOM_LINCOMB) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                 `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                 `\j. Cx(real_of_int((c:num->int) j))`;
                 `\i. (e:num->A->complex) i x`] RING_DET_CRAMER) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM;
               COMPLEX_RING_SUM] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(d:complex) * abs(real_of_int((c:num->int) l)) <=
    sum {i | i < n} (\i. norm((cof:num->num->complex) i l)) * exp h`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; REAL_LE_LMUL; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum {i | i < n} (\i. norm((cof:num->num->complex) i l)) <= S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`{l:num}`; `{l:num | l < n}`;
                   `\l. sum {i | i < n} (\i. norm((cof:num->num->complex) i l))`]
      SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SUM_SING; SING_SUBSET; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(S * exp h) / norm(d:complex)` THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_EXP_POS_LE; REAL_LE_TRANS; REAL_LE_RMUL]);;

let ERH_WIDTH_COORD_COST_SPEC = prove
 (`!(k:A ring).
        number_field k
        ==> &0 < erh_width_coord_cost k /\
            (!x h. erh_width_le (ring_of_integers k) x h
                   ==> !i. abs(real_of_int(erh_integral_coord k x i)) <=
                           exp(h + erh_width_coord_cost k)) /\
            (!x h. x IN ring_carrier(ring_of_integers k) /\
                   (!i. i < extension_degree (subfield_generated k {},k) I
                        ==> abs(real_of_int(erh_integral_coord k x i)) <=
                            exp h)
                   ==> erh_width_le (ring_of_integers k) x
                         (h + erh_width_coord_cost k))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[erh_width_coord_cost] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(SPEC_ALL ERH_COORD_FROM_WIDTH_EXISTS) THEN
  MP_TAC(SPEC_ALL ERH_WIDTH_FROM_COORD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C1 + C2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_EXP_ADD; REAL_LE_LMUL; REAL_EXP_POS_LE;
      REAL_EXP_LE_X];
    ASM_SMT_TAC[erh_width_le; REAL_LE_TRANS; REAL_EXP_ADD; REAL_LE_LMUL;
      REAL_EXP_POS_LE; REAL_EXP_LE_X]]);;

let ERH_WIDTH_COORD_COST_POS = prove
 (`!(k:A ring). number_field k ==> &0 < erh_width_coord_cost k`,
  SIMP_TAC[ERH_WIDTH_COORD_COST_SPEC]);;

(* ------------------------------------------------------------------------- *)
(* From widths to integral coordinates and back, and the version for the     *)
(* elements of the field.                                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_WIDTH_LE_COORD = prove
 (`!(k:A ring) x h i.
        number_field k /\ erh_width_le (ring_of_integers k) x h
        ==> abs(real_of_int(erh_integral_coord k x i)) <=
            exp(h + erh_width_coord_cost k)`,
  MESON_TAC[ERH_WIDTH_COORD_COST_SPEC]);;

let ERH_WIDTH_LE_OF_COORD = prove
 (`!(k:A ring) x h.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        (!i. i < extension_degree (subfield_generated k {},k) I
             ==> abs(real_of_int(erh_integral_coord k x i)) <= exp h)
        ==> erh_width_le (ring_of_integers k) x (h + erh_width_coord_cost k)`,
  MESON_TAC[ERH_WIDTH_COORD_COST_SPEC]);;

let ERH_WIDTH_LE_OF_COORD_K = prove
 (`!(k:A ring) x h d (a:num->int).
        number_field k /\ x IN ring_carrier k /\ ~(d = 0) /\
        ring_mul k (ring_of_num k d) x =
        ring_sum k {i | i < extension_degree (subfield_generated k {},k) I}
          (\i. ring_mul k (ring_of_int k (a i)) (erh_integral_basis k i)) /\
        (!i. i < extension_degree (subfield_generated k {},k) I
             ==> abs(real_of_int(a i)) <= &d * exp h)
        ==> erh_width_le k x (h + erh_width_coord_cost k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  ABBREV_TAC `z = ring_mul k (ring_of_num k d) (x:A)` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:num->int`] ERH_INTEGRAL_LINCOMB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_integral_coord (k:A ring) z =
                \i. if i < n then (a:num->int) i else &0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_INTEGRAL_COORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SIMP_TAC[GSYM NOT_LT]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_width_le (ring_of_integers k) (z:A)
                  ((h + log(&d)) + erh_width_coord_cost k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_LE_OF_COORD; REAL_EXP_ADD; EXP_LOG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[erh_width_le] THEN
  X_GEN_TAC `emb:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm((emb:A->complex) z) <=
                exp((h + log(&d)) + erh_width_coord_cost (k:A ring))`
  MP_TAC THENL
   [ASM_SIMP_TAC[ERH_WIDTH_LE_EMBEDDING];
    ALL_TAC] THEN
  EXPAND_TAC "z" THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_NUM;
                                 ASSUME `(x:A) IN ring_carrier k`]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_SMT_TAC[REAL_ADD_ASSOC; REAL_EXP_ADD; EXP_LOG; REAL_LE_LMUL_EQ]);;
