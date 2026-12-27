(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the field L = Q(sqrt 2, i).               *)
(*                                                                           *)
(* The curve y^2 = x^3 - d^2 x of Elliptic/h10curve.ml has complex           *)
(* multiplication by Z[i], and the Diophantine definition of Z in Q of       *)
(* M. Bhargava and A. Burungale ("A Diophantine definition of Z in Q",       *)
(* arXiv 2611.16130) works with its points over L = F(i), F = Q(sqrt 2).     *)
(* Here L is sqrt2i_field, the quadratic ring of sqrt2_field for the         *)
(* equation Y^2 = -1: its elements are pairs of pairs of rationals,          *)
(* ((a,b),(c,d)) standing for (a + b sqrt 2) + (c + d sqrt 2) i.             *)
(*                                                                           *)
(* - The carrier and the operations in coordinates (SQRT2I_FIELD_CLAUSES);   *)
(*   L is a number field (SQRT2I_FIELD_NUMBER_FIELD).                        *)
(* - The element i = ((0,0),(1,0)), an integer of L with i^2 = -1            *)
(*   (SQRT2I_I); the embeddings of F and of Q, and the integers of F among   *)
(*   those of L (SQRT2I_EMBED).                                              *)
(* - Two automorphisms: sqrt2i_sigma, which maps sqrt 2 to -sqrt 2 and       *)
(*   fixes i (SQRT2I_SIGMA), and complex conjugation, the conjugation        *)
(*   quadratic_conj of the quadratic ring (SQRT2I_CONJ).                     *)
(* - The norm sqrt2i_norm from L to Q, as a real number: N(x + y i) is the   *)
(*   norm from F of x^2 + y^2. It is a quartic form in the coordinates,      *)
(*   multiplicative, with rational values, zero only at zero (SQRT2I_NORM),  *)
(*   and N(z) is the product of the four conjugates of z                     *)
(*   (SQRT2I_NORM_CONJUGATES).                                               *)
(* ========================================================================= *)

needs "Elliptic/algebra.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/h10examples.ml";;
needs "Elliptic/h10curve.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The field, the automorphism sigma and the norm to Q.                      *)
(* ------------------------------------------------------------------------- *)

let sqrt2i_field = new_definition
 `sqrt2i_field = quadratic_ring sqrt2_field ((&0,&0),(-- &1,&0))`;;

let sqrt2i_sigma = new_definition
 `sqrt2i_sigma (x:real#real,y:real#real) = (sqrt2_conj x,sqrt2_conj y)`;;

let sqrt2i_norm = new_definition
 `sqrt2i_norm (z:(real#real)#(real#real)) =
        quadratic_norm rational_field (&0,&2)
          (quadratic_norm sqrt2_field ((&0,&0),(-- &1,&0)) z)`;;

(* ------------------------------------------------------------------------- *)
(* Carrier and operations in coordinates.                                    *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_FIELD_CLAUSES = prove
 (`(!a b c d. ((a,b),(c,d)) IN ring_carrier sqrt2i_field <=>
              rational a /\ rational b /\ rational c /\ rational d) /\
   (!x y. (x,y) IN ring_carrier sqrt2i_field <=>
          x IN ring_carrier sqrt2_field /\ y IN ring_carrier sqrt2_field) /\
   ring_0 sqrt2i_field = ((&0,&0),(&0,&0)) /\
   ring_1 sqrt2i_field = ((&1,&0),(&0,&0)) /\
   (!a b c d. ring_neg sqrt2i_field ((a,b),(c,d)) =
              ((--a,--b),(--c,--d))) /\
   (!a1 b1 c1 d1 a2 b2 c2 d2.
        ring_add sqrt2i_field ((a1,b1),(c1,d1)) ((a2,b2),(c2,d2)) =
        ((a1 + a2,b1 + b2),(c1 + c2,d1 + d2))) /\
   (!a1 b1 c1 d1 a2 b2 c2 d2.
        ring_sub sqrt2i_field ((a1,b1),(c1,d1)) ((a2,b2),(c2,d2)) =
        ((a1 - a2,b1 - b2),(c1 - c2,d1 - d2))) /\
   (!a1 b1 c1 d1 a2 b2 c2 d2.
        ring_mul sqrt2i_field ((a1,b1),(c1,d1)) ((a2,b2),(c2,d2)) =
        ((a1 * a2 + &2 * b1 * b2 - c1 * c2 - &2 * d1 * d2,
          a1 * b2 + a2 * b1 - c1 * d2 - c2 * d1),
         (a1 * c2 + a2 * c1 + &2 * b1 * d2 + &2 * b2 * d1,
          a1 * d2 + a2 * d1 + b1 * c2 + b2 * c1))) /\
   (!n. ring_of_num sqrt2i_field n = ((&n,&0),(&0,&0))) /\
   (!n. ring_of_int sqrt2i_field n = ((real_of_int n,&0),(&0,&0)))`,
  MP_TAC(ISPECL [`sqrt2_field`; `(&0:real,&0:real)`; `(-- &1:real,&0:real)`]
    SQZ_RING_OF_INT_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`sqrt2_field`; `(&0:real,&0:real)`; `(-- &1:real,&0:real)`]
    RING_OF_NUM_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`sqrt2_field`; `(&0:real,&0:real)`; `(-- &1:real,&0:real)`]
    QUADRATIC_RING_CLAUSES) THEN
  REWRITE_TAC[GSYM sqrt2i_field; SQRT2_FIELD_CLAUSES; RATIONAL_NUM;
              RATIONAL_NEG_EQ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* L is a number field.                                                      *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_FIELD_NUMBER_FIELD = prove
 (`field sqrt2i_field /\ number_field sqrt2i_field /\
   ring_char sqrt2i_field = 0`,
  ASM_SMT_TAC[SBQ_NUMBER_FIELD; sqrt2_field; sqrt2i_field; RATIONAL_NUM;
    RATIONAL_NEG_EQ; FLT4_RATIONAL_SQUARE_NE_2; REAL_LE_POW_2;
    NUMBER_FIELD_IMP_FIELD; number_field]);;

(* ------------------------------------------------------------------------- *)
(* The element i.                                                            *)
(* ------------------------------------------------------------------------- *)

let LFD_RING_POW_4 = prove
 (`!r x:A. ring_pow r x 4 =
           ring_mul r x
            (ring_mul r x (ring_mul r x (ring_mul r x (ring_1 r))))`,
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`;
              ring_pow]);;

let SQRT2I_I = prove
 (`((&0,&0),(&1,&0)) IN ring_carrier sqrt2i_field /\
   ((&0,&0),(&1,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) /\
   ring_pow sqrt2i_field ((&0,&0),(&1,&0)) 2 =
   ring_neg sqrt2i_field (ring_1 sqrt2i_field) /\
   ring_mul sqrt2i_field ((&0,&0),(&1,&0)) ((&0,&0),(&1,&0)) =
   ((-- &1,&0),(&0,&0))`,
  ASM_SIMP_TAC[SQRT2I_FIELD_CLAUSES; RATIONAL_NUM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN EXISTS_TAC `4` THEN
    ASM_SIMP_TAC[ARITH_EQ; LFD_RING_POW_4; SQRT2I_FIELD_CLAUSES; RATIONAL_NUM];
    REWRITE_TAC[SWG_RING_POW_23]] THEN
  REWRITE_TAC[SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The embeddings of F and of Q.                                             *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_EMBED = prove
 (`ring_monomorphism(sqrt2_field,sqrt2i_field) (\x. (x,(&0,&0))) /\
   ring_monomorphism(rational_field,sqrt2i_field)
                    (\r. ((r,&0),(&0,&0))) /\
   (!x. x IN ring_carrier sqrt2_field
        ==> ((x,(&0,&0)) IN ring_carrier(ring_of_integers sqrt2i_field) <=>
             x IN ring_carrier(ring_of_integers sqrt2_field)))`,
  SUBGOAL_THEN
   `ring_monomorphism(sqrt2_field,sqrt2i_field) (\x. (x,(&0,&0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`sqrt2_field`; `(&0:real,&0:real)`; `(-- &1:real,&0:real)`]
      RING_MONOMORPHISM_QUADRATIC_RING) THEN
    REWRITE_TAC[GSYM sqrt2i_field; SQRT2_FIELD_CLAUSES; RATIONAL_NUM;
                RATIONAL_NEG_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT; RING_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD;
                SQRT2I_FIELD_CLAUSES; PAIR_EQ; RATIONAL_NUM] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism sigma.                                                   *)
(* ------------------------------------------------------------------------- *)

let LFD_SIGMA = prove
 (`!a b c d. sqrt2i_sigma ((a,b),(c,d)) = ((a,--b),(c,--d))`,
  REWRITE_TAC[sqrt2i_sigma; sqrt2_conj]);;

let LFD_SIGMA_SIGMA = prove
 (`!z. sqrt2i_sigma(sqrt2i_sigma z) = z`,
  REWRITE_TAC[FORALL_PAIR_THM; LFD_SIGMA; REAL_NEG_NEG]);;

let LFD_SIGMA_HOM = prove
 (`ring_homomorphism(sqrt2i_field,sqrt2i_field) sqrt2i_sigma`,
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              LFD_SIGMA; SQRT2I_FIELD_CLAUSES; PAIR_EQ; RATIONAL_NEG_EQ;
              REAL_NEG_0] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let SQRT2I_SIGMA = prove
 (`ring_automorphism sqrt2i_field sqrt2i_sigma /\
   (!a b c d. sqrt2i_sigma ((a,b),(c,d)) = ((a,--b),(c,--d))) /\
   (!z. sqrt2i_sigma(sqrt2i_sigma z) = z) /\
   (!z. z IN ring_carrier sqrt2i_field
        ==> sqrt2i_sigma z IN ring_carrier sqrt2i_field) /\
   (!z. z IN ring_carrier(ring_of_integers sqrt2i_field)
        ==> sqrt2i_sigma z IN ring_carrier(ring_of_integers sqrt2i_field)) /\
   sqrt2i_sigma ((&0,&0),(&1,&0)) = ((&0,&0),(&1,&0)) /\
   (!x. sqrt2i_sigma (x,(&0,&0)) = (sqrt2_conj x,(&0,&0))) /\
   (!r. sqrt2i_sigma ((r,&0),(&0,&0)) = ((r,&0),(&0,&0)))`,
  REWRITE_TAC[LFD_SIGMA; LFD_SIGMA_SIGMA; REAL_NEG_0] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier sqrt2i_field
        ==> sqrt2i_sigma z IN ring_carrier sqrt2i_field`
  ASSUME_TAC THENL
   [MP_TAC LFD_SIGMA_HOM THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM; LFD_SIGMA_HOM; IN_IMAGE;
     LFD_SIGMA_SIGMA];
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INTEGERS LFD_SIGMA_HOM) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[sqrt2i_sigma; sqrt2_conj; REAL_NEG_0]]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation.                                                      *)
(* ------------------------------------------------------------------------- *)

let LFD_CONJ = prove
 (`!a b c d. quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) ((a,b),(c,d)) =
             ((a,b),(--c,--d))`,
  REWRITE_TAC[quadratic_conj; SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let SQRT2I_CONJ = prove
 (`ring_automorphism sqrt2i_field
     (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))) /\
   (!a b c d. quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))
                ((a,b),(c,d)) = ((a,b),(--c,--d))) /\
   (!z. quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))
          (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z) = z) /\
   (!z. sqrt2i_sigma (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z) =
        quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) (sqrt2i_sigma z))`,
  REWRITE_TAC[FORALL_PAIR_THM; LFD_CONJ; LFD_SIGMA; REAL_NEG_NEG] THEN
  ASM_SMT_TAC[RING_AUTOMORPHISM_QUADRATIC_CONJ; sqrt2i_field;
    SQRT2_FIELD_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ]);;

let LFD_CONJ_CARRIER = prove
 (`!z. z IN ring_carrier sqrt2i_field
       ==> quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z IN
           ring_carrier sqrt2i_field`,
  REWRITE_TAC[FORALL_PAIR_THM; LFD_CONJ; SQRT2I_FIELD_CLAUSES;
              RATIONAL_NEG_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The norm.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LFD_NORM = prove
 (`!a b c d. sqrt2i_norm ((a,b),(c,d)) =
             (a pow 2 + &2 * b pow 2 + c pow 2 + &2 * d pow 2) pow 2 -
             &8 * (a * b + c * d) pow 2`,
  REWRITE_TAC[sqrt2i_norm; quadratic_norm; SWG_RING_POW_23;
              SQRT2_FIELD_CLAUSES; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  REAL_ARITH_TAC);;

let LFD_NORM_MUL = prove
 (`!z w. sqrt2i_norm (ring_mul sqrt2i_field z w) =
         sqrt2i_norm z * sqrt2i_norm w`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2I_FIELD_CLAUSES; LFD_NORM] THEN
  CONV_TAC REAL_RING);;

let LFD_NORM_EQ_0 = prove
 (`!a b c d.
        rational a /\ rational b /\ rational c /\ rational d /\
        (a pow 2 + &2 * b pow 2 + c pow 2 + &2 * d pow 2) pow 2 -
        &8 * (a * b + c * d) pow 2 = &0
        ==> a = &0 /\ b = &0 /\ c = &0 /\ d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a pow 2 + &2 * b pow 2 + c pow 2 + &2 * d pow 2`;
                `&2 * (a * b + c * d)`] SWA_NORM_NZ) THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b) /\ q /\ (p ==> r) ==> (a /\ b /\ ~p ==> ~q) ==> r`) THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC REAL_RING;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_POW_EQ_0]);;

let SQRT2I_NORM = prove
 (`(!a b c d. sqrt2i_norm ((a,b),(c,d)) =
              (a pow 2 + &2 * b pow 2 + c pow 2 + &2 * d pow 2) pow 2 -
              &8 * (a * b + c * d) pow 2) /\
   (!z w. sqrt2i_norm (ring_mul sqrt2i_field z w) =
          sqrt2i_norm z * sqrt2i_norm w) /\
   sqrt2i_norm (ring_1 sqrt2i_field) = &1 /\
   (!r. sqrt2i_norm ((r,&0),(&0,&0)) = r pow 4) /\
   (!z. sqrt2i_norm (sqrt2i_sigma z) = sqrt2i_norm z) /\
   (!z. sqrt2i_norm (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z) =
        sqrt2i_norm z) /\
   (!z. z IN ring_carrier sqrt2i_field ==> rational(sqrt2i_norm z)) /\
   (!z. z IN ring_carrier sqrt2i_field
        ==> (sqrt2i_norm z = &0 <=> z = ring_0 sqrt2i_field))`,
  REWRITE_TAC[LFD_NORM_MUL; FORALL_PAIR_THM; SQRT2I_FIELD_CLAUSES; LFD_SIGMA;
    LFD_CONJ; LFD_NORM; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV;
    REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN RATIONAL_TAC;
    ASM_SMT_TAC[LFD_NORM_EQ_0]]);;

let SQRT2I_NORM_CONJUGATES = prove
 (`!z. z IN ring_carrier sqrt2i_field
       ==> ring_mul sqrt2i_field
             (ring_mul sqrt2i_field z
                (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z))
             (ring_mul sqrt2i_field (sqrt2i_sigma z)
                (sqrt2i_sigma
                   (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) z))) =
           ((sqrt2i_norm z,&0),(&0,&0))`,
  REWRITE_TAC[FORALL_PAIR_THM; LFD_CONJ; LFD_SIGMA; SQRT2I_FIELD_CLAUSES;
              LFD_NORM; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN CONV_TAC REAL_RING);;
