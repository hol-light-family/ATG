(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the canonical lattice lemma.        *)
(*                                                                           *)
(* If L is a matrix of volume 1 that passes the test on its lattice          *)
(* (beal_klein_ready L), then                                                *)
(*  - Gamma L (beal_klein_gamma L) contains the lattice                      *)
(*    (BEAL_KLEIN_GEO_GAMMA_LATTICE);                                        *)
(*  - volumes in Gamma L have denominator dividing 108                       *)
(*    (BEAL_KLEIN_GEO_GAMMA_VOL);                                            *)
(*  - Gamma L is additive (BEAL_KLEIN_GEO_GAMMA_ADD);                        *)
(*  - the good-prime test holds (BEAL_KLEIN_GEO_GOOD).                       *)
(* The proof uses the valuation subrings of the reals. Integrality at 7 for  *)
(* additivity comes by multiplying by 108 to return to the lattice.          *)
(* BEAL_KLEIN_GEO_GAMMA_IFF characterizes Gamma L as the lattice scaled by   *)
(* 1/108, intersected with the local physical lattices at 2 and 3.           *)
(*                                                                           *)
(* Theorems: BEAL_KLEIN_GEO_GAMMA_LATTICE, _GAMMA_COLS, _GAMMA_VOL, _CRAMER, *)
(* _GAMMA_COORD, _GAMMA_IFF, _GAMMA_ADD, _GAMMA_SCALE, _GAMMA_COMB, _GOOD,   *)
(* and the auxiliary BEAL_KLEIN_GEO_TEST_VAL, _VAL_DELTA, _VOL108.           *)
(* BEAL_KLEIN_GEO_GOOD is one of the geometry laws                           *)
(* (Beal/beal_klein_geometry.ml).                                            *)
(* The valuation subrings are written as in Beal/beal_klein_geometry_val.ml  *)
(* (valuation_subring real_ring V, with beal_klein_geo_small,                *)
(* beal_klein_geo_unit, beal_klein_geo_size_le).                             *)
(*                                                                           *)
(* Lemmas: BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE (a matrix is a        *)
(* triple of columns), _CRAMER_ID (the identity of the rule of Cramer),      *)
(* _UNIT_POW, _UNIT_108 (108 is a unit at a valuation above a prime p > 3),  *)
(* _IFF_AUX (a lemma inside the proof of BEAL_KLEIN_GEO_GAMMA_IFF),          *)
(* _CRAMER_READY (BEAL_KLEIN_GEO_CRAMER for a ready lattice: the last step   *)
(* of BEAL_KLEIN_GEO_GOOD).                                                  *)
(* Inputs: Beal/beal_klein_lattice.ml,                                       *)
(* Beal/beal_klein_geometry_val_integer.ml,                                  *)
(* Beal/beal_klein_geometry_local_bound.ml.                                  *)
(* Priority: real (int and num quantities are annotated).                    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "ANT/valuation_ring.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_geometry_val.ml";;
needs "Beal/beal_klein_geometry_val_integer.ml";;
needs "Beal/beal_klein_geometry_local_bound.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_GEO_TEST_VAL = prove
 (`!V x. valuation_subring real_ring V /\ beal_klein_test x
         ==> beal_klein_geo_size_le V (beal_klein_geo_data x)`,
  ASM_SMT_TAC[beal_klein_test; beal_klein_geo_data;
    beal_klein_geo_size_le; BEAL_KLEIN_GEOMETRY_VAL_IN_INTEGER]);;

let BEAL_KLEIN_GEO_VAL_DELTA = prove
 (`!V. valuation_subring real_ring V ==> beal_klein_delta IN V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`V:real->bool`; `beal_klein_delta`]
    BEAL_KLEIN_GEOMETRY_VAL_IN_OR_INV) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; BEAL_KLEIN_DELTA_POS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_delta = &108 * inv beal_klein_delta`
  SUBST1_TAC THENL
   [MP_TAC BEAL_KLEIN_DELTA_SQ THEN MP_TAC BEAL_KLEIN_DELTA_POS THEN
    CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_VAL_IN_MUL;
                 BEAL_KLEIN_GEOMETRY_VAL_IN_NUM]]);;

let BEAL_KLEIN_GEO_VOL108 = prove
 (`!A. &108 * beal_klein_mat_vol A = beal_klein_delta * beal_klein_mat_det A`,
  GEN_TAC THEN REWRITE_TAC[beal_klein_mat_vol] THEN
  MP_TAC BEAL_KLEIN_DELTA_SQ THEN MP_TAC BEAL_KLEIN_DELTA_POS THEN
  CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_GEO_GAMMA_LATTICE = prove
 (`!L x. beal_klein_ready L /\ beal_klein_in_l L x ==> beal_klein_gamma L x`,
  ASM_SIMP_TAC[beal_klein_ready; beal_klein_gamma; BEAL_KLEIN_IN_L_IN_Q]);;

let BEAL_KLEIN_GEO_GAMMA_COLS = prove
 (`!L. beal_klein_ready L ==> beal_klein_mat_cols L (beal_klein_gamma L)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_mat_cols] THEN
  MESON_TAC[BEAL_KLEIN_GEO_GAMMA_LATTICE; BEAL_KLEIN_IN_L_A;
            BEAL_KLEIN_IN_L_B; BEAL_KLEIN_IN_L_C]);;

(* A matrix is a triple of columns.                                          *)

let BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE = prove
 (`!P. (!A:beal_klein_mat. P A) <=> (!a b c. P (a,b,c))`,
  REWRITE_TAC[FORALL_PAIR_THM]);;

(* Volumes in Gamma have denominator dividing 108.                           *)

let BEAL_KLEIN_GEO_GAMMA_VOL = prove
 (`!L A. beal_klein_ready L /\ beal_klein_mat_cols A (beal_klein_gamma L)
         ==> integer(&108 * beal_klein_mat_vol A)`,
  GEN_TAC THEN
  GEN_REWRITE_TAC I [BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_mat_cols; beal_klein_gamma] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_ISZ THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`L:beal_klein_mat`; `(a,b,c):beal_klein_mat`]
      BEAL_KLEIN_IN_Q_VOL) THEN
    ASM_SMT_TAC[beal_klein_mat_cols; beal_klein_ready; int_mul_th;
      int_of_num_th; INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `V:real->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_KLEIN_GEO_VOL108] THEN
  SUBGOAL_THEN
   `&p * beal_klein_delta * beal_klein_mat_det (a,b,c) =
    (&p * beal_klein_mat_det (a,b,c)) * beal_klein_delta`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_SMALL_MUL THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_VAL_DELTA] THEN
  MP_TAC(SPECL [`V:real->bool`; `a:beal_klein_vec`]
    BEAL_KLEIN_GEO_TEST_VAL) THEN
  MP_TAC(SPECL [`V:real->bool`; `b:beal_klein_vec`]
    BEAL_KLEIN_GEO_TEST_VAL) THEN
  MP_TAC(SPECL [`V:real->bool`; `c:beal_klein_vec`]
    BEAL_KLEIN_GEO_TEST_VAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `p = 7` THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEO_DET_BAD];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_geo_unit V (&7)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEO_VAL_PRIME THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC PRIME_CONV;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SMALL_MUL; BEAL_KLEIN_GEO_DET_INT;
    BEAL_KLEIN_GEO_PHYSICAL_INT]);;

(* The identity inside the rule of Cramer.                                   *)

let BEAL_KLEIN_GEOMETRY_CANONICAL_CRAMER_ID = prove
 (`!a b c v s.
        beal_klein_mat_mulvec (a,b,c)
         (s * beal_klein_mat_vol (v,b,c),s * beal_klein_mat_vol (v,c,a),
          s * beal_klein_mat_vol (v,a,b)) =
        beal_klein_vec_scale (s * beal_klein_mat_vol (a,b,c)) v`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_mat_vol; real_div] THEN
  REWRITE_TAC(BEAL_KLEIN_MAT_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

(* The rule of Cramer with cyclic volumes as coordinates.                    *)

let BEAL_KLEIN_GEO_CRAMER = prove
 (`!a b c v s.
        integer(s * beal_klein_mat_vol (v,b,c)) /\
        integer(s * beal_klein_mat_vol (v,c,a)) /\
        integer(s * beal_klein_mat_vol (v,a,b))
        ==> beal_klein_in_l (a,b,c) (beal_klein_vec_scale (s *
          beal_klein_mat_vol (a,b,c)) v)`,
  ASM_SMT_TAC[beal_klein_in_l; beal_klein_ivec_cast; REAL_OF_INT_OF_REAL;
    BEAL_KLEIN_GEOMETRY_CANONICAL_CRAMER_ID]);;

let BEAL_KLEIN_GEO_GAMMA_COORD = prove
 (`!L A x. beal_klein_ready L /\ beal_klein_mat_cols A (beal_klein_gamma L) /\
   beal_klein_gamma L x
           ==> beal_klein_in_l A (beal_klein_vec_scale (&108 *
             beal_klein_mat_vol A) x)`,
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE;
    beal_klein_mat_cols; BEAL_KLEIN_GEO_CRAMER; BEAL_KLEIN_GEO_GAMMA_VOL]);;

(* For BEAL_KLEIN_GEO_GAMMA_IFF: 108 is a unit at the valuations above a     *)
(* prime p > 3, and a lemma (a is an integer if 108^n a is one and a is in V *)
(* whenever the data of x are).                                              *)

let BEAL_KLEIN_GEOMETRY_CANONICAL_UNIT_POW = prove
 (`!V s n. valuation_subring real_ring V /\ beal_klein_geo_unit V s
           ==> beal_klein_geo_unit V (s pow n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[real_pow; BEAL_KLEIN_GEOMETRY_VAL_UNIT_1] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_UNIT_MUL THEN ASM_REWRITE_TAC[]);;

let BEAL_KLEIN_GEOMETRY_CANONICAL_UNIT_108 = prove
 (`!V (p:num).
        valuation_subring real_ring V /\ prime p /\
        beal_klein_geo_small V (&p) /\ ~(p <= 3)
        ==> beal_klein_geo_unit V (&108)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_geo_unit V (&2) /\ beal_klein_geo_unit V (&3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_KLEIN_GEO_VAL_PRIME THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL [CONV_TAC PRIME_CONV; ASM_ARITH_TAC]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&108 = &2 * &2 * &3 * &3 * &3` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC BEAL_KLEIN_GEO_UNIT_MUL THEN ASM_REWRITE_TAC[]));;

let BEAL_KLEIN_GEOMETRY_CANONICAL_IFF_AUX = prove
 (`!x a n.
        integer(&108 pow n * a) /\
        (!(p:num) V. prime p /\ p <= 3 /\
                     valuation_subring real_ring V /\
                     beal_klein_geo_small V (&p)
                     ==> beal_klein_geo_size_le V x) /\
        (!V. valuation_subring real_ring V /\
             beal_klein_geo_size_le V (beal_klein_geo_data x)
             ==> a IN V)
        ==> integer a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_KLEIN_GEO_ISZ THEN CONJ_TAC THENL
   [ASM_SMT_TAC[int_pow_th; int_of_num_th; INT_POW_EQ_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `V:real->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_SMALL_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p <= 3` THENL
   [ASM_SIMP_TAC[BEAL_KLEIN_GEO_SIZE_DATA];
    ALL_TAC] THEN
  MP_TAC(SPECL [`V:real->bool`; `&108 pow n`; `a:real`]
    BEAL_KLEIN_GEOMETRY_VAL_UNIT_MUL_IN) THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEOMETRY_CANONICAL_UNIT_POW;
    BEAL_KLEIN_GEOMETRY_CANONICAL_UNIT_108;
      BEAL_KLEIN_GEOMETRY_VAL_IN_INTEGER]);;

(* To be in Gamma is to be in the lattice scaled by 1/108 with, in addition, *)
(* local integrality in physical coordinates at 2 and 3.                     *)

let BEAL_KLEIN_GEO_GAMMA_IFF = prove
 (`!L x. beal_klein_ready L
         ==> (beal_klein_gamma L x <=>
              beal_klein_in_l L (beal_klein_vec_scale (&108) x) /\
              !(p:num) V. prime p /\ p <= 3 /\
                          valuation_subring real_ring V /\
                            beal_klein_geo_small V (&p)
                          ==> beal_klein_geo_size_le V x)`,
  REPEAT STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_KLEIN_GEO_GAMMA_COORD; BEAL_KLEIN_GEO_GAMMA_COLS;
        beal_klein_ready];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC BEAL_KLEIN_GEO_PHYSICAL_INT THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_KLEIN_GEO_VAL_PRIME THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [CONV_TAC PRIME_CONV; ASM_ARITH_TAC];
        ASM_SMT_TAC[BEAL_KLEIN_GEO_TEST_VAL; beal_klein_gamma]]];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[beal_klein_gamma] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_klein_in_q; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_test (beal_klein_vec_scale (&108) x)` MP_TAC THENL
   [ASM_MESON_TAC[beal_klein_ready]; ALL_TAC] THEN
  REWRITE_TAC[beal_klein_test; BEAL_KLEIN_GEO_K_SCALE;
              BEAL_KLEIN_GEO_H_SCALE; BEAL_KLEIN_GEO_T_SCALE] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_CANONICAL_IFF_AUX THEN
  EXISTS_TAC `x:beal_klein_vec` THENL
   [EXISTS_TAC `4`; EXISTS_TAC `6`; EXISTS_TAC `14`] THEN
  ASM_SIMP_TAC[beal_klein_geo_data; beal_klein_geo_size_le]);;

let BEAL_KLEIN_GEO_GAMMA_ADD = prove
 (`!L x y. beal_klein_ready L /\ beal_klein_gamma L x /\ beal_klein_gamma L y
           ==> beal_klein_gamma L (beal_klein_vec_add x y)`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_GAMMA_IFF; BEAL_KLEIN_VEC_SCALE_ADD;
    BEAL_KLEIN_IN_L_ADD; BEAL_KLEIN_GEO_SIZE_ADD]);;

let BEAL_KLEIN_GEO_GAMMA_SCALE = prove
 (`!L x (n:int). beal_klein_ready L /\ beal_klein_gamma L x
                 ==> beal_klein_gamma L (beal_klein_vec_scale (real_of_int n)
                   x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_GAMMA_IFF] THEN
  ASM_SMT_TAC[BEAL_KLEIN_VEC_SCALE_SCALE; BEAL_KLEIN_IN_L_SCALE;
    BEAL_KLEIN_GEO_SIZE_SCALE_LE; BEAL_KLEIN_GEO_VALCAST]);;

let BEAL_KLEIN_GEO_GAMMA_COMB = prove
 (`!L A (v:beal_klein_ivec).
        beal_klein_ready L /\ beal_klein_mat_cols A (beal_klein_gamma L)
        ==> beal_klein_gamma L (beal_klein_mat_mulvec A (beal_klein_ivec_cast
          v))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_mat_cols; beal_klein_mat_mulvec;
              beal_klein_ivec_cast] THEN
  MESON_TAC[BEAL_KLEIN_GEO_GAMMA_ADD; BEAL_KLEIN_GEO_GAMMA_SCALE]);;

(* The rule of Cramer for a ready lattice (the last step of                  *)
(* BEAL_KLEIN_GEO_GOOD).                                                     *)

let BEAL_KLEIN_GEOMETRY_CANONICAL_CRAMER_READY = prove
 (`!L v s.
        beal_klein_ready L /\
        (!b c. beal_klein_gamma L b /\ beal_klein_gamma L c
               ==> integer(s * beal_klein_mat_vol (v,b,c)))
        ==> beal_klein_in_l L (beal_klein_vec_scale s v)`,
  GEN_REWRITE_TAC I [BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE] THEN
  MAP_EVERY X_GEN_TAC
   [`la:beal_klein_vec`; `lb:beal_klein_vec`; `lc:beal_klein_vec`;
    `v:beal_klein_vec`; `s:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`la:beal_klein_vec`; `lb:beal_klein_vec`; `lc:beal_klein_vec`;
    `v:beal_klein_vec`; `s:real`] BEAL_KLEIN_GEO_CRAMER) THEN
  ASM_SMT_TAC[beal_klein_ready; BEAL_KLEIN_GEO_GAMMA_COLS;
    beal_klein_mat_cols]);;

(* The good prime test. For a prime p >= 5 other than 7, if the data are     *)
(* integers divisible by p, scaling the vector by 1/p preserves the          *)
(* integrality of the data.                                                  *)

let BEAL_KLEIN_GEO_GOOD = prove
 (`!L v (p:num).
        prime p /\ 5 <= p /\ ~(p = 7) /\
        beal_klein_ready L /\ beal_klein_in_q L v /\
        integer(beal_klein_phys_bigk v / &p) /\
        integer(beal_klein_phys_h v / &p) /\
        integer(beal_klein_phys_bigt v / &p)
        ==> beal_klein_test (beal_klein_vec_scale (inv(&p)) v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a. integer(a / &p) ==> integer a` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `a = a / &p * &p` SUBST1_TAC THENL
     [UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_gamma L v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_klein_gamma; beal_klein_test]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_gamma L (beal_klein_vec_scale (inv(&p)) v)`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[beal_klein_gamma]] THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEO_GAMMA_IFF] THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEO_SIZE_SCALE_LE; BEAL_KLEIN_GEOMETRY_VAL_UNIT_IN;
      BEAL_KLEIN_GEO_UNIT_INV; BEAL_KLEIN_GEO_VAL_PRIME;
        BEAL_KLEIN_GEO_GAMMA_IFF];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` BEAL_KLEIN_GEO_EXISTS_VAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_klein_geo_unit V (&7)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEO_VAL_PRIME THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC PRIME_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_klein_geo_size_lt V v` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_GEO_PHYSICAL_SMALL THEN
    ASM_REWRITE_TAC[beal_klein_geo_data; beal_klein_geo_size_lt] THEN
    SUBGOAL_THEN `!a. integer(a / &p) ==> beal_klein_geo_small V a`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `a = &p * a / &p` SUBST1_TAC THENL
     [UNDISCH_TAC `~(&p = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_KLEIN_GEO_SMALL_MUL; BEAL_KLEIN_GEOMETRY_VAL_IN_INTEGER];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_KLEIN_VEC_SCALE_SCALE] THEN
  MATCH_MP_TAC BEAL_KLEIN_GEOMETRY_CANONICAL_CRAMER_READY THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`L:beal_klein_mat`; `(v,b,c):beal_klein_mat`]
    BEAL_KLEIN_GEO_GAMMA_VOL) THEN
  ASM_REWRITE_TAC[beal_klein_mat_cols] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`V:real->bool`; `p:num`;
    `int_of_real(&108 * beal_klein_mat_vol (v,b,c))`]
   BEAL_KLEIN_GEO_DVD_OF_SMALL) THEN
  ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEO_VOL108; BEAL_KLEIN_GEO_SMALL_MUL;
     BEAL_KLEIN_GEO_VAL_DELTA; BEAL_KLEIN_GEO_DET_SMALL;
     BEAL_KLEIN_GEO_PHYSICAL_INT; BEAL_KLEIN_GEO_TEST_VAL; beal_klein_gamma];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (MP_TAC o AP_TERM `real_of_int`)) THEN
  ASM_SIMP_TAC[REAL_OF_INT_OF_REAL; int_mul_th; int_of_num_th] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(&108 * inv(&p)) * beal_klein_mat_vol (v,b,c) = real_of_int m`
   (fun th -> REWRITE_TAC[th; INTEGER_REAL_OF_INT]) THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `~(&p = &0)` THEN
  CONV_TAC REAL_FIELD);;
