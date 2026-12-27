(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the Euclidean lattice step          *)
(* (reduction of a lattice of covolume sqrt 108 in dimension 3).             *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_HERMITE. A matrix A with det(A)^2 = 108 has an    *)
(* integer unimodular basis change whose first column gives a vector of      *)
(* squared length <= 7.72 and, when 1 <= 0.114 a^2 for that squared length   *)
(* a, whose second column gives one too.                                     *)
(* Also BEAL_KLEIN_VEC_SQ_NONNEG, BEAL_KLEIN_MAT_DET_BOUND (Hadamard),       *)
(* BEAL_KLEIN_MAT_COORD_BOUND (the Hadamard bound for the coordinates        *)
(* relative to the columns).                                                 *)
(*                                                                           *)
(* Proof sketch: choose the first two basis vectors u, v minimizing the      *)
(* squared lengths a, b lexicographically among oriented bases. The squared  *)
(* length c of u x v satisfies a (b - a/4) <= c <= a b, since shifting v by  *)
(* multiples of u cannot improve it. The same lower bound holds for u x w    *)
(* for any last basis vector w. Adjust w by multiples of v so that the       *)
(* inner product of the two cross products is at most c/2 in absolute        *)
(* value. Then the Gram determinant of the two (equal to 108 a) is at least  *)
(* 3/4 (a (b - a/4))^2.                                                      *)
(* The steps: BEAL_KLEIN_FINITE_HEIGHT, _SHORTEST, _PHYS_ADD_SCALE,          *)
(* _PHYS_VOL, _SHIFT, _AREA_LOWER, _AREA_AREA, _AREA_CALC, _SIZE_CALC.       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The image of an integer vector v under A is written out:                *)
(*   beal_klein_mat_mulvec A (beal_klein_ivec_cast v).                       *)
(* - BEAL_KLEIN_FINITE_HEIGHT is the finiteness of every sublevel set.       *)
(* - Decimals are fractions.                                                 *)
(* - An integer matrix is the triple (a,b,c) of its columns.                 *)
(* Proofs: BEAL_KLEIN_MAT_COORD_BOUND by Cramer's rule in coordinates; the   *)
(* minima of BEAL_KLEIN_SHORTEST by INF_FINITE_LEMMA on the image of a       *)
(* finite sublevel set; the rounding of BEAL_KLEIN_SHIFT by INTEGER_ROUND    *)
(* (Library/floor.ml).                                                       *)
(* Lemmas: BEAL_KLEIN_REAL_GEOMETRY_DET_MULVEC (Cramer), _SQ_BOUND,          *)
(* _COORD_LEMMA, _MIN (a function with finite sublevel sets has a minimum    *)
(* on a nonempty set), _HALF_SQ, _DET_SHIFT (shears keep the integer         *)
(* determinant).                                                             *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_linear.ml, Beal/beal_klein_map.ml (the casts).    *)
(* Used in Beal/beal_klein_geometry.ml (BEAL_KLEIN_HERMITE, for the          *)
(* geometry law BEAL_KLEIN_GEO_SHORT) and Beal/beal_klein_box.ml             *)
(* (BEAL_KLEIN_MAT_COORD_BOUND).                                             *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_VEC_SQ_NONNEG = prove
 (`!v. &0 <= beal_klein_vec_sq v`,
  SIMP_TAC[FORALL_PAIR_THM; beal_klein_vec_sq; beal_klein_vec_dot; REAL_LE_ADD;
    REAL_LE_SQUARE]);;

(* Hadamard.                                                                 *)

let BEAL_KLEIN_MAT_DET_BOUND = prove
 (`!a b c. beal_klein_mat_det (a,b,c) pow 2 <=
           beal_klein_vec_sq a * (beal_klein_vec_sq b * beal_klein_vec_sq c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_mat_det] THEN
  TRANS_TAC REAL_LE_TRANS `beal_klein_vec_sq a * beal_klein_vec_sq
    (beal_klein_vec_cross b c)` THEN
  ASM_SMT_TAC[REAL_LE_LMUL; BEAL_KLEIN_VEC_SQ_NONNEG;
    BEAL_KLEIN_VEC_SQ_CROSS; REAL_LE_POW_2]);;

(* Cramer's rule: a coordinate times the determinant is the determinant with *)
(* the image vector in place of the column.                                  *)

let BEAL_KLEIN_REAL_GEOMETRY_DET_MULVEC = prove
 (`!a b c x y z.
        beal_klein_mat_det (beal_klein_mat_mulvec (a,b,c) (x,y,z),b,c) =
        beal_klein_mat_det (a,b,c) * x /\
        beal_klein_mat_det (beal_klein_mat_mulvec (a,b,c) (x,y,z),c,a) =
        beal_klein_mat_det (a,b,c) * y /\
        beal_klein_mat_det (beal_klein_mat_mulvec (a,b,c) (x,y,z),a,b) =
        beal_klein_mat_det (a,b,c) * z`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

(* The Hadamard bound for the coordinates relative to the columns.           *)

let BEAL_KLEIN_MAT_COORD_BOUND = prove
 (`!a b c x y z.
        beal_klein_mat_det (a,b,c) pow 2 * x pow 2 <=
        beal_klein_vec_sq (beal_klein_mat_mulvec (a,b,c) (x,y,z)) *
        (beal_klein_vec_sq b * beal_klein_vec_sq c) /\
        beal_klein_mat_det (a,b,c) pow 2 * y pow 2 <=
        beal_klein_vec_sq (beal_klein_mat_mulvec (a,b,c) (x,y,z)) *
        (beal_klein_vec_sq c * beal_klein_vec_sq a) /\
        beal_klein_mat_det (a,b,c) pow 2 * z pow 2 <=
        beal_klein_vec_sq (beal_klein_mat_mulvec (a,b,c) (x,y,z)) *
        (beal_klein_vec_sq a * beal_klein_vec_sq b)`,
  ASM_SMT_TAC[BEAL_KLEIN_REAL_GEOMETRY_DET_MULVEC; REAL_POW_MUL;
    BEAL_KLEIN_MAT_DET_BOUND]);;

(* A real with square at most a natural number is at most that number.       *)

let BEAL_KLEIN_REAL_GEOMETRY_SQ_BOUND = prove
 (`!x n. x pow 2 <= &n ==> abs x <= &n`,
  ASM_SMT_TAC[REAL_LE_SQUARE_ABS; REAL_ABS_NUM; REAL_OF_NUM_POW;
    EXP_2; LE_SQUARE_REFL]);;

(* One coordinate of a vector of bounded height is bounded.                  *)

let BEAL_KLEIN_REAL_GEOMETRY_COORD_LEMMA = prove
 (`!s B p x n.
        s <= B /\ &0 <= p /\ &108 * x pow 2 <= s * p /\ abs(B * p) <= &n
        ==> abs x <= &n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_KLEIN_REAL_GEOMETRY_SQ_BOUND THEN
  SUBGOAL_THEN `s * p <= B * p` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC);;

(* Finitely many lattice vectors below a bound.                              *)

let BEAL_KLEIN_FINITE_HEIGHT = prove
 (`!A (B:real).
        beal_klein_mat_det A pow 2 = &108
        ==> FINITE {v:beal_klein_ivec |
                    beal_klein_vec_sq
                     (beal_klein_mat_mulvec A (beal_klein_ivec_cast v)) <=
                    B}`,
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC `a:beal_klein_vec` THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:beal_klein_vec`; `c:beal_klein_vec`; `B:real`] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC
   `abs(B * (beal_klein_vec_sq b * beal_klein_vec_sq c)) +
    abs(B * (beal_klein_vec_sq c * beal_klein_vec_sq a)) +
    abs(B * (beal_klein_vec_sq a * beal_klein_vec_sq b))`
   REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x:int | -- &N <= x /\ x <= &N} CROSS
    {x:int | -- &N <= x /\ x <= &N} CROSS
    {x:int | -- &N <= x /\ x <= &N}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG; SUBSET; FORALL_PAIR_THM; IN_ELIM_THM;
    IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN
  REWRITE_TAC[beal_klein_ivec_cast] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`a:beal_klein_vec`; `b:beal_klein_vec`; `c:beal_klein_vec`;
    `real_of_int x`; `real_of_int y`; `real_of_int z`]
   BEAL_KLEIN_MAT_COORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[int_le; int_neg_th; int_of_num_th;
    REAL_ARITH `--n <= x /\ x <= n <=> abs x <= n`] THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_REAL_GEOMETRY_COORD_LEMMA THENL
   [MAP_EVERY EXISTS_TAC
     [`beal_klein_vec_sq
        (beal_klein_mat_mulvec (a,b,c)
          (real_of_int x,real_of_int y,real_of_int z))`;
      `B:real`; `beal_klein_vec_sq b * beal_klein_vec_sq c`];
    MAP_EVERY EXISTS_TAC
     [`beal_klein_vec_sq
        (beal_klein_mat_mulvec (a,b,c)
          (real_of_int x,real_of_int y,real_of_int z))`;
      `B:real`; `beal_klein_vec_sq c * beal_klein_vec_sq a`];
    MAP_EVERY EXISTS_TAC
     [`beal_klein_vec_sq
        (beal_klein_mat_mulvec (a,b,c)
          (real_of_int x,real_of_int y,real_of_int z))`;
      `B:real`; `beal_klein_vec_sq a * beal_klein_vec_sq b`]] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; BEAL_KLEIN_VEC_SQ_NONNEG] THEN
  ASM_REAL_ARITH_TAC);;

(* A function with finite sublevel sets attains its minimum on a nonempty    *)
(* set.                                                                      *)

let BEAL_KLEIN_REAL_GEOMETRY_MIN = prove
 (`!(f:A->real) s.
        (!B. FINITE {v | f v <= B}) /\ ~(s = {})
        ==> ?u. u IN s /\ !v. v IN s ==> f u <= f v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:A` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPEC `IMAGE (f:A->real) {v | v IN s /\ f v <= f x0}`
    INF_FINITE_LEMMA) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* Minimize the first and then the second length among oriented bases.       *)

let BEAL_KLEIN_SHORTEST = prove
 (`!A. beal_klein_mat_det A pow 2 = &108
       ==> ?a b c:beal_klein_ivec.
              beal_klein_imat_det (a,b,c) = &1 /\
              beal_klein_vec_sq
               (beal_klein_mat_mulvec A (beal_klein_ivec_cast a)) <=
              beal_klein_vec_sq
               (beal_klein_mat_mulvec A (beal_klein_ivec_cast b)) /\
              !v w. beal_klein_imat_det (a,v,w) = &1
                    ==> beal_klein_vec_sq
                         (beal_klein_mat_mulvec A (beal_klein_ivec_cast b)) <=
                        beal_klein_vec_sq
                         (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\v:beal_klein_ivec.
        beal_klein_vec_sq (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))`;
    `{u:beal_klein_ivec | ?v w. beal_klein_imat_det (u,v,w) = &1}`]
   BEAL_KLEIN_REAL_GEOMETRY_MIN) THEN
  ASM_SIMP_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM;
    BEAL_KLEIN_FINITE_HEIGHT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_klein_imat_one; BEAL_KLEIN_IMAT_DET_ONE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:beal_klein_ivec` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `v0:beal_klein_ivec` (X_CHOOSE_TAC `w0:beal_klein_ivec`))
   (LABEL_TAC "min1"))) THEN
  MP_TAC(ISPECL
   [`\v:beal_klein_ivec.
        beal_klein_vec_sq (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))`;
    `{v:beal_klein_ivec | ?w. beal_klein_imat_det (u,v,w) = &1}`]
   BEAL_KLEIN_REAL_GEOMETRY_MIN) THEN
  ASM_SIMP_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM;
    BEAL_KLEIN_FINITE_HEIGHT] THEN ASM_SMT_TAC[beal_klein_imat_det;
    BEAL_KLEIN_IVEC_DOT_CROSS_ROTATE]);;

let BEAL_KLEIN_PHYS_ADD_SCALE = prove
 (`!A (v:beal_klein_ivec) (u:beal_klein_ivec) (n:int).
        beal_klein_mat_mulvec A
         (beal_klein_ivec_cast
           (beal_klein_ivec_add v (beal_klein_ivec_scale n u))) =
        beal_klein_vec_add
         (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))
         (beal_klein_vec_scale (real_of_int n)
           (beal_klein_mat_mulvec A (beal_klein_ivec_cast u)))`,
  REWRITE_TAC[BEAL_KLEIN_ISMAP_CAST_VEC_ADD; BEAL_KLEIN_ISMAP_CAST_VEC_SCALE;
              BEAL_KLEIN_MAT_MULVEC_ADD; BEAL_KLEIN_MAT_MULVEC_SCALE]);;

let BEAL_KLEIN_PHYS_VOL = prove
 (`!A (u:beal_klein_ivec) (v:beal_klein_ivec) (w:beal_klein_ivec).
        beal_klein_imat_det (u,v,w) = &1
        ==> beal_klein_vec_dot
             (beal_klein_mat_mulvec A (beal_klein_ivec_cast u))
             (beal_klein_vec_cross
               (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))
               (beal_klein_mat_mulvec A (beal_klein_ivec_cast w))) =
            beal_klein_mat_det A`,
  ASM_SMT_TAC[BEAL_KLEIN_MAT_DET_MUL; BEAL_KLEIN_ISMAP_CAST_DET;
    beal_klein_imat_cast; beal_klein_mat_mul; beal_klein_mat_det]);;

(* A product with a factor of absolute value at most one half.               *)

let BEAL_KLEIN_REAL_GEOMETRY_HALF_SQ = prove
 (`!x s. abs x <= &1 / &2 ==> (x * s) pow 2 <= s pow 2 / &4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= s pow 2 * ((&1 / &2 - x) * (&1 / &2 + x))` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    REAL_ARITH_TAC]);;

(* Rounding the projection.                                                  *)

let BEAL_KLEIN_SHIFT = prove
 (`!u v. &0 < beal_klein_vec_sq u
         ==> ?n:int.
                beal_klein_vec_dot u
                 (beal_klein_vec_add v
                   (beal_klein_vec_scale (real_of_int n) u)) pow 2 <=
                beal_klein_vec_sq u pow 2 / &4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beal_klein_vec_dot u v / beal_klein_vec_sq u`
    INTEGER_ROUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `--(int_of_real r)` THEN
  ASM_SIMP_TAC[BEAL_KLEIN_VEC_DOT_ADD; BEAL_KLEIN_VEC_DOT_SCALE; int_neg_th;
    REAL_OF_INT_OF_REAL; GSYM beal_klein_vec_sq] THEN
  SUBGOAL_THEN
   `beal_klein_vec_dot u v + --r * beal_klein_vec_sq u =
    (beal_klein_vec_dot u v / beal_klein_vec_sq u - r) * beal_klein_vec_sq u`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < beal_klein_vec_sq u` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC BEAL_KLEIN_REAL_GEOMETRY_HALF_SQ THEN ASM_REWRITE_TAC[]]);;

(* Shears and the exchange of the last two columns with a sign keep the      *)
(* determinant (for the proofs of BEAL_KLEIN_AREA_LOWER and                  *)
(* BEAL_KLEIN_HERMITE).                                                      *)

let BEAL_KLEIN_REAL_GEOMETRY_DET_SHIFT = prove
 (`(!u v w n. beal_klein_imat_det
               (u,beal_klein_ivec_add v (beal_klein_ivec_scale n u),w) =
              beal_klein_imat_det (u,v,w)) /\
   (!u v w n. beal_klein_imat_det
               (u,v,beal_klein_ivec_add w (beal_klein_ivec_scale n v)) =
              beal_klein_imat_det (u,v,w)) /\
   (!u v w. beal_klein_imat_det (u,w,beal_klein_ivec_neg v) =
            beal_klein_imat_det (u,v,w))`,
  REPEAT CONJ_TAC THEN BEAL_KLEIN_LINEAR_INT_TAC);;

(* Lower bound for the squared length of a cross product, by shifting along  *)
(* u.                                                                        *)

let BEAL_KLEIN_AREA_LOWER = prove
 (`!A (u:beal_klein_ivec) (b:real).
        &0 < beal_klein_vec_sq
              (beal_klein_mat_mulvec A (beal_klein_ivec_cast u)) /\
        (!v w. beal_klein_imat_det (u,v,w) = &1
               ==> b <= beal_klein_vec_sq
                         (beal_klein_mat_mulvec A (beal_klein_ivec_cast v)))
        ==> !v w. beal_klein_imat_det (u,v,w) = &1
                  ==> beal_klein_vec_sq
                       (beal_klein_mat_mulvec A (beal_klein_ivec_cast u)) *
                      (b - beal_klein_vec_sq
                            (beal_klein_mat_mulvec A
                              (beal_klein_ivec_cast u)) / &4) <=
                      beal_klein_vec_sq
                       (beal_klein_vec_cross
                         (beal_klein_mat_mulvec A (beal_klein_ivec_cast u))
                         (beal_klein_mat_mulvec A (beal_klein_ivec_cast v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`beal_klein_mat_mulvec A (beal_klein_ivec_cast
    v)`] o MATCH_MP BEAL_KLEIN_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_klein_ivec_add v (beal_klein_ivec_scale n u)`;
    `w:beal_klein_ivec`]) THEN
  ASM_REWRITE_TAC[BEAL_KLEIN_REAL_GEOMETRY_DET_SHIFT;
                  BEAL_KLEIN_PHYS_ADD_SCALE] THEN
  MP_TAC(SPECL
   [`beal_klein_mat_mulvec A (beal_klein_ivec_cast u)`;
    `beal_klein_vec_add
      (beal_klein_mat_mulvec A (beal_klein_ivec_cast v))
      (beal_klein_vec_scale (real_of_int n)
        (beal_klein_mat_mulvec A (beal_klein_ivec_cast u)))`]
   BEAL_KLEIN_VEC_SQ_CROSS) THEN
  REWRITE_TAC[BEAL_KLEIN_VEC_CROSS_ADD; BEAL_KLEIN_VEC_CROSS_SCALE;
              BEAL_KLEIN_VEC_CROSS_SELF; BEAL_KLEIN_VEC_SCALE_ZERO;
              BEAL_KLEIN_VEC_ADD_ZERO] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_LMUL o CONJ (MATCH_MP REAL_LT_IMP_LE
   (ASSUME `&0 < beal_klein_vec_sq
                   (beal_klein_mat_mulvec A (beal_klein_ivec_cast u))`))) THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

(* The Gram determinant of two cross products.                               *)

let BEAL_KLEIN_AREA_AREA = prove
 (`!u v w.
        beal_klein_vec_sq (beal_klein_vec_cross u v) *
        beal_klein_vec_sq (beal_klein_vec_cross u w) -
        beal_klein_vec_dot (beal_klein_vec_cross u v)
                           (beal_klein_vec_cross u w) pow 2 =
        beal_klein_vec_dot u (beal_klein_vec_cross v w) pow 2 *
        beal_klein_vec_sq u`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_AREA_CALC = prove
 (`!a b c e f:real.
        &0 < a /\ a <= b /\
        a * (b - a / &4) <= c /\ c <= a * b /\
        a * (b - a / &4) <= e /\ f <= c pow 2 / &4 /\
        c * e - f = &108 * a
        ==> a * (b - a / &4) pow 2 <= &144`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `m = a * (b - a / &4)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `c <= &3 * m` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= a * (&2 * b - &3 / &4 * a)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * m <= c * e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (c - m) * (&3 * m - c)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `a:real` THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIZE_CALC = prove
 (`!a b:real.
        &0 < a /\ a <= b /\ a * (b - a / &4) pow 2 <= &144
        ==> a <= &772 / &100 /\
            (&1 <= &114 / &1000 * a pow 2 ==> b <= &772 / &100)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a <= &772 / &100` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&772 / &100 * &5 pow 2 <= a * (b - a / &4) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        ASM_REAL_ARITH_TAC;
        CONV_TAC REAL_RAT_REDUCE_CONV;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&296 / &100 <= a` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `a pow 2 < (&296 / &100) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * (&772 / &100 - a / &4) pow 2 <= &144` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `a * (b - a / &4) pow 2` THEN ASM_SMT_TAC[REAL_LE_LMUL;
      REAL_POW_LE2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (a - &296 / &100) *
          ((&772 / &100) pow 2 - &772 / &100 / &2 * (a + &296 / &100) +
           (a pow 2 + a * &296 / &100 + (&296 / &100) pow 2) / &16)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC]);;

(* A short vector and (unless this one is very short) a second; they form    *)
(* part of a unimodular basis.                                               *)

let BEAL_KLEIN_HERMITE = prove
 (`!A. beal_klein_mat_det A pow 2 = &108
       ==> ?a b c:beal_klein_ivec.
              beal_klein_imat_det (a,b,c) = &1 /\
              beal_klein_vec_sq
               (beal_klein_mat_mulvec A (beal_klein_ivec_cast a)) <=
              &772 / &100 /\
              (&1 <= &114 / &1000 *
                     beal_klein_vec_sq
                      (beal_klein_mat_mulvec A (beal_klein_ivec_cast a))
                     pow 2
               ==> beal_klein_vec_sq
                    (beal_klein_mat_mulvec A (beal_klein_ivec_cast b)) <=
                   &772 / &100)`,
  (* The images pa, pb, pc of the basis vectors, the squared lengths, the    *)
  (* cross products, the adjusted third vector w and the cross product q of  *)
  (* pa with its image.                                                      *)
  let pa = `beal_klein_mat_mulvec A (beal_klein_ivec_cast a)`
  and pb = `beal_klein_mat_mulvec A (beal_klein_ivec_cast b)`
  and pc = `beal_klein_mat_mulvec A (beal_klein_ivec_cast c)` in
  let sqa = mk_comb(`beal_klein_vec_sq`,pa)
  and sqb = mk_comb(`beal_klein_vec_sq`,pb)
  and cab = list_mk_comb(`beal_klein_vec_cross`,[pa;pb])
  and cac = list_mk_comb(`beal_klein_vec_cross`,[pa;pc]) in
  let sqcab = mk_comb(`beal_klein_vec_sq`,cab) in
  let q = list_mk_comb(`beal_klein_vec_add`,
           [cac; list_mk_comb(`beal_klein_vec_scale`,[`real_of_int n`;cab])])
  and w = `beal_klein_ivec_add c (beal_klein_ivec_scale n b)` in
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_KLEIN_SHORTEST) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:beal_klein_ivec` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:beal_klein_ivec` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:beal_klein_ivec` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hmin"))) THEN
  ASM_REWRITE_TAC[] THEN
  (* The shortest vector is not zero (Hadamard).                             *)
  SUBGOAL_THEN (mk_binary "real_lt" (`&0`,sqa)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [pa; pb; pc] BEAL_KLEIN_MAT_DET_BOUND) THEN
    ASM_SIMP_TAC[beal_klein_mat_det; BEAL_KLEIN_PHYS_VOL] THEN
    MP_TAC(SPEC pa BEAL_KLEIN_VEC_SQ_NONNEG) THEN
    ASM_CASES_TAC (mk_eq(sqa,`&0`)) THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_SIZE_CALC THEN ASM_REWRITE_TAC[] THEN
  (* The lower bound for the areas, and its instance for the second vector.  *)
  MP_TAC(ISPECL [`A:beal_klein_mat`; `a:beal_klein_ivec`; sqb]
    BEAL_KLEIN_AREA_LOWER) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "lower")] THEN
  USE_THEN "lower" (MP_TAC o SPECL
   [`b:beal_klein_ivec`; `c:beal_klein_ivec`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_binary "real_lt" (`&0`,sqcab)) ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  (* Adjust the third vector along the second; the instance of the lower     *)
  (* bound for it.                                                           *)
  MP_TAC(ISPECL [cab; cac] BEAL_KLEIN_SHIFT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  USE_THEN "lower" (MP_TAC o SPECL [w; `beal_klein_ivec_neg b`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_KLEIN_REAL_GEOMETRY_DET_SHIFT];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_KLEIN_PHYS_ADD_SCALE; BEAL_KLEIN_VEC_CROSS_ADD;
              BEAL_KLEIN_VEC_CROSS_SCALE] THEN
  DISCH_TAC THEN
  (* The Gram determinant of the two cross products.                         *)
  MP_TAC(ISPECL [`A:beal_klein_mat`; `a:beal_klein_ivec`;
                 `b:beal_klein_ivec`; w] BEAL_KLEIN_PHYS_VOL) THEN
  ASM_SMT_TAC[BEAL_KLEIN_REAL_GEOMETRY_DET_SHIFT; BEAL_KLEIN_PHYS_ADD_SCALE;
    BEAL_KLEIN_AREA_AREA; BEAL_KLEIN_VEC_CROSS_ADD; BEAL_KLEIN_VEC_CROSS_SCALE;
    BEAL_KLEIN_AREA_CALC; BEAL_KLEIN_VEC_SQ_CROSS; REAL_LE_POW_2]);;
