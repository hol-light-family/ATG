(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the size of the boxes for the final *)
(* searches.                                                                 *)
(*                                                                           *)
(* Suppose a triple in Gamma gives the model specified by one of the boxes   *)
(* and is blocked at 2 and 3. The saturation result then gives integral      *)
(* coordinates for the lift of the solution. This file shows that their      *)
(* absolute values are <= 100, so that they are within the search region for *)
(* that model: the lower bounds for the invariants control each of the three *)
(* column lengths (BEAL_KLEIN_BOX_WEIGHT_BOUND), and Hadamard then does it   *)
(* (BEAL_KLEIN_BOX_COORDINATE, with BEAL_KLEIN_MAT_COORD_BOUND).             *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_BOX_EXCLUDE (closing a box).                      *)
(*                                                                           *)
(* Computation (direct evaluation by INT_REDUCE_CONV after expanding the     *)
(* definitions): BEAL_KLEIN_BOX_ALL_OK. For each of the 21 boxes             *)
(* (A,g,d): g = d > 0 and, for the weights x, y, z of the three unit         *)
(* vectors, (78^2)^42 (y z) <= (108 100^2)^42 and the two cyclic variants.   *)
(* A weight is the maximum of three powers (the 21st, 14th and 6th) of the   *)
(* values of q, h, t9 at a unit vector: 63 weights of at most 196 bits, 63   *)
(* comparisons with a constant of 842 bits ((78^2)^42 has 528 bits). The     *)
(* tightest (box 16) has slack below 4. No certificate.                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_klein_box_weight and beal_klein_box_ok take the box as a triple    *)
(*   (A,g,d); beal_klein_box_ok is a proposition; the unit vectors are       *)
(*   written out.                                                            *)
(* - BEAL_KLEIN_BOX_EVAL and BEAL_KLEIN_BOX_WEIGHT_BOUND (which exploit      *)
(*   g = d in the list) are stated for a tensor A and a number d; the        *)
(*   solution is u v z. The physical laws and the geometry laws are not      *)
(*   hypotheses: the proofs cite BEAL_KLEIN_PHYS_EVAL, BEAL_KLEIN_PHYS_LOWER *)
(*   of the first and BEAL_KLEIN_GEO_COORDS of the second. Nor is the search *)
(*   goal: BEAL_KLEIN_BOX_EXCLUDE cites the theorem BEAL_KLEIN_SIEVE_BOXGOAL *)
(*   of Beal/beal_klein_sieve.ml.                                            *)
(* - In BEAL_KLEIN_BOX_COORDINATE the bound on the integer k is              *)
(*   abs k <= &100.                                                          *)
(*                                                                           *)
(* The real inequality inside BEAL_KLEIN_BOX_WEIGHT_BOUND is the lemma       *)
(* BEAL_KLEIN_BOX_WEIGHT_LEMMA.                                              *)
(* Inputs: Beal/beal_klein_lattice.ml, Beal/beal_klein_real_geometry.ml      *)
(* (BEAL_KLEIN_MAT_COORD_BOUND), Beal/beal_klein_map.ml (the casts);         *)
(* Beal/beal_klein_physical.ml (BEAL_KLEIN_PHYS_EVAL and                     *)
(* BEAL_KLEIN_PHYS_LOWER of the physical laws); Beal/beal_klein_geometry.ml  *)
(* (BEAL_KLEIN_GEO_COORDS of the geometry laws); BEAL_KLEIN_SIEVE_BOXGOAL of *)
(* Beal/beal_klein_sieve.ml.                                                 *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_real_geometry.ml";;
needs "Beal/beal_klein_sieve.ml";;
needs "Beal/beal_klein_physical.ml";;
needs "Beal/beal_klein_geometry.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A small check, on the list of boxes.                                      *)
(* ------------------------------------------------------------------------- *)

(* An integer bound for (d |v|^2)^42 at the vector with coordinates u.       *)

let beal_klein_box_weight = new_definition
 `beal_klein_box_weight ((A,g,d):beal_klein_iform#int#int) (u:beal_klein_ivec)
   =
        max ((&18 * d * abs(beal_klein_iform_q A u)) pow 21)
            (max ((&10 * d pow 2 * abs(beal_klein_iform_h A u)) pow 14)
                 ((&12 * d pow 5 * abs(beal_klein_iform_t9 A u)) pow 6))`;;

let beal_klein_box_ok = new_definition
 `beal_klein_box_ok ((A,g,d):beal_klein_iform#int#int) <=>
        (g = d /\ &0 < d) /\
        (&78 pow 2) pow 42 *
        (beal_klein_box_weight (A,g,d) (&0,&1,&0) * beal_klein_box_weight
          (A,g,d) (&0,&0,&1)) <=
        (&108 * &100 pow 2) pow 42 /\
        (&78 pow 2) pow 42 *
        (beal_klein_box_weight (A,g,d) (&0,&0,&1) * beal_klein_box_weight
          (A,g,d) (&1,&0,&0)) <=
        (&108 * &100 pow 2) pow 42 /\
        (&78 pow 2) pow 42 *
        (beal_klein_box_weight (A,g,d) (&1,&0,&0) * beal_klein_box_weight
          (A,g,d) (&0,&1,&0)) <=
        (&108 * &100 pow 2) pow 42`;;

(* Computation: beal_klein_box_ok holds of every box of the list.            *)

let BEAL_KLEIN_BOX_ALL_OK = prove
 (`!b. MEM b beal_klein_boxes ==> beal_klein_box_ok b`,
  REWRITE_TAC[beal_klein_boxes; MEM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[beal_klein_box_ok; beal_klein_box_weight] THEN
  REWRITE_TAC(BEAL_KLEIN_IFORM_DEFS @ BEAL_KLEIN_IMAT_DEFS @
              BEAL_KLEIN_IVEC_DEFS) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The bound for the coordinates.                                            *)
(* ------------------------------------------------------------------------- *)

(* Evaluation in a box model.                                                *)

let BEAL_KLEIN_BOX_EVAL = prove
 (`!Y (A:beal_klein_iform) (d:int) (p:beal_klein_ivec).
          beal_klein_mat_vol Y * real_of_int d = &1 /\
          beal_klein_model Y (real_of_int d) (beal_klein_iform_cast A)
          ==> real_of_int(beal_klein_iform_q A p) =
              real_of_int d * beal_klein_phys_q (beal_klein_mat_mulvec Y
                (beal_klein_ivec_cast p)) /\
              real_of_int(beal_klein_iform_h A p) =
              real_of_int d * beal_klein_phys_h (beal_klein_mat_mulvec Y
                (beal_klein_ivec_cast p)) /\
              real_of_int(beal_klein_iform_t9 A p) =
              &9 * real_of_int d pow 2 * beal_klein_phys_t
                (beal_klein_mat_mulvec Y (beal_klein_ivec_cast p))`,
  ASSUME_TAC BEAL_KLEIN_PHYS_EVAL THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Y:beal_klein_mat`; `real_of_int d`; `beal_klein_iform_cast A`;
    `beal_klein_ivec_cast p`]) THEN
  ASM_REWRITE_TAC[BEAL_KLEIN_ISMAP_CAST_Q; BEAL_KLEIN_ISMAP_CAST_H;
                  BEAL_KLEIN_ISMAP_CAST_T9] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `beal_klein_mat_vol Y * real_of_int d = &1` THEN
  CONV_TAC REAL_RING);;

(* The weight bound. The real inequality first (the three cases of the lower *)
(* bound).                                                                   *)

let BEAL_KLEIN_BOX_WEIGHT_LEMMA = prove
 (`!d s q h t:real.
      &0 <= d /\ &0 <= s /\
      (s pow 2 <= &18 * abs q \/ s pow 3 <= &10 * abs h \/
       s pow 7 <= &100 * abs t)
      ==> (d * s) pow 42 <=
          max ((&18 * d * abs(d * q)) pow 21)
              (max ((&10 * d pow 2 * abs(d * h)) pow 14)
                   ((&12 * d pow 5 * abs(&9 * d pow 2 * t)) pow 6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `abs d = d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_REFL]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_POW; REAL_LE_MAX] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `42 = 2 * 21`] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    MP_TAC(SPECL [`d pow 2`; `s pow 2`; `&18 * abs q`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    DISJ2_TAC THEN DISJ1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `42 = 3 * 14`] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    MP_TAC(SPECL [`d pow 3`; `s pow 3`; `&10 * abs h`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN REAL_ARITH_TAC;
    DISJ2_TAC THEN DISJ2_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `42 = 7 * 6`] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    MP_TAC(SPECL [`d pow 7`; `s pow 7`; `&100 * abs t`] REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_POW_LE; REAL_LE_MUL]]);;

let BEAL_KLEIN_BOX_WEIGHT_BOUND = prove
 (`!Y (A:beal_klein_iform) (g:int) (d:int) (p:beal_klein_ivec).
          beal_klein_mat_vol Y * real_of_int d = &1 /\
          beal_klein_model Y (real_of_int d) (beal_klein_iform_cast A) /\
          &0 <= real_of_int d
          ==> (real_of_int d * beal_klein_vec_sq (beal_klein_mat_mulvec Y
            (beal_klein_ivec_cast p))) pow 42 <=
              real_of_int(beal_klein_box_weight (A,g,d) p)`,
  ASM_SIMP_TAC[BEAL_KLEIN_PHYS_LOWER; BEAL_KLEIN_BOX_EVAL;
    beal_klein_box_weight; int_max_th; int_pow_th; int_mul_th; int_abs_th;
    int_of_num_th; BEAL_KLEIN_BOX_WEIGHT_LEMMA; BEAL_KLEIN_VEC_SQ_NONNEG]);;

(* Combine the bounds for a single coordinate; s and t are weight bounds for *)
(* the other columns.                                                        *)

let BEAL_KLEIN_BOX_COORDINATE = prove
 (`!Y (d:real) (m:real) (x1:beal_klein_vec) (x2:beal_klein_vec) (s:int)
   (t:int) (k:int).
        beal_klein_mat_vol Y * d = &1 /\ m <= &78 pow 2 /\
        (d * beal_klein_vec_sq x1) pow 42 <= real_of_int s /\
        (d * beal_klein_vec_sq x2) pow 42 <= real_of_int t /\
        (&78 pow 2) pow 42 * (s * t) <= (&108 * &100 pow 2) pow 42 /\
        beal_klein_mat_det Y pow 2 * real_of_int k pow 2 <= m *
          (beal_klein_vec_sq x1 * beal_klein_vec_sq x2)
        ==> abs k <= &100`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_le; int_mul_th; int_pow_th; int_of_num_th; int_abs_th] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `x1:beal_klein_vec` BEAL_KLEIN_VEC_SQ_NONNEG) THEN
  MP_TAC(SPEC `x2:beal_klein_vec` BEAL_KLEIN_VEC_SQ_NONNEG) THEN
  ABBREV_TAC `b = beal_klein_vec_sq x2` THEN
  ABBREV_TAC `a = beal_klein_vec_sq x1` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `d pow 2 * beal_klein_mat_det Y pow 2 = &108` ASSUME_TAC THENL
   [MP_TAC BEAL_KLEIN_DELTA_SQ THEN
    MP_TAC(SPEC `Y:beal_klein_mat` BEAL_KLEIN_MAT_VOL_MUL_DELTA) THEN
    UNDISCH_TAC `beal_klein_mat_vol Y * d = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&108 * real_of_int k pow 2 <= &78 pow 2 * ((d * a) * (d * b))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `d pow 2 * (m * (a * b))` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      REWRITE_TAC[REAL_ARITH
       `&78 pow 2 * (d * a) * d * b = d pow 2 * (&78 pow 2 * (a * b))`] THEN
      ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_RMUL; REAL_LE_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&108 * real_of_int k pow 2) pow 42 <= (&108 * &100 pow 2) pow 42`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&78 pow 2 * ((d * a) * (d * b))) pow 42` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_POW_2];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= c ==> y <= x ==> y <= c`)) THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ARITH_RULE `42 = 21 * 2`] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&108 * real_of_int k pow 2 <= &108 * &100 pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `42` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&108 * x <= &108 * y <=> x <= y`;
    GSYM REAL_LE_SQUARE_ABS; REAL_ABS_NUM]);;

(* Closing a box.                                                            *)

let BEAL_KLEIN_BOX_EXCLUDE = prove
 (`!u v z L (A:beal_klein_iform) (g:int) (d:int) Y.
          beal_klein_solution u v z /\ beal_klein_ready L /\ beal_klein_lifted
            u v z (FST L) /\
          MEM (A,g,d) beal_klein_boxes /\
          beal_klein_mat_cols Y (beal_klein_gamma L) /\ beal_klein_blocked Y 2
            /\ beal_klein_blocked Y 3 /\
          beal_klein_mat_vol Y * real_of_int d = &1 /\
          beal_klein_model Y (real_of_int g) (beal_klein_iform_cast A)
          ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* The check of the box: g = d > 0 and the three products of weights.     *)
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_KLEIN_BOX_ALL_OK) THEN
  REWRITE_TAC[beal_klein_box_ok] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `?ya yb yc. (Y:beal_klein_mat) = (ya,yb,yc)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(Y:beal_klein_mat)`; `FST(SND(Y:beal_klein_mat))`;
      `SND(SND(Y:beal_klein_mat))`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* Integral coordinates (x,y,w) of the lift, by saturation.               *)
  MP_TAC(SPECL [`L:beal_klein_mat`; `(ya,yb,yc):beal_klein_mat`; `d:int`]
    BEAL_KLEIN_GEO_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:beal_klein_ivec` MP_TAC) THEN
  SUBGOAL_THEN `?x y w. (p:beal_klein_ivec) = (x,y,w)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC) THENL
   [MAP_EVERY EXISTS_TAC
     [`FST(p:beal_klein_ivec)`; `FST(SND(p:beal_klein_ivec))`;
      `SND(SND(p:beal_klein_ivec))`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  PURE_REWRITE_TAC[beal_klein_ivec_cast] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= real_of_int d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM int_of_num_th; GSYM int_le; INT_LT_IMP_LE];
    ALL_TAC] THEN
  (* The weights bound the three columns.                                   *)
  MP_TAC BEAL_KLEIN_BOX_WEIGHT_BOUND THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ya,yb,yc):beal_klein_mat`; `A:beal_klein_iform`; `d:int`; `d:int`]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `(&1,&0,&0):beal_klein_ivec` th) THEN
    MP_TAC(SPEC `(&0,&1,&0):beal_klein_ivec` th) THEN
    MP_TAC(SPEC `(&0,&0,&1):beal_klein_ivec` th)) THEN
  ASM_REWRITE_TAC[beal_klein_ivec_cast; int_of_num_th;
                  BEAL_KLEIN_MAT_MULVEC_E1; BEAL_KLEIN_MAT_MULVEC_E2;
                  BEAL_KLEIN_MAT_MULVEC_E3] THEN
  REPEAT DISCH_TAC THEN
  (* Hadamard for the coordinates.                                          *)
  MP_TAC(SPECL
   [`ya:beal_klein_vec`; `yb:beal_klein_vec`; `yc:beal_klein_vec`;
    `real_of_int x`; `real_of_int y`; `real_of_int w`]
   BEAL_KLEIN_MAT_COORD_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_klein_lifted u v z (FST(L:beal_klein_mat))` THEN
  REWRITE_TAC[beal_klein_lifted; beal_klein_phys_invs; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`(ya,yb,yc):beal_klein_mat`; `A:beal_klein_iform`; `d:int`;
    `(x,y,w):beal_klein_ivec`]
   BEAL_KLEIN_BOX_EVAL) THEN
  ASM_REWRITE_TAC[beal_klein_ivec_cast; REAL_MUL_RZERO] THEN STRIP_TAC THEN
  (* The point is in the search region of the box.                          *)
  MATCH_MP_TAC(SPECL [`u:int`; `v:int`; `z:int`; `x:int`; `y:int`; `w:int`]
   (MATCH_MP BEAL_KLEIN_SIEVE_BOXGOAL
             (ASSUME `MEM ((A:beal_klein_iform),(d:int),d)
                          beal_klein_boxes`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_KLEIN_BOX_COORDINATE];
    ASM_SIMP_TAC[BEAL_KLEIN_BOX_COORDINATE];
    ASM_SIMP_TAC[BEAL_KLEIN_BOX_COORDINATE];
    ASM_REWRITE_TAC[int_eq; int_of_num_th];
    ASM_REWRITE_TAC[int_eq; int_mul_th; int_pow_th] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
    REAL_ARITH_TAC]);;
