(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): finding a candidate in the initial  *)
(* lattice.                                                                  *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_INITIAL_CANDIDATEGOAL, the candidate goal (no     *)
(* constant names that proposition: it is the statement): for a solution     *)
(* u, v, z there are a ready lattice L whose first column is a lift of the   *)
(* solution, an integral model A of L and a vector of L that realizes a      *)
(* candidate.                                                                *)
(*                                                                           *)
(* The argument. From a solution, the lift x of BEAL_KLEIN_GEO_LIFT and the  *)
(* Bezout coefficients a, b of the local goal give the lattice               *)
(* L = beal_klein_phys_mainbasis x a b, of volume a z^3 + b u^2 = 1, with    *)
(* the integral model A = beal_klein_iinvdata_mainform (0,z,v,u^2) a b,      *)
(* which is legal (BEAL_KLEIN_INITIAL_SETUP). Lattice vectors have integral  *)
(* invariants q, h, t, read off from A (BEAL_KLEIN_INITIAL_SETUP_EVAL_REAL,  *)
(* with BEAL_KLEIN_INITIAL_T9), hence L is ready                             *)
(* (BEAL_KLEIN_INITIAL_SETUP_READY), and j is an integer too, nonnegative    *)
(* after possibly flipping the vector (BEAL_KLEIN_INITIAL_SETUP_REALIZE). A  *)
(* short vector (|x|^2 <= 7.72) has invariants in the range of the sift goal *)
(* (BEAL_KLEIN_INITIAL_SIFT), so it realizes a candidate or one of the six   *)
(* exceptions; the lattice reduction BEAL_KLEIN_GEO_SHORT gives one such     *)
(* primitive vector and, if it is an exception (then |q| >= 1), a second     *)
(* one, independent of the first; two exceptions are incompatible by         *)
(* legality (BEAL_KLEIN_INITIAL_SETUP_CANDIDATE).                            *)
(*                                                                           *)
(* The proofs use the physical laws BEAL_KLEIN_PHYS_MAINVOL, _MAINMODEL,     *)
(* _UPPER, _SYZYGY, _EVAL, _HOM and BEAL_KLEIN_INTEGRAL_J and the geometry   *)
(* laws BEAL_KLEIN_GEO_LIFT, BEAL_KLEIN_GEO_SHORT (the laws are listed in    *)
(* the heads of Beal/beal_klein_physical.ml, Beal/beal_klein_geometry.ml),   *)
(* the local goal BEAL_KLEIN_INITIAL_LOCAL_GOAL of                           *)
(* Beal/beal_klein_initial_local.ml (in BEAL_KLEIN_INITIAL_SETUP) and the    *)
(* sift goal BEAL_KLEIN_SIEVE_SIFTGOAL of Beal/beal_klein_sieve.ml (in       *)
(* BEAL_KLEIN_INITIAL_SIFT).                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_klein_initial_setup L A is the conjunction of three conditions:    *)
(*   L has volume 1, A is an integral model of L, and A is legal.            *)
(* - In BEAL_KLEIN_INITIAL_SIFT the invariants are the quadruple (q,h,t,j);  *)
(*   7.72 is &772 / &100.                                                    *)
(* - BEAL_KLEIN_INITIAL_SETUP_CANDIDATE is not proved by contradiction: the  *)
(*   lemma BEAL_KLEIN_INITIAL_GLOBAL_BAD has a disjunction as its conclusion *)
(*   (a candidate is realized, or the row of the vector is an exception).    *)
(*                                                                           *)
(* Lemmas: BEAL_KLEIN_INITIAL_GLOBAL_RANGE (a numerical fact of              *)
(* BEAL_KLEIN_INITIAL_SIFT), _BAD, _PRIMITIVE, _EXC_Q.                       *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_lattice_conditions.ml, Beal/beal_klein_theory.ml, *)
(* Beal/beal_klein_map.ml, Beal/beal_klein_linear.ml,                        *)
(* Beal/beal_klein_sieve.ml, Beal/beal_klein_initial_local.ml,               *)
(* Beal/beal_klein_physical.ml, Beal/beal_klein_geometry.ml.                 *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_lattice_conditions.ml";;
needs "Beal/beal_klein_sieve.ml";;
needs "Beal/beal_klein_initial_local.ml";;
needs "Beal/beal_klein_physical.ml";;
needs "Beal/beal_klein_geometry.ml";;

prioritize_num();;
prioritize_real();;

let beal_klein_initial_setup = new_definition
 `beal_klein_initial_setup (L:beal_klein_mat) (A:beal_klein_iform) <=>
        beal_klein_mat_vol L = &1 /\ beal_klein_model L (&1)
          (beal_klein_iform_cast A) /\ beal_klein_initial_legal A`;;

let BEAL_KLEIN_INITIAL_SETUP = prove
 (`!u v z. beal_klein_solution u v z
               ==> ?L A. beal_klein_initial_setup L A /\ beal_klein_lifted u v
                 z (FST L)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:beal_klein_vec`) THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_INITIAL_LOCAL_GOAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_klein_phys_mainbasis x (real_of_int a) (real_of_int b)`;
    `beal_klein_iinvdata_mainform (beal_klein_initial_initial u v z) a b`] THEN
  ASM_SMT_TAC[beal_klein_initial_setup; beal_klein_lifted;
    beal_klein_phys_mainbasis; BEAL_KLEIN_PHYS_MAINVOL; beal_klein_phys_invs;
    beal_klein_invdata_m; BEAL_KLEIN_ISMAP_CAST_MAINFORM;
    beal_klein_initial_initial; beal_klein_iinvdata_cast;
    BEAL_KLEIN_PHYS_MAINMODEL]);;

let BEAL_KLEIN_INITIAL_T9 = prove
 (`!A v. beal_klein_initial_integral A ==> beal_klein_iform_t9 A v = &9 *
   beal_klein_initial_t A v`,
  ASM_SMT_TAC[beal_klein_initial_integral; beal_klein_iform_t9;
    beal_klein_initial_t; BEAL_KLEIN_IMAT_MULVEC_SCALE;
    BEAL_KLEIN_IVEC_SCALE_DOT; BEAL_KLEIN_IVEC_DOT_SCALE]);;

(* A lemma for BEAL_KLEIN_INITIAL_SIFT: the upper bounds                     *)
(* BEAL_KLEIN_PHYS_UPPER at |x|^2 <= 7.72 put the invariants into the ranges *)
(* of the sift goal (the four numerical facts 0.114 * 7.72^2 < 7, 0.27 *     *)
(* 7.72^3 < 125, 0.10 * 7.72^7 <= 163840, 0.06 * 7.72^7 < 98304).            *)

let BEAL_KLEIN_INITIAL_GLOBAL_RANGE = prove
 (`!s q h t.
        &0 <= s /\ s <= &772 / &100 /\
        abs q <= &114 / &1000 * s pow 2 /\
        abs h <= &27 / &100 * s pow 3 /\
        --(&10 / &100 * s pow 7) <= t /\
        t <= &6 / &100 * s pow 7
        ==> abs q < &7 /\ abs h < &125 /\ -- &163840 <= t /\ t < &98304`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `s:real`; `&772 / &100`] REAL_POW_LE2) THEN
  MP_TAC(SPECL [`3`; `s:real`; `&772 / &100`] REAL_POW_LE2) THEN
  MP_TAC(SPECL [`7`; `s:real`; `&772 / &100`] REAL_POW_LE2) THEN
  ASM_SMT_TAC[]);;

(* A short vector with integral invariants and nonnegative j that passes the *)
(* masks realizes a candidate or an exception.                               *)

let BEAL_KLEIN_INITIAL_SIFT = prove
 (`!x (q:int) (h:int) (t:int) (j:int).
          beal_klein_vec_sq x <= &772 / &100 /\
          beal_klein_phys_invs x = beal_klein_iinvdata_cast (q,h,t,j) /\
          &0 <= j /\ beal_klein_allowed q h t
          ==> MEM (q,h,t,j) beal_klein_candidates \/ MEM (q,h,t,j)
            beal_klein_exceptions`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_phys_invs; beal_klein_iinvdata_cast; PAIR_EQ] THEN
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_SIFTGOAL; BEAL_KLEIN_PHYS_UPPER;
    BEAL_KLEIN_PHYS_SYZYGY; BEAL_KLEIN_ISMAP_CAST_RHS; int_pow_th; int_eq;
    BEAL_KLEIN_INITIAL_GLOBAL_RANGE; BEAL_KLEIN_VEC_SQ_NONNEG]);;

let BEAL_KLEIN_INITIAL_SETUP_EVAL_REAL = prove
 (`!L A (v:beal_klein_ivec).
          beal_klein_initial_setup L A
          ==> beal_klein_phys_q (beal_klein_mat_mulvec L (beal_klein_ivec_cast
            v)) = real_of_int(beal_klein_iform_q A v) /\
              beal_klein_phys_h (beal_klein_mat_mulvec L (beal_klein_ivec_cast
                v)) = real_of_int(beal_klein_iform_h A v) /\
              beal_klein_phys_t (beal_klein_mat_mulvec L (beal_klein_ivec_cast
                v)) = real_of_int(beal_klein_initial_t A v)`,
  ASM_SMT_TAC[BEAL_KLEIN_PHYS_EVAL; beal_klein_initial_setup;
    beal_klein_initial_legal; BEAL_KLEIN_ISMAP_CAST_Q; BEAL_KLEIN_ISMAP_CAST_H;
    BEAL_KLEIN_ISMAP_CAST_T9; BEAL_KLEIN_INITIAL_T9]);;

let BEAL_KLEIN_INITIAL_SETUP_READY = prove
 (`!L A. beal_klein_initial_setup L A ==>
   beal_klein_ready L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_klein_ready] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_klein_initial_setup];
    ALL_TAC] THEN
  REWRITE_TAC[beal_klein_in_l; beal_klein_test] THEN
  X_GEN_TAC `x:beal_klein_vec` THEN
  DISCH_THEN(X_CHOOSE_THEN `v:beal_klein_ivec` (SUBST1_TAC o SYM)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:beal_klein_ivec` o MATCH_MP
   BEAL_KLEIN_INITIAL_SETUP_EVAL_REAL) THEN
  REWRITE_TAC[beal_klein_phys_q; beal_klein_phys_t] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_klein_phys_bigk
     (beal_klein_mat_mulvec L (beal_klein_ivec_cast v)) =
    real_of_int(-- &3 * beal_klein_iform_q A v) /\
    beal_klein_phys_bigt
     (beal_klein_mat_mulvec L (beal_klein_ivec_cast v)) =
    real_of_int(&12 * beal_klein_initial_t A v)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT]]);;

(* Realization with nonnegative j, by possibly flipping the vector.          *)

let BEAL_KLEIN_INITIAL_SETUP_REALIZE = prove
 (`!L A (v:beal_klein_ivec).
          beal_klein_initial_setup L A
          ==> ?x (k:int).
                beal_klein_in_l L x /\ &0 <= k /\
                beal_klein_phys_invs x = beal_klein_iinvdata_cast
                  (beal_klein_initial_row A v k) /\
                beal_klein_vec_sq x = beal_klein_vec_sq (beal_klein_mat_mulvec
                  L (beal_klein_ivec_cast v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `v:beal_klein_ivec` o MATCH_MP
   BEAL_KLEIN_INITIAL_SETUP_EVAL_REAL) THEN
  ABBREV_TAC `y = beal_klein_mat_mulvec L (beal_klein_ivec_cast v)` THEN
  SUBGOAL_THEN `integer(beal_klein_phys_j y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_INTEGRAL_J; INTEGER_REAL_OF_INT;
      beal_klein_initial_setup; beal_klein_in_l];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP REAL_OF_INT_OF_REAL) THEN
  ABBREV_TAC `k = int_of_real(beal_klein_phys_j y)` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 <= (k:int)` THENL
   [ASM_SMT_TAC[beal_klein_phys_invs; beal_klein_initial_row;
      beal_klein_iinvdata_cast; beal_klein_in_l];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`beal_klein_vec_scale (-- &1) y`; `--k:int`] THEN
  ASM_REWRITE_TAC[BEAL_KLEIN_PHYS_HOM; BEAL_KLEIN_VEC_SQ_SCALE;
    beal_klein_initial_row; beal_klein_iinvdata_cast; PAIR_EQ; int_neg_th] THEN
  ASM_SMT_TAC[beal_klein_in_l;
    BEAL_KLEIN_ISMAP_CAST_VEC_NEG; BEAL_KLEIN_MAT_MULVEC_NEG;
    BEAL_KLEIN_VEC_NEG_SCALE; BEAL_KLEIN_VEC_ONE_SCALE]);;

(* Three lemmas for BEAL_KLEIN_INITIAL_SETUP_CANDIDATE. The first, stated as *)
(* a disjunction: a short primitive lattice vector realizes a candidate or   *)
(* its row is an exception. The second: the first two columns of an integer  *)
(* matrix of determinant 1, and their cross product, are primitive. The      *)
(* third: an exception has 1 <= |q|.                                         *)

let BEAL_KLEIN_INITIAL_GLOBAL_BAD = prove
 (`!L A (v:beal_klein_ivec).
          beal_klein_initial_setup L A /\
          beal_klein_initial_primitive v /\
          beal_klein_vec_sq
           (beal_klein_mat_mulvec L (beal_klein_ivec_cast v)) <= &772 / &100
          ==> (?x (d:beal_klein_iinvdata).
                  beal_klein_in_l L x /\ MEM d beal_klein_candidates /\
                  beal_klein_phys_invs x = beal_klein_iinvdata_cast d) \/
              (?k:int. MEM (beal_klein_initial_row A v k)
                           beal_klein_exceptions)`,
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_SETUP_REALIZE; BEAL_KLEIN_INITIAL_SIFT;
    beal_klein_initial_row; beal_klein_initial_setup;
    beal_klein_initial_legal]);;

let BEAL_KLEIN_INITIAL_GLOBAL_PRIMITIVE = prove
 (`!a b c. beal_klein_imat_det (a,b,c) = &1
           ==> beal_klein_initial_primitive a /\
               beal_klein_initial_primitive b /\
               beal_klein_initial_primitive (beal_klein_ivec_cross a b)`,
  ASM_SMT_TAC[beal_klein_imat_det; beal_klein_initial_primitive;
    BEAL_KLEIN_IVEC_DOT_CROSS_ROTATE; BEAL_KLEIN_IVEC_DOT_COMM]);;

let BEAL_KLEIN_INITIAL_GLOBAL_EXC_Q = prove
 (`!A (v:beal_klein_ivec) (k:int).
        MEM (beal_klein_initial_row A v k) beal_klein_exceptions
        ==> &1 <= abs(real_of_int(beal_klein_iform_q A v))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_initial_row; beal_klein_exceptions; MEM; PAIR_EQ] THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_INITIAL_SETUP_CANDIDATE = prove
 (`!L A. beal_klein_initial_setup L A
             ==> ?x (d:beal_klein_iinvdata).
                    beal_klein_in_l L x /\ MEM d beal_klein_candidates /\
                    beal_klein_phys_invs x = beal_klein_iinvdata_cast d`,
  ASM_SMT_TAC[BEAL_KLEIN_GEO_SHORT; beal_klein_initial_setup;
    BEAL_KLEIN_INITIAL_GLOBAL_PRIMITIVE; BEAL_KLEIN_INITIAL_GLOBAL_BAD;
    BEAL_KLEIN_INITIAL_SETUP_EVAL_REAL; BEAL_KLEIN_INITIAL_GLOBAL_EXC_Q;
    beal_klein_initial_legal]);;

(* The candidate goal.                                                       *)

let BEAL_KLEIN_INITIAL_CANDIDATEGOAL = prove
 (`!u v z.
            beal_klein_solution u v z
            ==> ?L (A:beal_klein_iform) x (a:beal_klein_iinvdata).
                    beal_klein_ready L /\
                    beal_klein_lifted u v z (FST L) /\
                    beal_klein_model L (&1) (beal_klein_iform_cast A) /\
                    beal_klein_in_l L x /\
                    MEM a beal_klein_candidates /\
                    beal_klein_phys_invs x = beal_klein_iinvdata_cast a`,
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_SETUP; BEAL_KLEIN_INITIAL_SETUP_CANDIDATE;
    BEAL_KLEIN_INITIAL_SETUP_READY; beal_klein_initial_setup]);;
