(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the shared formulas commute with    *)
(* ring maps. The file states this for two maps:                             *)
(*   (a) BEAL_KLEIN_ISMAP_CAST_...: the casts from int to real of            *)
(*       Beal/beal_klein_definitions.ml commute with the formulas (from      *)
(*       BEAL_KLEIN_ISMAP_CAST_VEC_NEG to BEAL_KLEIN_ISMAP_CAST_SIDEFORM).   *)
(*       The two sides are the same polynomial.                              *)
(*   (b) BEAL_KLEIN_ISMAP_MODEQ_...: the formulas respect congruence modulo  *)
(*       an integer n, entry by entry (from BEAL_KLEIN_ISMAP_MODEQ_DOT       *)
(*       to BEAL_KLEIN_ISMAP_MODEQ_MAINFORM). The relations                  *)
(*       beal_klein_ivec_modeq, beal_klein_imat_modeq,                       *)
(*       beal_klein_iform_modeq and beal_klein_iinvdata_modeq (entrywise     *)
(*       congruence modulo n) stand for equality of the residues modulo n.   *)
(*       These are proved by BEAL_KLEIN_MODEQ_TAC (INT_CONG_ADD,             *)
(*       INT_CONG_MUL, ... along the structure of the formula).              *)
(* The image of a numeral is int_of_num_th for the cast and reflexivity for  *)
(* congruences.                                                              *)
(*                                                                           *)
(* Tools for the later files: the lists of defining equations                *)
(* BEAL_KLEIN_FORM_DEFS, BEAL_KLEIN_IFORM_DEFS, BEAL_KLEIN_INVDATA_DEFS,     *)
(* BEAL_KLEIN_IINVDATA_DEFS, BEAL_KLEIN_CAST_DEFS, BEAL_KLEIN_MODEQ_DEFS.    *)
(*                                                                           *)
(* Priority: real (int quantities are annotated by their constants).         *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 55 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_linear.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Lists of defining equations.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_FORM_DEFS =
 [beal_klein_form_scale; beal_klein_form_q; beal_klein_form_partial_x;
  beal_klein_form_partial_y; beal_klein_form_partial_z; beal_klein_form_pair;
  beal_klein_form_eval; beal_klein_form_pull; beal_klein_form_bigm;
  beal_klein_form_h; beal_klein_form_g3; beal_klein_form_t9];;

let BEAL_KLEIN_IFORM_DEFS =
 [beal_klein_iform_scale; beal_klein_iform_q; beal_klein_iform_partial_x;
  beal_klein_iform_partial_y; beal_klein_iform_partial_z;
  beal_klein_iform_pair; beal_klein_iform_eval; beal_klein_iform_pull;
  beal_klein_iform_bigm; beal_klein_iform_h; beal_klein_iform_g3;
  beal_klein_iform_t9];;

let BEAL_KLEIN_INVDATA_DEFS =
 [beal_klein_invdata_m; beal_klein_invdata_n; beal_klein_invdata_rhs;
  beal_klein_invdata_mainform; beal_klein_invdata_sideform;
  beal_klein_invdata_f0000; beal_klein_invdata_f0001;
  beal_klein_invdata_f0003; beal_klein_invdata_f0011;
  beal_klein_invdata_f0013; beal_klein_invdata_f0022;
  beal_klein_invdata_f0023; beal_klein_invdata_f0033;
  beal_klein_invdata_f0111; beal_klein_invdata_f0112;
  beal_klein_invdata_f0113; beal_klein_invdata_f0122;
  beal_klein_invdata_f0123; beal_klein_invdata_f0133;
  beal_klein_invdata_f0222; beal_klein_invdata_f0223;
  beal_klein_invdata_f0233; beal_klein_invdata_f0333;
  beal_klein_invdata_f1111; beal_klein_invdata_f1112;
  beal_klein_invdata_f1113; beal_klein_invdata_f1122;
  beal_klein_invdata_f1123; beal_klein_invdata_f1133;
  beal_klein_invdata_f1222; beal_klein_invdata_f1223;
  beal_klein_invdata_f1233; beal_klein_invdata_f1333;
  beal_klein_invdata_f2222; beal_klein_invdata_f2223;
  beal_klein_invdata_f2233; beal_klein_invdata_f2333;
  beal_klein_invdata_f3333];;

let BEAL_KLEIN_IINVDATA_DEFS =
 [beal_klein_iinvdata_m; beal_klein_iinvdata_n; beal_klein_iinvdata_rhs;
  beal_klein_iinvdata_mainform; beal_klein_iinvdata_sideform;
  beal_klein_iinvdata_f0000; beal_klein_iinvdata_f0001;
  beal_klein_iinvdata_f0003; beal_klein_iinvdata_f0011;
  beal_klein_iinvdata_f0013; beal_klein_iinvdata_f0022;
  beal_klein_iinvdata_f0023; beal_klein_iinvdata_f0033;
  beal_klein_iinvdata_f0111; beal_klein_iinvdata_f0112;
  beal_klein_iinvdata_f0113; beal_klein_iinvdata_f0122;
  beal_klein_iinvdata_f0123; beal_klein_iinvdata_f0133;
  beal_klein_iinvdata_f0222; beal_klein_iinvdata_f0223;
  beal_klein_iinvdata_f0233; beal_klein_iinvdata_f0333;
  beal_klein_iinvdata_f1111; beal_klein_iinvdata_f1112;
  beal_klein_iinvdata_f1113; beal_klein_iinvdata_f1122;
  beal_klein_iinvdata_f1123; beal_klein_iinvdata_f1133;
  beal_klein_iinvdata_f1222; beal_klein_iinvdata_f1223;
  beal_klein_iinvdata_f1233; beal_klein_iinvdata_f1333;
  beal_klein_iinvdata_f2222; beal_klein_iinvdata_f2223;
  beal_klein_iinvdata_f2233; beal_klein_iinvdata_f2333;
  beal_klein_iinvdata_f3333];;

let BEAL_KLEIN_CAST_DEFS =
 [beal_klein_ivec_cast; beal_klein_imat_cast; beal_klein_iform_cast;
  beal_klein_iinvdata_cast];;

(* ------------------------------------------------------------------------- *)
(* (a) The casts commute with the formulas.                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_CAST_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_CAST_DEFS @
              BEAL_KLEIN_IINVDATA_DEFS @ BEAL_KLEIN_INVDATA_DEFS @
              BEAL_KLEIN_IFORM_DEFS @ BEAL_KLEIN_FORM_DEFS @
              BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_IVEC_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_neg_th; int_pow_th;
              int_of_num_th; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING;;

let BEAL_KLEIN_ISMAP_CAST_VEC_NEG = prove
 (`!v. beal_klein_ivec_cast (beal_klein_ivec_neg v) = beal_klein_vec_neg
    (beal_klein_ivec_cast v)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_VEC_ADD = prove
 (`!x y. beal_klein_ivec_cast (beal_klein_ivec_add x y) = beal_klein_vec_add
    (beal_klein_ivec_cast x) (beal_klein_ivec_cast y)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_VEC_SCALE = prove
 (`!a x. beal_klein_ivec_cast (beal_klein_ivec_scale a x) =
    beal_klein_vec_scale (real_of_int a) (beal_klein_ivec_cast x)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_DET = prove
 (`!x. real_of_int(beal_klein_imat_det x) = beal_klein_mat_det
    (beal_klein_imat_cast x)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_MULVEC = prove
 (`!x v. beal_klein_ivec_cast (beal_klein_imat_mulvec x v) =
    beal_klein_mat_mulvec (beal_klein_imat_cast x) (beal_klein_ivec_cast v)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_FORM_SCALE = prove
 (`!a A. beal_klein_iform_cast (beal_klein_iform_scale a A) =
    beal_klein_form_scale (real_of_int a) (beal_klein_iform_cast A)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_Q = prove
 (`!A v. real_of_int(beal_klein_iform_q A v) = beal_klein_form_q
    (beal_klein_iform_cast A) (beal_klein_ivec_cast v)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_PULL = prove
 (`!A m. beal_klein_iform_cast (beal_klein_iform_pull A m) =
    beal_klein_form_pull (beal_klein_iform_cast A) (beal_klein_imat_cast m)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_H = prove
 (`!A v. real_of_int(beal_klein_iform_h A v) = beal_klein_form_h
    (beal_klein_iform_cast A) (beal_klein_ivec_cast v)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_T9 = prove
 (`!A v. real_of_int(beal_klein_iform_t9 A v) = beal_klein_form_t9
    (beal_klein_iform_cast A) (beal_klein_ivec_cast v)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_M = prove
 (`!d. real_of_int(beal_klein_iinvdata_m d) = beal_klein_invdata_m
    (beal_klein_iinvdata_cast d)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_N = prove
 (`!d. real_of_int(beal_klein_iinvdata_n d) = beal_klein_invdata_n
    (beal_klein_iinvdata_cast d)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_RHS = prove
 (`!q h t. real_of_int(beal_klein_iinvdata_rhs q h t) =
    beal_klein_invdata_rhs (real_of_int q) (real_of_int h) (real_of_int t)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_MAINFORM = prove
 (`!d r s. beal_klein_iform_cast (beal_klein_iinvdata_mainform d r s) =
    beal_klein_invdata_mainform (beal_klein_iinvdata_cast d) (real_of_int r)
    (real_of_int s)`,
  BEAL_KLEIN_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_SIDEFORM = prove
 (`!d. beal_klein_iform_cast (beal_klein_iinvdata_sideform d) =
    beal_klein_invdata_sideform (beal_klein_iinvdata_cast d)`,
  BEAL_KLEIN_CAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* (b) Entrywise congruence modulo n, and the formulas respect it.           *)
(* ------------------------------------------------------------------------- *)

let beal_klein_ivec_modeq = new_definition
 `beal_klein_ivec_modeq (n:int) ((x1,y1,z1):beal_klein_ivec)
                        ((x2,y2,z2):beal_klein_ivec) <=>
        (x1 == x2) (mod n) /\ (y1 == y2) (mod n) /\ (z1 == z2) (mod n)`;;

let beal_klein_imat_modeq = new_definition
 `beal_klein_imat_modeq (n:int) ((a1,b1,c1):beal_klein_imat)
                        ((a2,b2,c2):beal_klein_imat) <=>
        beal_klein_ivec_modeq n a1 a2 /\ beal_klein_ivec_modeq n b1 b2 /\
        beal_klein_ivec_modeq n c1 c2`;;

let beal_klein_iform_modeq = new_definition
 `beal_klein_iform_modeq (n:int)
        ((a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15):
         beal_klein_iform)
        ((b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15):
         beal_klein_iform) <=>
        (a1 == b1) (mod n) /\ (a2 == b2) (mod n) /\ (a3 == b3) (mod n) /\
        (a4 == b4) (mod n) /\ (a5 == b5) (mod n) /\ (a6 == b6) (mod n) /\
        (a7 == b7) (mod n) /\ (a8 == b8) (mod n) /\ (a9 == b9) (mod n) /\
        (a10 == b10) (mod n) /\ (a11 == b11) (mod n) /\
        (a12 == b12) (mod n) /\ (a13 == b13) (mod n) /\
        (a14 == b14) (mod n) /\ (a15 == b15) (mod n)`;;

let beal_klein_iinvdata_modeq = new_definition
 `beal_klein_iinvdata_modeq (n:int) ((q1,h1,t1,j1):beal_klein_iinvdata)
                            ((q2,h2,t2,j2):beal_klein_iinvdata) <=>
        (q1 == q2) (mod n) /\ (h1 == h2) (mod n) /\ (t1 == t2) (mod n) /\
        (j1 == j2) (mod n)`;;

let BEAL_KLEIN_MODEQ_DEFS =
 [beal_klein_ivec_modeq; beal_klein_imat_modeq; beal_klein_iform_modeq;
  beal_klein_iinvdata_modeq];;

let BEAL_KLEIN_MODEQ_TAC_INT_CONG_NEG = prove
 (`!(n:int) x y. (x == y) (mod n) ==> (--x == --y) (mod n)`,
  CONV_TAC INTEGER_RULE);;

(* Expand into entries and prove the congruence along the structure of the   *)
(* two sides, which is the same.                                             *)

let BEAL_KLEIN_MODEQ_TAC =
  let rec CONG_TAC gl =
   (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    MATCH_ACCEPT_TAC INT_CONG_REFL ORELSE
    (MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN CONG_TAC) ORELSE
    (MATCH_MP_TAC INT_CONG_SUB THEN CONJ_TAC THEN CONG_TAC) ORELSE
    (MATCH_MP_TAC INT_CONG_MUL THEN CONJ_TAC THEN CONG_TAC) ORELSE
    (MATCH_MP_TAC BEAL_KLEIN_MODEQ_TAC_INT_CONG_NEG THEN CONG_TAC) ORELSE
    (MATCH_MP_TAC INT_CONG_POW THEN CONG_TAC)) gl in
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_MODEQ_DEFS @
              BEAL_KLEIN_IINVDATA_DEFS @ BEAL_KLEIN_IFORM_DEFS @
              BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  REWRITE_TAC[beal_klein_ivec_modeq] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN CONG_TAC;;

let BEAL_KLEIN_ISMAP_MODEQ_DOT = prove
 (`!n u1 u2 v1 v2. beal_klein_ivec_modeq n u1 u2 /\ beal_klein_ivec_modeq n
    v1 v2 ==> (beal_klein_ivec_dot u1 v1 == beal_klein_ivec_dot u2 v2) (mod
    n)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_CROSS = prove
 (`!n u1 u2 v1 v2. beal_klein_ivec_modeq n u1 u2 /\ beal_klein_ivec_modeq n
    v1 v2 ==> beal_klein_ivec_modeq n (beal_klein_ivec_cross u1 v1)
    (beal_klein_ivec_cross u2 v2)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_ADJ = prove
 (`!n X Y. beal_klein_imat_modeq n X Y ==> beal_klein_imat_modeq n
    (beal_klein_imat_adj X) (beal_klein_imat_adj Y)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_MULVEC = prove
 (`!n X Y u v. beal_klein_imat_modeq n X Y /\ beal_klein_ivec_modeq n u v
    ==> beal_klein_ivec_modeq n (beal_klein_imat_mulvec X u)
    (beal_klein_imat_mulvec Y v)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_Q = prove
 (`!n A B u v. beal_klein_iform_modeq n A B /\ beal_klein_ivec_modeq n u v
    ==> (beal_klein_iform_q A u == beal_klein_iform_q B v) (mod n)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_BIGM = prove
 (`!n A B u v. beal_klein_iform_modeq n A B /\ beal_klein_ivec_modeq n u v
    ==> beal_klein_imat_modeq n (beal_klein_iform_bigm A u)
    (beal_klein_iform_bigm B v)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_H = prove
 (`!n A B u v. beal_klein_iform_modeq n A B /\ beal_klein_ivec_modeq n u v
    ==> (beal_klein_iform_h A u == beal_klein_iform_h B v) (mod n)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_G3 = prove
 (`!n A B u v. beal_klein_iform_modeq n A B /\ beal_klein_ivec_modeq n u v
    ==> beal_klein_ivec_modeq n (beal_klein_iform_g3 A u)
    (beal_klein_iform_g3 B v)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_RHS = prove
 (`!n q1 h1 t1 q2 h2 t2. (q1 == q2) (mod n) /\ (h1 == h2) (mod n) /\ (t1 ==
    t2) (mod n) ==> (beal_klein_iinvdata_rhs q1 h1 t1 ==
    beal_klein_iinvdata_rhs q2 h2 t2) (mod n)`,
  BEAL_KLEIN_MODEQ_TAC);;

let BEAL_KLEIN_ISMAP_MODEQ_MAINFORM = prove
 (`!n d1 d2 r1 r2 s1 s2. beal_klein_iinvdata_modeq n d1 d2 /\ (r1 == r2)
    (mod n) /\ (s1 == s2) (mod n) ==> beal_klein_iform_modeq n
    (beal_klein_iinvdata_mainform d1 r1 s1) (beal_klein_iinvdata_mainform d2
    r2 s2)`,
  BEAL_KLEIN_MODEQ_TAC);;
