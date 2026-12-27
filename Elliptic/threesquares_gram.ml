(* ========================================================================= *)
(* Triples of vectors of Z^3 with a given Gram matrix, and Gauss's count of  *)
(* the representations of a binary quadratic form by x^2 + y^2 + z^2.        *)
(*                                                                           *)
(* A triple (u1,u2,u3) of vectors of Z^3 has the Gram matrix A, a symmetric  *)
(* integer matrix with entries a11, a12, a13, a22, a23, a33, when            *)
(* |x1 u1 + x2 u2 + x3 u3|^2 = sum a_ij x_i x_j for all integers x1, x2, x3; *)
(* equivalently u_i . u_j = a_ij (TSG_GRAM).                                 *)
(*                                                                           *)
(* - A positive definite A of determinant 1 is the Gram matrix of a triple   *)
(*   (TSG_TERNARY_GRAM). This is the reduction theory of                     *)
(*   Autoformalization/three_squares.ml (a minimal vector is primitive and   *)
(*   extends to a basis, the minimum is 1 by Hermite's bound, and a positive *)
(*   binary form of determinant 1 is a sum of two squares of linear forms,   *)
(*   TSG_BINARY_GRAM), with the change of basis kept and not only the        *)
(*   numbers represented.                                                    *)
(* - The triples with Gram matrix 1 are the 48 signed permutation matrices   *)
(*   (TSG_ORTHO_48).                                                         *)
(* - THREE_SQUARES_UNIMODULAR: a positive definite A of determinant 1 is the *)
(*   Gram matrix of exactly 48 triples, namely the triples O U0 with U0 one  *)
(*   of them, of determinant 1 or -1, and O orthogonal (TSG_GRAM_ORBIT).     *)
(* - TSG_BINARY_COUNT: let n be odd and squarefree, and let                  *)
(*   a x^2 + 2 b x y + c y^2 be a positive form with a c - b^2 = n and a     *)
(*   prime to n. The number of triples (v,u1,u2) with |v|^2 = n, v           *)
(*   orthogonal to u1 and u2, and u1 . u1 = a, u1 . u2 = b, u2 . u2 = c is   *)
(*   48 * 2^omega(n) if -a is a square modulo every prime of n, and 0        *)
(*   otherwise; omega(n) is the number of primes of n. A representation      *)
(*   (u1,u2) of the binary form by x^2 + y^2 + z^2 is counted with its two   *)
(*   vectors v = +-(u1 x u2); this is Gauss's count, the step behind his     *)
(*   formula for the number of vectors of norm n in Z^3. The theorem also    *)
(*   says that the set of these triples is finite.                           *)
(*                                                                           *)
(* The last theorem is proved by gluing. For such a triple the vector v is   *)
(* primitive, and v = l (b u1 - a u2) modulo n for exactly one l modulo n,   *)
(* which satisfies a l^2 = -1 modulo n. Then t = (v - l (b u1 - a u2)) / n   *)
(* is integral and (t,u1,u2) has the Gram matrix                             *)
(* ((1 + a l^2)/n, 0, l; 0, a, b; l, b, c) of determinant 1                  *)
(* (TSG_GLUE_EXISTS, TSG_GLUE_UNIQUE, TSG_GLUE_FORWARD); so the triples      *)
(* correspond to the pairs of a root l of a l^2 = -1 modulo n and one of the *)
(* 48 triples of the previous theorem. The number of roots is 2^omega(n) or  *)
(* 0 by the Chinese remainder theorem (TSG_ROOTS_COUNT).                     *)
(*                                                                           *)
(* Sources: C. F. Gauss, "Disquisitiones Arithmeticae", art. 291 (the        *)
(* representations of numbers and of binary forms by x^2 + y^2 + z^2);       *)
(* M. Nathanson, "Additive Number Theory: The Classical Bases", section 1.5  *)
(* (the reduction of ternary forms of determinant 1).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;
needs "Library/jacobi.ml";;
needs "Autoformalization/three_squares.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_threesquares_gram_iface = !the_interface;;
let ellport_threesquares_gram_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Gram matrix of a triple of integer vectors: the quadratic form of the *)
(* triple against the six inner products, and the determinant.               *)
(* ------------------------------------------------------------------------- *)

let TSG_GRAM = prove
 (`!p1 p2 p3 q1 q2 q3 r1 r2 r3 a11 a12 a13 a22 a23 a33:int.
        (!x1 x2 x3:int.
            (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
            (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
            (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
            a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
            &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
            &2 * a23 * x2 * x3) <=>
        p1 pow 2 + p2 pow 2 + p3 pow 2 = a11 /\
        q1 pow 2 + q2 pow 2 + q3 pow 2 = a22 /\
        r1 pow 2 + r2 pow 2 + r3 pow 2 = a33 /\
        p1 * q1 + p2 * q2 + p3 * q3 = a12 /\
        p1 * r1 + p2 * r2 + p3 * r3 = a13 /\
        q1 * r1 + q2 * r2 + q3 * r3 = a23`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MAP_EVERY (fun l -> MP_TAC(SPECL l th))
       [[`&1:int`; `&0:int`; `&0:int`]; [`&0:int`; `&1:int`; `&0:int`];
        [`&0:int`; `&0:int`; `&1:int`]; [`&1:int`; `&1:int`; `&0:int`];
        [`&1:int`; `&0:int`; `&1:int`]; [`&0:int`; `&1:int`; `&1:int`]]) THEN
    INT_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let TSG_DET_GRAM = INT_RING
 `!p1 p2 p3 q1 q2 q3 r1 r2 r3:int.
    (p1 pow 2 + p2 pow 2 + p3 pow 2) *
    ((q1 pow 2 + q2 pow 2 + q3 pow 2) * (r1 pow 2 + r2 pow 2 + r3 pow 2) -
     (q1 * r1 + q2 * r2 + q3 * r3) pow 2) -
    (p1 * q1 + p2 * q2 + p3 * q3) *
    ((p1 * q1 + p2 * q2 + p3 * q3) * (r1 pow 2 + r2 pow 2 + r3 pow 2) -
     (q1 * r1 + q2 * r2 + q3 * r3) * (p1 * r1 + p2 * r2 + p3 * r3)) +
    (p1 * r1 + p2 * r2 + p3 * r3) *
    ((p1 * q1 + p2 * q2 + p3 * q3) * (q1 * r1 + q2 * r2 + q3 * r3) -
     (q1 pow 2 + q2 pow 2 + q3 pow 2) * (p1 * r1 + p2 * r2 + p3 * r3)) =
    (p1 * (q2 * r3 - q3 * r2) + p2 * (q3 * r1 - q1 * r3) +
     p3 * (q1 * r2 - q2 * r1)) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* A positive binary form of determinant 1 is the form of a pair of vectors  *)
(* of Z^2: reduction, as BINARY_DISC1, with the matrix kept.                 *)
(* ------------------------------------------------------------------------- *)

let TSG_BINARY_GRAM = prove
 (`!A11:int.
        &0 < A11
        ==> !A12 A22:int.
                A11 * A22 - A12 pow 2 = &1
                ==> ?p1 p2 q1 q2:int.
                        !x y:int.
                           (x * p1 + y * q1) pow 2 + (x * p2 + y * q2) pow 2 =
                           A11 * x pow 2 + &2 * A12 * x * y + A22 * y pow 2`,
  MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
  REWRITE_TAC[INT_ABS_POS] THEN X_GEN_TAC `A11:int` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `A11:int = &1` THENL
   [MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `A12:int`; `&1:int`] THEN
    REPEAT GEN_TAC THEN
    UNDISCH_TAC `A11 * A22 - (A12:int) pow 2 = &1` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`A12:int`; `A11:int`] INT_BALANCED_REM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:int`) THEN
  ABBREV_TAC `B12:int = A12 - A11 * r` THEN
  ABBREV_TAC `B22:int = A11 * r pow 2 - &2 * A12 * r + A22` THEN
  SUBGOAL_THEN `A11 * B22 - (B12:int) pow 2 = &1` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B12"; "B22"] THEN
    UNDISCH_TAC `A11 * A22 - (A12:int) pow 2 = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < B22` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_LE_POW_2; INT_LT_MUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `B22:int < A11` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4:int <= A11 * A11` ASSUME_TAC THENL
     [TRANS_TAC INT_LE_TRANS `&2 * A11:int` THEN
      ASM_SMT_TAC[INT_LE_RMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `A11 * (&4 * B22):int < A11 * (&4 * A11)` MP_TAC THENL
     [ASM_SMT_TAC[SQ_BOUND];
      ASM_SIMP_TAC[INT_LT_LMUL_EQ] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `B22:int`) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(MP_TAC o SPECL [`B12:int`; `A11:int`]) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `A11 * B22 - (B12:int) pow 2 = &1` THEN INT_ARITH_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`q1:int`; `q2:int`; `p1 + r * q1:int`; `p2 + r * q2:int`] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:int`; `x + r * y:int`]) THEN
  MAP_EVERY EXPAND_TAC ["B12"; "B22"] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* A positive ternary form of determinant 1 is the form of a triple of       *)
(* vectors of Z^3. TSG_TERNARY_CHANGE: the algebra of the change of basis    *)
(* (the matrix with columns v, c2, c3 has determinant 1; in the new basis    *)
(* the form is (y1 + b12 y2 + b13 y3)^2 plus a binary form in y2, y3, which  *)
(* is the form of a pair of vectors s, t of Z^2).                            *)
(* ------------------------------------------------------------------------- *)

let TSG_TERNARY_CHANGE = prove
 (`!a11 a12 a13 a22 a23 a33 v1 v2 v3 c12 c13 c22 c23 c32 c33
    b12 b13 b22 b23 b33 s1 s2 t1 t2:int.
        v1 * (c22 * c33 - c23 * c32) -
        c12 * (v2 * c33 - c23 * v3) +
        c13 * (v2 * c32 - c22 * v3) = &1 /\
        a11 * v1 pow 2 + &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
        a22 * v2 pow 2 + &2 * a23 * v2 * v3 + a33 * v3 pow 2 = &1 /\
        a11 * c12 pow 2 + &2 * a12 * c12 * c22 + &2 * a13 * c12 * c32 +
        a22 * c22 pow 2 + &2 * a23 * c22 * c32 + a33 * c32 pow 2 = b22 /\
        a11 * c13 pow 2 + &2 * a12 * c13 * c23 + &2 * a13 * c13 * c33 +
        a22 * c23 pow 2 + &2 * a23 * c23 * c33 + a33 * c33 pow 2 = b33 /\
        a11 * v1 * c12 + a12 * (v1 * c22 + v2 * c12) +
        a13 * (v1 * c32 + v3 * c12) +
        a22 * v2 * c22 + a23 * (v2 * c32 + v3 * c22) + a33 * v3 * c32 = b12 /\
        a11 * v1 * c13 + a12 * (v1 * c23 + v2 * c13) +
        a13 * (v1 * c33 + v3 * c13) +
        a22 * v2 * c23 + a23 * (v2 * c33 + v3 * c23) + a33 * v3 * c33 = b13 /\
        a11 * c12 * c13 + a12 * (c12 * c23 + c22 * c13) +
        a13 * (c12 * c33 + c32 * c13) +
        a22 * c22 * c23 + a23 * (c22 * c33 + c32 * c23) +
        a33 * c32 * c33 = b23 /\
        (!x y:int.
            (x * s1 + y * t1) pow 2 + (x * s2 + y * t2) pow 2 =
            (b22 - b12 pow 2) * x pow 2 +
            &2 * (b23 - b12 * b13) * x * y +
            (b33 - b13 pow 2) * y pow 2)
        ==> ?p1 p2 p3 q1 q2 q3 r1 r2 r3:int.
                !x1 x2 x3:int.
                    (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
                    (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
                    (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
                    a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                    &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                    &2 * a23 * x2 * x3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `T11:int = c22 * c33 - c23 * c32` THEN
  ABBREV_TAC `T12:int = c13 * c32 - c12 * c33` THEN
  ABBREV_TAC `T13:int = c12 * c23 - c13 * c22` THEN
  ABBREV_TAC `T21:int = c23 * v3 - v2 * c33` THEN
  ABBREV_TAC `T22:int = v1 * c33 - c13 * v3` THEN
  ABBREV_TAC `T23:int = c13 * v2 - v1 * c23` THEN
  ABBREV_TAC `T31:int = v2 * c32 - v3 * c22` THEN
  ABBREV_TAC `T32:int = v3 * c12 - v1 * c32` THEN
  ABBREV_TAC `T33:int = v1 * c22 - v2 * c12` THEN
  MAP_EVERY EXISTS_TAC
   [`T11 + b12 * T21 + b13 * T31:int`;
    `s1 * T21 + t1 * T31:int`;
    `s2 * T21 + t2 * T31:int`;
    `T12 + b12 * T22 + b13 * T32:int`;
    `s1 * T22 + t1 * T32:int`;
    `s2 * T22 + t2 * T32:int`;
    `T13 + b12 * T23 + b13 * T33:int`;
    `s1 * T23 + t1 * T33:int`;
    `s2 * T23 + t2 * T33:int`] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`T21 * x1 + T22 * x2 + T23 * x3:int`;
    `T31 * x1 + T32 * x2 + T33 * x3:int`]) THEN
  MATCH_MP_TAC(INT_RING
   `!Y1:int. l2 = m2 /\ Y1 pow 2 = l1 /\ Y1 pow 2 + r2 = r
             ==> m2 = r2 ==> l1 + l2 = r`) THEN
  EXISTS_TAC
   `(T11 * x1 + T12 * x2 + T13 * x3) +
    b12 * (T21 * x1 + T22 * x2 + T23 * x3) +
    b13 * (T31 * x1 + T32 * x2 + T33 * x3):int` THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
     (fun th -> is_var(rand(concl th))))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th)))) THEN
    CONV_TAC INT_RING]);;

let TSG_TERNARY_GRAM = prove
 (`!a11 a12 a13 a22 a23 a33:int.
        &0 < a11 /\ &0 < a11 * a22 - a12 pow 2 /\
        a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) = &1
        ==> ?p1 p2 p3 q1 q2 q3 r1 r2 r3:int.
                !x1 x2 x3:int.
                    (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
                    (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
                    (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
                    a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                    &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                    &2 * a23 * x2 * x3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TERNARY_POSDEF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL TERNARY_MIN) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIN_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SL3_EXTEND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `b11:int = a11 * v1 pow 2 + &2 * a12 * v1 * v2 + &2 * a13 * v1 * v3 +
              a22 * v2 pow 2 + &2 * a23 * v2 * v3 + a33 * v3 pow 2` THEN
  ABBREV_TAC
   `b22:int = a11 * c12 pow 2 + &2 * a12 * c12 * c22 +
              &2 * a13 * c12 * c32 + a22 * c22 pow 2 +
              &2 * a23 * c22 * c32 + a33 * c32 pow 2` THEN
  ABBREV_TAC
   `b33:int = a11 * c13 pow 2 + &2 * a12 * c13 * c23 +
              &2 * a13 * c13 * c33 + a22 * c23 pow 2 +
              &2 * a23 * c23 * c33 + a33 * c33 pow 2` THEN
  ABBREV_TAC
   `b12:int = a11 * v1 * c12 + a12 * (v1 * c22 + v2 * c12) +
              a13 * (v1 * c32 + v3 * c12) + a22 * v2 * c22 +
              a23 * (v2 * c32 + v3 * c22) + a33 * v3 * c32` THEN
  ABBREV_TAC
   `b13:int = a11 * v1 * c13 + a12 * (v1 * c23 + v2 * c13) +
              a13 * (v1 * c33 + v3 * c13) + a22 * v2 * c23 +
              a23 * (v2 * c33 + v3 * c23) + a33 * v3 * c33` THEN
  ABBREV_TAC
   `b23:int = a11 * c12 * c13 + a12 * (c12 * c23 + c22 * c13) +
              a13 * (c12 * c33 + c32 * c13) + a22 * c22 * c23 +
              a23 * (c22 * c33 + c32 * c23) + a33 * c32 * c33` THEN
  MP_TAC(SPEC_ALL CONJ_MIN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `&0:int < b11` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`v1:int`; `v2:int`; `v3:int`] o
      check (fun th -> free_in `a11:int` (concl th) &&
                       not(free_in `v1:int` (concl th)))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b11 * (b22 * b33 - b23 pow 2) - b12 * (b12 * b33 - b13 * b23) +
    b13 * (b12 * b23 - b13 * b22):int = &1`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b11"; "b12"; "b13"; "b22"; "b23"; "b33"] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (let tm = `&1:int` in fun th ->
        is_eq(concl th) && rand(concl th) = tm))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y z:int.
        ~(x = &0 /\ y = &0 /\ z = &0)
        ==> &0 < b11 * x pow 2 + b22 * y pow 2 + b33 * z pow 2 +
                 &2 * b12 * x * y + &2 * b13 * x * z + &2 * b23 * y * z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LTE_TRANS THEN
    EXISTS_TAC `b11:int` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL POSDEF_MINOR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL HERMITE_A1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC `(b22:int) - b12 pow 2` TSG_BINARY_GRAM) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`b23 - b12 * b13:int`; `(b33:int) - b13 pow 2`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && free_in `b33:int` (concl th) &&
        rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`s1:int`; `s2:int`; `t1:int`; `t2:int`] THEN
  DISCH_TAC THEN MATCH_MP_TAC TSG_TERNARY_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`v1:int`; `v2:int`; `v3:int`; `c12:int`; `c13:int`; `c22:int`;
    `c23:int`; `c32:int`; `c33:int`; `b12:int`; `b13:int`; `b22:int`;
    `b23:int`; `b33:int`; `s1:int`; `s2:int`; `t1:int`; `t2:int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The triples with Gram matrix 1: the 48 signed permutation matrices. The   *)
(* first vector is one of the six unit vectors, the second one of the four   *)
(* unit vectors orthogonal to it, the third one of the two unit vectors      *)
(* orthogonal to both.                                                       *)
(* ------------------------------------------------------------------------- *)

let TSG_UNIT_VECTORS = prove
 (`!x y z:int.
        x pow 2 + y pow 2 + z pow 2 = &1 <=>
        (x,y,z) IN {(&1,&0,&0), (-- &1,&0,&0), (&0,&1,&0), (&0,-- &1,&0),
                    (&0,&0,&1), (&0,&0,-- &1)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:int = -- &1 \/ x = &0 \/ x = &1) /\
      (y:int = -- &1 \/ y = &0 \/ y = &1) /\
      (z:int = -- &1 \/ z = &0 \/ z = &1)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC(INT_ARITH
       `abs x <= abs(&1) ==> x:int = -- &1 \/ x = &0 \/ x = &1`) THEN
      REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
      ASM_SMT_TAC[INT_LE_POW_2];
      ASM_SMT_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let TSG_FILTER = prove
 (`(!P. {x:A | x IN {} /\ P x} = {}) /\
   (!P a s. {x:A | x IN a INSERT s /\ P x} =
            if P a then a INSERT {x | x IN s /\ P x}
            else {x | x IN s /\ P x})`,
  ASM_SMT_TAC[]);;

let TSG_IN_TRIPLE = prove
 (`!P (a:A) (b:B) (c:C). (a,b,c) IN {(x,y,z) | P x y z} <=> P a b c`,
  REWRITE_TAC[IN_ELIM_TRIPLE_THM]);;

let TSG_HAS_SIZE_TRIPLE = prove
 (`!(s:A->bool) (t:A->B->bool) (r:A->B->C->bool) m n k.
        s HAS_SIZE m /\
        (!x. x IN s ==> t x HAS_SIZE n) /\
        (!x y. x IN s /\ y IN t x ==> r x y HAS_SIZE k)
        ==> {(x,y,z) | x IN s /\ y IN t x /\ z IN r x y}
            HAS_SIZE (m * n * k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(x:A,y:B,z:C) | x IN s /\ y IN t x /\ z IN r x y} =
    {(x,w) | x IN s /\ w IN {(y,z) | y IN t x /\ z IN r x y}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TSG_IN_TRIPLE;
                IN_ELIM_PAIR_THM];
    ASM_SIMP_TAC[HAS_SIZE_PRODUCT_DEPENDENT]]);;

let TSG_GRAM_ID = prove
 (`!p1 p2 p3 q1 q2 q3 r1 r2 r3:int.
        (!x1 x2 x3:int.
            (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
            (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
            (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
            x1 pow 2 + x2 pow 2 + x3 pow 2) <=>
        p1 pow 2 + p2 pow 2 + p3 pow 2 = &1 /\
        q1 pow 2 + q2 pow 2 + q3 pow 2 = &1 /\
        r1 pow 2 + r2 pow 2 + r3 pow 2 = &1 /\
        p1 * q1 + p2 * q2 + p3 * q3 = &0 /\
        p1 * r1 + p2 * r2 + p3 * r3 = &0 /\
        q1 * r1 + q2 * r2 + q3 * r3 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM TSG_GRAM; INT_MUL_LID; INT_MUL_LZERO;
    INT_MUL_RZERO; INT_ADD_RID]);;

let TSG_ORTHO_48 = prove
 (`{(u1:int#int#int,u2:int#int#int,u3:int#int#int) |
        !x1 x2 x3:int.
           (x1 * FST u1 + x2 * FST u2 + x3 * FST u3) pow 2 +
           (x1 * FST(SND u1) + x2 * FST(SND u2) + x3 * FST(SND u3)) pow 2 +
           (x1 * SND(SND u1) + x2 * SND(SND u2) + x3 * SND(SND u3)) pow 2 =
           x1 pow 2 + x2 pow 2 + x3 pow 2}
   HAS_SIZE 48`,
  MATCH_MP_TAC(MESON[]
   `!t. s = t /\ t HAS_SIZE n ==> (s:A->bool) HAS_SIZE n`) THEN
  EXISTS_TAC
   `{(u1,u2,u3) |
        u1 IN {(&1:int,&0:int,&0:int), (-- &1,&0,&0), (&0,&1,&0),
               (&0,-- &1,&0), (&0,&0,&1), (&0,&0,-- &1)} /\
        u2 IN {u | u IN {(&1:int,&0:int,&0:int), (-- &1,&0,&0), (&0,&1,&0),
                         (&0,-- &1,&0), (&0,&0,&1), (&0,&0,-- &1)} /\
                   FST u1 * FST u + FST(SND u1) * FST(SND u) +
                   SND(SND u1) * SND(SND u) = &0} /\
        u3 IN {u | u IN {(&1:int,&0:int,&0:int), (-- &1,&0,&0), (&0,&1,&0),
                         (&0,-- &1,&0), (&0,&0,&1), (&0,&0,-- &1)} /\
                   FST u1 * FST u + FST(SND u1) * FST(SND u) +
                   SND(SND u1) * SND(SND u) = &0 /\
                   FST u2 * FST u + FST(SND u2) * FST(SND u) +
                   SND(SND u2) * SND(SND u) = &0}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TSG_IN_TRIPLE; IN_ELIM_THM;
      TSG_GRAM_ID; GSYM TSG_UNIT_VECTORS] THEN
    REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `48 = 6 * 4 * 2`] THEN
  MATCH_MP_TAC TSG_HAS_SIZE_TRIPLE THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT; NOT_IN_EMPTY;
    TSG_FILTER] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
    NOT_IN_EMPTY; PAIR_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The triples with a given Gram matrix A of determinant 1, when there is    *)
(* one: with U0 = (p,q,r) one of them, of determinant d = 1 or -1, the maps  *)
(* O -> O U0 and U -> U (d adj U0) are inverse bijections between the        *)
(* triples with Gram matrix 1 and those with Gram matrix A.                  *)
(* ------------------------------------------------------------------------- *)

let TSG_GRAM_ORBIT = prove
 (`!p1 p2 p3 q1 q2 q3 r1 r2 r3 a11 a12 a13 a22 a23 a33:int.
        (!x1 x2 x3:int.
            (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
            (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
            (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
            a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
            &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
            &2 * a23 * x2 * x3) /\
        a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) = &1
        ==> {(u1:int#int#int,u2:int#int#int,u3:int#int#int) |
                !x1 x2 x3:int.
                   (x1 * FST u1 + x2 * FST u2 + x3 * FST u3) pow 2 +
                   (x1 * FST(SND u1) + x2 * FST(SND u2) +
                    x3 * FST(SND u3)) pow 2 +
                   (x1 * SND(SND u1) + x2 * SND(SND u2) +
                    x3 * SND(SND u3)) pow 2 =
                   a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                   &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                   &2 * a23 * x2 * x3}
            HAS_SIZE 48`,
  let DET_TAC =
    REPEAT CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(d:int) pow 2 = &1`;
      `p1 * (q2 * r3 - q3 * r2) + p2 * (q3 * r1 - q1 * r3) +
       p3 * (q1 * r2 - q2 * r1):int = d`] THEN
    CONV_TAC INT_RING in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U0") ASSUME_TAC) THEN
  ABBREV_TAC
   `d:int = p1 * (q2 * r3 - q3 * r2) + p2 * (q3 * r1 - q1 * r3) +
            p3 * (q1 * r2 - q2 * r1)` THEN
  SUBGOAL_THEN `(d:int) pow 2 = &1` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM TSG_DET_GRAM] THEN
    USE_THEN "U0" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TSG_GRAM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`] BIJECTIONS_HAS_SIZE)
   TSG_ORTHO_48) THEN
  MAP_EVERY EXISTS_TAC
   [`\((o11,o12,o13),(o21,o22,o23),(o31,o32,o33)).
        ((p1:int) * o11 + p2 * o21 + p3 * o31,
         p1 * o12 + p2 * o22 + p3 * o32,
         p1 * o13 + p2 * o23 + p3 * o33),
        ((q1:int) * o11 + q2 * o21 + q3 * o31,
         q1 * o12 + q2 * o22 + q3 * o32,
         q1 * o13 + q2 * o23 + q3 * o33),
        ((r1:int) * o11 + r2 * o21 + r3 * o31,
         r1 * o12 + r2 * o22 + r3 * o32,
         r1 * o13 + r2 * o23 + r3 * o33)`;
    `\((u11,u12,u13),(u21,u22,u23),(u31,u32,u33)).
        ((d:int) * ((q2 * r3 - q3 * r2) * u11 + (r2 * p3 - r3 * p2) * u21 +
                    (p2 * q3 - p3 * q2) * u31),
         d * ((q2 * r3 - q3 * r2) * u12 + (r2 * p3 - r3 * p2) * u22 +
              (p2 * q3 - p3 * q2) * u32),
         d * ((q2 * r3 - q3 * r2) * u13 + (r2 * p3 - r3 * p2) * u23 +
              (p2 * q3 - p3 * q2) * u33)),
        (d * ((q3 * r1 - q1 * r3) * u11 + (r3 * p1 - r1 * p3) * u21 +
              (p3 * q1 - p1 * q3) * u31),
         d * ((q3 * r1 - q1 * r3) * u12 + (r3 * p1 - r1 * p3) * u22 +
              (p3 * q1 - p1 * q3) * u32),
         d * ((q3 * r1 - q1 * r3) * u13 + (r3 * p1 - r1 * p3) * u23 +
              (p3 * q1 - p1 * q3) * u33)),
        (d * ((q1 * r2 - q2 * r1) * u11 + (r1 * p2 - r2 * p1) * u21 +
              (p1 * q2 - p2 * q1) * u31),
         d * ((q1 * r2 - q2 * r1) * u12 + (r1 * p2 - r2 * p1) * u22 +
              (p1 * q2 - p2 * q1) * u32),
         d * ((q1 * r2 - q2 * r1) * u13 + (r1 * p2 - r2 * p1) * u23 +
              (p1 * q2 - p2 * q1) * u33))`] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TSG_IN_TRIPLE; PAIR_EQ] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`o11:int`; `o12:int`; `o13:int`; `o21:int`; `o22:int`; `o23:int`;
      `o31:int`; `o32:int`; `o33:int`] THEN
    DISCH_THEN(LABEL_TAC "O") THEN CONJ_TAC THENL [ALL_TAC; DET_TAC] THEN
    REPEAT GEN_TAC THEN
    USE_THEN "U0" (MP_TAC o SPECL [`x1:int`; `x2:int`; `x3:int`]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "O" (MP_TAC o SPECL
     [`x1 * p1 + x2 * q1 + x3 * r1:int`;
      `x1 * p2 + x2 * q2 + x3 * r2:int`;
      `x1 * p3 + x2 * q3 + x3 * r3:int`]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`u11:int`; `u12:int`; `u13:int`; `u21:int`; `u22:int`; `u23:int`;
    `u31:int`; `u32:int`; `u33:int`] THEN
  DISCH_THEN(LABEL_TAC "U") THEN CONJ_TAC THENL [ALL_TAC; DET_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y1:int`; `y2:int`; `y3:int`] THEN
  ABBREV_TAC
   `z1:int = d * ((q2 * r3 - q3 * r2) * y1 + (q3 * r1 - q1 * r3) * y2 +
                  (q1 * r2 - q2 * r1) * y3)` THEN
  ABBREV_TAC
   `z2:int = d * ((r2 * p3 - r3 * p2) * y1 + (r3 * p1 - r1 * p3) * y2 +
                  (r1 * p2 - r2 * p1) * y3)` THEN
  ABBREV_TAC
   `z3:int = d * ((p2 * q3 - p3 * q2) * y1 + (p3 * q1 - p1 * q3) * y2 +
                  (p1 * q2 - p2 * q1) * y3)` THEN
  SUBGOAL_THEN
   `z1 * p1 + z2 * q1 + z3 * r1:int = y1 /\
    z1 * p2 + z2 * q2 + z3 * r2:int = y2 /\
    z1 * p3 + z2 * q3 + z3 * r3:int = y3`
   (fun th -> USE_THEN "U0" (MP_TAC o REWRITE_RULE[th] o
                             SPECL [`z1:int`; `z2:int`; `z3:int`]))
  THENL
   [MAP_EVERY EXPAND_TAC ["z1"; "z2"; "z3"] THEN DET_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "U" (MP_TAC o SPECL [`z1:int`; `z2:int`; `z3:int`]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY EXPAND_TAC ["z1"; "z2"; "z3"] THEN CONV_TAC INT_RING);;

let THREE_SQUARES_UNIMODULAR = prove
 (`!a11 a12 a13 a22 a23 a33:int.
        &0 < a11 /\ &0 < a11 * a22 - a12 pow 2 /\
        a11 * (a22 * a33 - a23 pow 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) = &1
        ==> {(u1:int#int#int,u2:int#int#int,u3:int#int#int) |
               (!x1 x2 x3:int.
                  (x1 * FST u1 + x2 * FST u2 + x3 * FST u3) pow 2 +
                  (x1 * FST(SND u1) + x2 * FST(SND u2) +
                   x3 * FST(SND u3)) pow 2 +
                  (x1 * SND(SND u1) + x2 * SND(SND u2) +
                   x3 * SND(SND u3)) pow 2 =
                  a11 * x1 pow 2 + a22 * x2 pow 2 + a33 * x3 pow 2 +
                  &2 * a12 * x1 * x2 + &2 * a13 * x1 * x3 +
                  &2 * a23 * x2 * x3)}
            HAS_SIZE 48`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TSG_TERNARY_GRAM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC TSG_GRAM_ORBIT THEN
  MAP_EVERY EXISTS_TAC
   [`p1:int`; `p2:int`; `p3:int`; `q1:int`; `q2:int`; `q3:int`;
    `r1:int`; `r2:int`; `r3:int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The roots of a l^2 = -1 modulo an odd squarefree n prime to a: two        *)
(* modulo a prime p if -a is a square modulo p and none otherwise            *)
(* (TSG_ROOTS_PRIME); the product over coprime moduli by the Chinese         *)
(* remainder theorem (TSG_ROOTS_MUL); so 2^omega(n) or 0 (TSG_ROOTS_COUNT).  *)
(* TSG_JACOBI_RESIDUE: the Legendre symbol of a unit modulo a prime.         *)
(* ------------------------------------------------------------------------- *)

let TSG_JACOBI_RESIDUE = prove
 (`!p x:int.
        prime p /\ ~(&p divides x)
        ==> (int_jacobi(x,&p) = &1 <=> ?y:int. (y pow 2 == x) (mod &p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `?r. x rem &p = &r` (X_CHOOSE_TAC `r:num`) THENL
   [EXISTS_TAC `num_of_int(x rem &p)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_JACOBI_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_CONG_RREM] THEN
  ASM_SIMP_TAC[INT_JACOBI_NUMS; GSYM INT_OF_NUM_POWER_RESIDUE] THEN
  ASM_SMT_TAC[JACOBI_PRIME; num_divides; INT_REM_EQ_0; INT_REM_REM]);;

let TSG_ROOTS_PRIME = prove
 (`!a:int p.
        prime p /\ ~(p = 2) /\ coprime(a,&p)
        ==> {l:int | &0 <= l /\ l < &p /\
                     (a * l pow 2 + &1 == &0) (mod &p)}
            HAS_SIZE (if int_jacobi(--a,&p) = &1 then 2 else 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int divides &1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (--a:int))` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `coprime(a:int,&p)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TSG_JACOBI_RESIDUE] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `y:int`) THEN
    SUBGOAL_THEN `?z:int. (y * z == &1) (mod &p)`
     (X_CHOOSE_TAC `z:int`)
    THENL
     [MAP_EVERY UNDISCH_TAC
       [`((y:int) pow 2 == --a) (mod &p)`; `coprime(a:int,&p)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ABBREV_TAC `l1:int = z rem &p` THEN
    SUBGOAL_THEN `(a * (l1:int) pow 2 + &1 == &0) (mod &p)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`z:int`; `&p:int`] INT_REM_MOD_SELF) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`((y:int) pow 2 == --a) (mod &p)`;
        `(y * z:int == &1) (mod &p)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0:int <= l1 /\ l1 < &p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0:int < l1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_LT_LE] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `~(&p:int divides &1)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(a * (&0:int) pow 2 + &1 == &0) (mod &p)` THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{l:int | &0 <= l /\ l < &p /\ (a * l pow 2 + &1 == &0) (mod &p)} =
      {l1, &p - l1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `l:int` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `&p divides (l - l1) * ((l + l1) - &p:int)` MP_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [`(a * (l:int) pow 2 + &1 == &0) (mod &p)`;
            `(a * (l1:int) pow 2 + &1 == &0) (mod &p)`;
            `coprime(a:int,&p)`] THEN
          CONV_TAC INTEGER_RULE;
          ALL_TAC] THEN
        ASM_SMT_TAC[PRIME_INT_DIVPROD_EQ; INT_DIVIDES_LE];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN
        UNDISCH_TAC `(a * (l1:int) pow 2 + &1 == &0) (mod &p)` THEN
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l1:int = &p - l1)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `&p:int divides &4` MP_TAC THENL
       [UNDISCH_TAC `(a * (l1:int) pow 2 + &1 == &0) (mod &p)` THEN
        SUBGOAL_THEN `&p:int = &2 * l1` SUBST1_TAC THENL
         [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
        ASM_SMT_TAC[num_divides; PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME;
          PRIME_2]];
      ASM_SMT_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]];
    SUBGOAL_THEN
     `{l:int | &0 <= l /\ l < &p /\ (a * l pow 2 + &1 == &0) (mod &p)} = {}`
     (fun th -> REWRITE_TAC[th; HAS_SIZE_0]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `l:int` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    EXISTS_TAC `a * l:int` THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The integers l with 0 <= l < m and a property, counted as the natural     *)
(* numbers below m with that property.                                       *)
(* ------------------------------------------------------------------------- *)

let TSG_RESIDUES_HAS_SIZE = prove
 (`!P m k. {l:int | &0 <= l /\ l < &m /\ P l} HAS_SIZE k <=>
           {x:num | x < m /\ P(&x)} HAS_SIZE k`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{l:int | &0 <= l /\ l < &m /\ P l} =
    IMAGE int_of_num {x:num | x < m /\ P(&x)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[INT_OF_NUM_LT; INT_POS; INT_OF_NUM_EXISTS];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ_EQ THEN SIMP_TAC[INT_OF_NUM_EQ]]);;

let TSG_ROOTS_MUL = prove
 (`!a:int m n j k.
        coprime(m,n) /\ ~(m = 0) /\ ~(n = 0) /\
        {l:int | &0 <= l /\ l < &m /\ (a * l pow 2 + &1 == &0) (mod &m)}
        HAS_SIZE j /\
        {l:int | &0 <= l /\ l < &n /\ (a * l pow 2 + &1 == &0) (mod &n)}
        HAS_SIZE k
        ==> {l:int | &0 <= l /\ l < &(m * n) /\
                     (a * l pow 2 + &1 == &0) (mod &(m * n))}
            HAS_SIZE (j * k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TSG_RESIDUES_HAS_SIZE] THEN STRIP_TAC THEN
  MATCH_MP_TAC CHINESE_REMAINDER_COUNT THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ((a:int) * &x pow 2 + &1 == &0) (mod &m)`;
    `\x. ((a:int) * &x pow 2 + &1 == &0) (mod &n)`] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_MUL] THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&x:int`; `&m:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`&x:int`; `&n:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `coprime(m:num,n)` THEN REWRITE_TAC[num_coprime] THEN
  CONV_TAC INTEGER_RULE);;

let TSG_ROOTS_COUNT = prove
 (`!a:int n.
        squarefree n /\ ODD n /\ coprime(a,&n)
        ==> {l:int | &0 <= l /\ l < &n /\ (a * l pow 2 + &1 == &0) (mod &n)}
            HAS_SIZE
            (if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
             then 2 EXP CARD {p | prime p /\ p divides n} else 0)`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!p. ~(prime p /\ p divides 1)`
     (fun th -> REWRITE_TAC[th; EMPTY_GSPEC; CARD_CLAUSES; EXP])
    THENL [MESON_TAC[DIVIDES_ONE; PRIME_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{l:int | &0 <= l /\ l < &1 /\ (a * l pow 2 + &1 == &0) (mod &1)} =
      {&0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_CONG_MOD_1] THEN
      INT_ARITH_TAC;
      ASM_SMT_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  UNDISCH_TAC `coprime(a:int,&(p * m))` THEN
  UNDISCH_TAC `ODD(p * m)` THEN UNDISCH_TAC `squarefree(p * m)` THEN
  REWRITE_TAC[SQUAREFREE_MUL; ODD_MULT; GSYM INT_OF_NUM_MUL;
              INT_COPRIME_RMUL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPEC_ALL TSG_ROOTS_PRIME) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL
   [`a:int`; `p:num`; `m:num`;
    `if int_jacobi(--a,&p) = &1 then 2 else 0`;
    `if !q. prime q /\ q divides m ==> int_jacobi(--a,&q) = &1
     then 2 EXP CARD {q | prime q /\ q divides m} else 0`]
   TSG_ROOTS_MUL) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides p * m <=> q = p \/ prime q /\ q divides m`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  REWRITE_TAC[SET_RULE `{q:num | q = p \/ P q} = p INSERT {q | P q}`;
              MESON[] `(!q:num. q = p \/ P q ==> Q q) <=>
                       Q p /\ (!q. P q ==> Q q)`] THEN
  SUBGOAL_THEN `~(p IN {q | prime q /\ q divides m})` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_SPECIAL_DIVISORS; EXP] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gluing. Let (v,q,r) be a triple with |v|^2 = n squarefree, v orthogonal   *)
(* to q and r, and (q,r) with the Gram matrix (a,b;b,c), a c - b^2 = n, a    *)
(* prime to n. The vector v is primitive (TSG_PRIMITIVE), and                *)
(* v v^T + c q q^T + a r r^T - b (q r^T + r q^T) = n. So v = l (b q - a r)   *)
(* modulo n for an l, and p = (v - l (b q - a r)) / n gives a triple (p,q,r) *)
(* with Gram matrix ((a l^2 + 1)/n, 0, l; 0, a, b; l, b, c)                  *)
(* (TSG_GLUE_EXISTS); conversely (TSG_GLUE_FORWARD); l and p are determined  *)
(* by the triple (TSG_GLUE_UNIQUE).                                          *)
(* ------------------------------------------------------------------------- *)

let TSG_SQUAREFREE_DIVIDES = prove
 (`!n x:int. squarefree n /\ &n divides x pow 2 ==> &n divides x`,
  ASM_SMT_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS; INT_POW2_ABS; INT_DIVIDES_RABS;
    INT_OF_NUM_POW; num_divides; SQUAREFREE_DIVEXP]);;

let TSG_SQUAREFREE_UNIT = prove
 (`!n g:int. squarefree n /\ g pow 2 divides &n ==> g pow 2 = &1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?m. abs(g:int) = &m` (X_CHOOSE_TAC `m:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
  ASM_SMT_TAC[INT_POW2_ABS; INT_OF_NUM_POW; num_divides; squarefree]);;

let TSG_PRIMITIVE = prove
 (`!n v1 v2 v3:int.
        squarefree n /\ v1 pow 2 + v2 pow 2 + v3 pow 2 = &n
        ==> ?z1 z2 z3:int. v1 * z1 + v2 * z2 + v3 * z3 = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`v1:int`; `v2:int`; `v3:int`] INT_GCD3_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TSG_SQUAREFREE_UNIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     ((=) `&n:int` o rand o concl)) THEN
    MAP_EVERY UNDISCH_TAC
     [`(g:int) divides v1`; `(g:int) divides v2`; `(g:int) divides v3`] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`g * x:int`; `g * y:int`; `g * z:int`] THEN
  MAP_EVERY UNDISCH_TAC
   [`(g:int) pow 2 = &1`; `g:int = v1 * x + v2 * y + v3 * z`] THEN
  CONV_TAC INT_RING);;

let TSG_GRAM_ORTH = prove
 (`!v1 v2 v3 q1 q2 q3 r1 r2 r3 n a b c:int.
        (!x0 x1 x2:int.
            (x0 * v1 + x1 * q1 + x2 * r1) pow 2 +
            (x0 * v2 + x1 * q2 + x2 * r2) pow 2 +
            (x0 * v3 + x1 * q3 + x2 * r3) pow 2 =
            n * x0 pow 2 + a * x1 pow 2 + &2 * b * x1 * x2 +
            c * x2 pow 2) <=>
        v1 pow 2 + v2 pow 2 + v3 pow 2 = n /\
        q1 pow 2 + q2 pow 2 + q3 pow 2 = a /\
        r1 pow 2 + r2 pow 2 + r3 pow 2 = c /\
        v1 * q1 + v2 * q2 + v3 * q3 = &0 /\
        v1 * r1 + v2 * r2 + v3 * r3 = &0 /\
        q1 * r1 + q2 * r2 + q3 * r3 = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM TSG_GRAM] THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TSG_GLUE_FORWARD = prove
 (`!n k a b c l p1 p2 p3 q1 q2 q3 r1 r2 r3:int.
        a * c - b pow 2 = n /\ n * k = a * l pow 2 + &1 /\
        (!x1 x2 x3:int.
            (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
            (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
            (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
            k * x1 pow 2 + a * x2 pow 2 + c * x3 pow 2 +
            &2 * &0 * x1 * x2 + &2 * l * x1 * x3 + &2 * b * x2 * x3)
        ==> !x0 x1 x2:int.
                (x0 * (n * p1 + (l * b) * q1 - (l * a) * r1) +
                 x1 * q1 + x2 * r1) pow 2 +
                (x0 * (n * p2 + (l * b) * q2 - (l * a) * r2) +
                 x1 * q2 + x2 * r2) pow 2 +
                (x0 * (n * p3 + (l * b) * q3 - (l * a) * r3) +
                 x1 * q3 + x2 * r3) pow 2 =
                n * x0 pow 2 + a * x1 pow 2 + &2 * b * x1 * x2 +
                c * x2 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n * x0:int`; `x0 * l * b + x1:int`; `x2 - x0 * l * a:int`]) THEN
  MATCH_MP_TAC(MESON[] `(x:int) = x' /\ y = y' ==> x' = y ==> x = y'`) THEN
  CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let TSG_GLUE_UNIQUE = prove
 (`!n a b c l l' p1 p2 p3 p1' p2' p3' q1 q2 q3 r1 r2 r3:int.
        squarefree n /\ coprime(a,&n) /\ a * c - b pow 2 = &n /\
        &0 <= l /\ l < &n /\ &0 <= l' /\ l' < &n /\
        q1 pow 2 + q2 pow 2 + q3 pow 2 = a /\
        q1 * r1 + q2 * r2 + q3 * r3 = b /\
        r1 pow 2 + r2 pow 2 + r3 pow 2 = c /\
        &n * p1 + (l * b) * q1 - (l * a) * r1 =
        &n * p1' + (l' * b) * q1 - (l' * a) * r1 /\
        &n * p2 + (l * b) * q2 - (l * a) * r2 =
        &n * p2' + (l' * b) * q2 - (l' * a) * r2 /\
        &n * p3 + (l * b) * q3 - (l * a) * r3 =
        &n * p3' + (l' * b) * q3 - (l' * a) * r3
        ==> l = l' /\ p1 = p1' /\ p2 = p2' /\ p3 = p3'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_EQ; SQUAREFREE_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `l:int = l'` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n:int` THEN
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_CONG]] THEN
    MATCH_MP_TAC TSG_SQUAREFREE_DIVIDES THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&n divides (l - l') pow 2 * a:int` MP_TAC THENL
     [SUBGOAL_THEN
       `(l - l') pow 2 * a:int =
        &n * ((p1' - p1) pow 2 + (p2' - p2) pow 2 + (p3' - p3) pow 2)`
      SUBST1_TAC THENL
       [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) || is_neg(concl th)))) THEN
        CONV_TAC INT_RING;
        CONV_TAC INTEGER_RULE];
      UNDISCH_TAC `coprime(a:int,&n)` THEN CONV_TAC INTEGER_RULE];
    REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_eq(concl th) || is_neg(concl th)))) THEN
    CONV_TAC INT_RING]);;

let TSG_GLUE_EXISTS = prove
 (`!n a b c v1 v2 v3 q1 q2 q3 r1 r2 r3:int.
        squarefree n /\ coprime(a,&n) /\ a * c - b pow 2 = &n /\
        (!x0 x1 x2:int.
            (x0 * v1 + x1 * q1 + x2 * r1) pow 2 +
            (x0 * v2 + x1 * q2 + x2 * r2) pow 2 +
            (x0 * v3 + x1 * q3 + x2 * r3) pow 2 =
            &n * x0 pow 2 + a * x1 pow 2 + &2 * b * x1 * x2 +
            c * x2 pow 2)
        ==> ?l p1 p2 p3:int.
                &0 <= l /\ l < &n /\ (a * l pow 2 + &1 == &0) (mod &n) /\
                v1 = &n * p1 + (l * b) * q1 - (l * a) * r1 /\
                v2 = &n * p2 + (l * b) * q2 - (l * a) * r2 /\
                v3 = &n * p3 + (l * b) * q3 - (l * a) * r3 /\
                (!x1 x2 x3:int.
                    (x1 * p1 + x2 * q1 + x3 * r1) pow 2 +
                    (x1 * p2 + x2 * q2 + x3 * r2) pow 2 +
                    (x1 * p3 + x2 * q3 + x3 * r3) pow 2 =
                    (a * l pow 2 + &1) div &n * x1 pow 2 + a * x2 pow 2 +
                    c * x3 pow 2 + &2 * &0 * x1 * x2 + &2 * l * x1 * x3 +
                    &2 * b * x2 * x3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TSG_GRAM_ORTH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&n:int = &0) /\ &0:int < &n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; SQUAREFREE_IMP_NZ; LE_1];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TSG_PRIMITIVE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a':int. (a * a' == &1) (mod &n)` (X_CHOOSE_TAC `a':int`)
  THENL
   [UNDISCH_TAC `coprime(a:int,&n)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `v1 + (c * q1 - b * r1) * (q1 * z1 + q2 * z2 + q3 * z3) +
         (a * r1 - b * q1) * (r1 * z1 + r2 * z2 + r3 * z3):int = &n * z1 /\
    v2 + (c * q2 - b * r2) * (q1 * z1 + q2 * z2 + q3 * z3) +
         (a * r2 - b * q2) * (r1 * z1 + r2 * z2 + r3 * z3):int = &n * z2 /\
    v3 + (c * q3 - b * r3) * (q1 * z1 + q2 * z2 + q3 * z3) +
         (a * r3 - b * q3) * (r1 * z1 + r2 * z2 + r3 * z3):int = &n * z3`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_eq(concl th) || is_neg(concl th)))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ABBREV_TAC `Q:int = q1 * z1 + q2 * z2 + q3 * z3` THEN
  ABBREV_TAC `R:int = r1 * z1 + r2 * z2 + r3 * z3` THEN
  ABBREV_TAC `l:int = (a' * (a * R - b * Q)) rem &n` THEN
  SUBGOAL_THEN
   `&0:int <= l /\ l < &n /\ (l == a' * (a * R - b * Q)) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_REM_MOD_SELF];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `&n divides v1 - (l * b) * q1 + (l * a) * r1:int /\
      &n divides v2 - (l * b) * q2 + (l * a) * r2:int /\
      &n divides v3 - (l * b) * q3 + (l * a) * r3:int`
    MP_TAC THENL
     [MP_TAC th THEN
      MAP_EVERY UNDISCH_TAC
       [`(l:int == a' * (a * R - b * Q)) (mod &n)`;
        `(a * a':int == &1) (mod &n)`;
        `a * c - (b:int) pow 2 = &n`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC]) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p1:int`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `p2:int`) (X_CHOOSE_TAC `p3:int`))) THEN
  MAP_EVERY EXISTS_TAC [`l:int`; `p1:int`; `p2:int`; `p3:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p1 * q1 + p2 * q2 + p3 * q3:int = &0 /\
    p1 * r1 + p2 * r2 + p3 * r3:int = l /\
    &n * (p1 pow 2 + p2 pow 2 + p3 pow 2):int = a * l pow 2 + &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_eq(concl th) || is_neg(concl th)))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  UNDISCH_TAC
   `&n * (p1 pow 2 + p2 pow 2 + p3 pow 2):int = a * l pow 2 + &1` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TSG_GRAM; INT_DIV_MUL] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INTEGER_RULE;
    ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Gauss's count. The triples (v,u1,u2) are the images of the pairs of a     *)
(* root l of a l^2 = -1 modulo n, 0 <= l < n, and a triple (t,u1,u2) with    *)
(* the Gram matrix of determinant 1 above, under the injective map           *)
(* (l,(t,u1,u2)) -> (n t + l (b u1 - a u2),u1,u2). TSG_BINARY_COUNT: the     *)
(* count for an odd squarefree n, with the finiteness of the set.            *)
(* ------------------------------------------------------------------------- *)

let TSG_BINARY_COUNT = prove
 (`!n a b c:int.
        squarefree n /\ ODD n /\
        &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&n)
        ==> {(v:int#int#int,u1:int#int#int,u2:int#int#int) |
               (!x0 x1 x2:int.
                  (x0 * FST v + x1 * FST u1 + x2 * FST u2) pow 2 +
                  (x0 * FST(SND v) + x1 * FST(SND u1) +
                   x2 * FST(SND u2)) pow 2 +
                  (x0 * SND(SND v) + x1 * SND(SND u1) +
                   x2 * SND(SND u2)) pow 2 =
                  &n * x0 pow 2 + a * x1 pow 2 + &2 * b * x1 * x2 +
                  c * x2 pow 2)}
            HAS_SIZE
            (if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
             then 48 * 2 EXP CARD {p | prime p /\ p divides n} else 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSG_ROOTS_COUNT) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `R = {l:int | &0 <= l /\ l < &n /\ (a * l pow 2 + &1 == &0) (mod &n)}` THEN
  ABBREV_TAC
   `N = if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
        then 2 EXP CARD {p | prime p /\ p divides n} else 0` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
     then 48 * 2 EXP CARD {p | prime p /\ p divides n} else 0) = N * 48`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!t. s = t /\ t HAS_SIZE n ==> (s:A->bool) HAS_SIZE n`) THEN
  EXISTS_TAC
   `IMAGE (\(l:int,t1:int#int#int,t2:int#int#int,t3:int#int#int).
              (&n * FST t1 + (l * b) * FST t2 - (l * a) * FST t3,
               &n * FST(SND t1) + (l * b) * FST(SND t2) -
               (l * a) * FST(SND t3),
               &n * SND(SND t1) + (l * b) * SND(SND t2) -
               (l * a) * SND(SND t3)),t2,t3)
          {(l,w) | l IN R /\
                   w IN {(t1:int#int#int,t2:int#int#int,t3:int#int#int) |
                           !x1 x2 x3:int.
                              (x1 * FST t1 + x2 * FST t2 +
                               x3 * FST t3) pow 2 +
                              (x1 * FST(SND t1) + x2 * FST(SND t2) +
                               x3 * FST(SND t3)) pow 2 +
                              (x1 * SND(SND t1) + x2 * SND(SND t2) +
                               x3 * SND(SND t3)) pow 2 =
                              (a * l pow 2 + &1) div &n * x1 pow 2 +
                              a * x2 pow 2 + c * x3 pow 2 +
                              &2 * &0 * x1 * x2 + &2 * l * x1 * x3 +
                              &2 * b * x2 * x3}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; TSG_IN_TRIPLE] THEN
    MAP_EVERY X_GEN_TAC
     [`v1:int`; `v2:int`; `v3:int`; `q1:int`; `q2:int`; `q3:int`;
      `r1:int`; `r2:int`; `r3:int`] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC_ALL TSG_GLUE_EXISTS) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `(l:int,(p1:int,p2:int,p3:int),(q1:int,q2:int,q3:int),
         (r1:int,r2:int,r3:int))` THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_REWRITE_TAC[IN_ELIM_PAIR_THM; TSG_IN_TRIPLE] THEN
      EXPAND_TAC "R" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
        TSG_IN_TRIPLE; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`l:int`; `p1:int`; `p2:int`; `p3:int`; `t1:int`; `t2:int`;
        `t3:int`; `s1:int`; `s2:int`; `s3:int`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC TSG_GLUE_FORWARD THEN
      EXISTS_TAC `(a * l pow 2 + &1) div &n:int` THEN
      ASM_REWRITE_TAC[INT_MUL_DIV_EQ] THEN
      UNDISCH_TAC `(l:int) IN R` THEN EXPAND_TAC "R" THEN
      SIMP_TAC[IN_ELIM_THM; INT_CONG_0_DIVIDES]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; TSG_IN_TRIPLE; PAIR_EQ] THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM; TSG_GRAM] THEN
    MAP_EVERY X_GEN_TAC
     [`l:int`; `p1:int`; `p2:int`; `p3:int`; `q1:int`; `q2:int`; `q3:int`;
      `r1:int`; `r2:int`; `r3:int`;
      `l':int`; `p1':int`; `p2':int`; `p3':int`; `q1':int`; `q2':int`;
      `q3':int`; `r1':int`; `r2':int`; `r3':int`] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_var(lhand(concl th)) && is_var(rand(concl th))))) THEN
    MP_TAC(SPEC_ALL TSG_GLUE_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:int` THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM;
    INT_CONG_0_DIVIDES; int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `k:int`))) THEN
  MATCH_MP_TAC THREE_SQUARES_UNIMODULAR THEN
  ASM_SMT_TAC[INT_DIV_MUL; INT_LT_MUL_EQ]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_threesquares_gram_iface;;
type_invention_error := ellport_threesquares_gram_tie;;
