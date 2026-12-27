(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: reduction of binary cubic  *)
(* forms. Every valid integral cubic of nonzero discriminant z is carried by *)
(* a unimodular change of variables to a normal one: g >= 0,                 *)
(* 3 A^2 <= 4 |z|, 27 a^4 <= 256 |z|, shear-reduced.                         *)
(*                                                                           *)
(* Main result: BEAL_MORDELL_REDUCE.                                         *)
(*                                                                           *)
(* THE HERMITE BOUND IN DIMENSION TWO. BEAL_MORDELL_HERMITE: a positive      *)
(* definite real binary quadratic form                                       *)
(*     Q(x,y) = a x^2 + 2 b x y + c y^2,  a > 0,  a c - b^2 > 0              *)
(* takes at the first vector p of some basis (p,q) of Z^2 of determinant 1   *)
(* a value with 3 Q(p)^2 <= 4 (a c - b^2). No complex numbers, square        *)
(* roots or group actions are needed. Direct proof for binary forms, as it   *)
(* is carried out here:                                                      *)
(*  1. a Q(x,y) = (a x + b y)^2 + (a c - b^2) y^2 and                        *)
(*     c Q(x,y) = (b x + c y)^2 + (a c - b^2) x^2, so Q(x,y) <= a forces     *)
(*     (a c - b^2) y^2 <= a^2 and (a c - b^2) x^2 <= a c: the integer        *)
(*     vectors with Q <= a lie in a finite box (FINITE_INT_SEG), and (1,0)   *)
(*     is one of them (BEAL_MORDELL_REDUCTION_BOX).                          *)
(*  2. So Q has a least value mu > 0 on the nonzero integer vectors          *)
(*     (INF_FINITE_LEMMA on the finite set of values Q <= a), attained at p  *)
(*     (BEAL_MORDELL_REDUCTION_MIN, BEAL_MORDELL_REDUCTION_POSDEF).          *)
(*  3. p is primitive (else p / gcd has a smaller value), so by Bezout       *)
(*     there is q0 with p1 q02 - p2 q01 = 1 (BEAL_MORDELL_REDUCTION_BEZOUT). *)
(*  4. With beta the value of the bilinear form at (p,q0), take the integer  *)
(*     k with abs(beta + k mu) <= mu / 2 (BEAL_MORDELL_REDUCTION_ROUND) and  *)
(*     q = q0 + k p: still determinant 1.                                    *)
(*  5. Q(q) >= mu by minimality, and Q(p) Q(q) - Q(p,q)^2 = a c - b^2        *)
(*     (determinant 1), hence a c - b^2 >= mu^2 - mu^2 / 4                   *)
(*     (BEAL_MORDELL_REDUCTION_GRAM).                                        *)
(*                                                                           *)
(* How BEAL_MORDELL_SHORT follows: cast the cubic to the reals;              *)
(* BEAL_MORDELL_REAL_ROOT gives a real vector r with F(r) = 0 and H(r) > 0;  *)
(* apply BEAL_MORDELL_HERMITE to the Julia form                              *)
(*     Q(p) = h(r,p)^2 + |z| det(r,p)^2,                                     *)
(* whose coefficients are  (A r1 + B r2)^2 + |z| r2^2,                       *)
(* (A r1 + B r2)(B r1 + C r2) - |z| r1 r2,  (B r1 + C r2)^2 + |z| r1^2  and  *)
(* whose determinant is |z| H(r)^2 > 0 (BEAL_MORDELL_REDUCTION_JULIA);       *)
(* BEAL_MORDELL_SHORT_BOUNDS turns the bound on Q(p) into the two bounds on  *)
(* H(p) and F(p); cast back with BEAL_MORDELL_REAL_OF_INT                    *)
(* (BEAL_MORDELL_REDUCTION_SHORT_INT); finally fix the signs: replace p by   *)
(* -p to get F(p) >= 0 and then q by -q to get det(p,q)^3 G(p) >= 0.         *)
(* BEAL_MORDELL_REDUCE follows from BEAL_MORDELL_SHORT by a shear q + k p    *)
(* (BEAL_MORDELL_TRANS_SHEAR_B, _TRANS_SHEAR_C, _TRANS_A, _TRANS_DISC,       *)
(* _TRANS_G of Beal/beal_mordell_cubic.ml and BEAL_MORDELL_POS_B).           *)
(*                                                                           *)
(* Encoding. The five polynomial functions needed over the reals are         *)
(* separate constants beal_mordell_real_* on real tuples (the same formulas  *)
(* as in Beal/beal_mordell_cubic.ml), linked to the integer ones by          *)
(* BEAL_MORDELL_REAL_OF_INT. The cubic covariant G over the reals, which     *)
(* occurs only inside proofs, is the constant beal_mordell_reduction_gval;   *)
(* the real twins of BEAL_MORDELL_DOT_SQ, BEAL_MORDELL_BRACKET and           *)
(* BEAL_MORDELL_SYZYGY are BEAL_MORDELL_REDUCTION_REAL_DOT_SQ,               *)
(* _REAL_BRACKET, _REAL_SYZYGY. BEAL_MORDELL_REDUCTION_SHORT_INT is stated   *)
(* for the integral cubic. The inequalities in the proofs of                 *)
(* BEAL_MORDELL_REAL_ROOT and BEAL_MORDELL_SHORT_BOUNDS are the abstract     *)
(* lemmas BEAL_MORDELL_REDUCTION_POS_LEMMA and                               *)
(* BEAL_MORDELL_REDUCTION_SHORT_LEMMA.                                       *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml.        *)
(* Used in Beal/beal_mordell_descent.ml (BEAL_MORDELL_REDUCE only).          *)
(* Priority: num; real and integer quantities are annotated.                 *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The Hermite bound for real binary quadratic forms (see the header for the *)
(* direct proof).                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_REDUCTION_CAST_EQ_0 = prove
 (`!x:int. real_of_int x = &0 <=> x = &0`,
  REWRITE_TAC[int_eq; int_of_num_th]);;

(* Step 1: the integer vectors with Q <= a lie in a box.                     *)

let BEAL_MORDELL_REDUCTION_BOX = prove
 (`!a b c:real.
        &0 < a /\ &0 < a * c - b pow 2
        ==> ?n. !x y:int.
                a * real_of_int x pow 2 +
                &2 * b * real_of_int x * real_of_int y +
                c * real_of_int y pow 2 <= a
                ==> (-- &n <= x /\ x <= &n) /\ (-- &n <= y /\ y <= &n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `a * c - b pow 2` REAL_ARCH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a pow 2 + a * c`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0`; `c:real`; `a:real`] REAL_LT_LMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `b:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int x pow 2 < &n /\ real_of_int y pow 2 < &n`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`real_of_int x pow 2`; `&n`; `a * c - b pow 2`]
        REAL_LT_LMUL_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`c:real`;
        `a * real_of_int x pow 2 +
         &2 * b * real_of_int x * real_of_int y +
         c * real_of_int y pow 2`; `a:real`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(SPEC `b * real_of_int x + c * real_of_int y` REAL_LE_POW_2) THEN
      ASM_SMT_TAC[REAL_LE_POW_2];
      MP_TAC(SPECL [`real_of_int y pow 2`; `&n`; `a * c - b pow 2`]
        REAL_LT_LMUL_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`a:real`;
        `a * real_of_int x pow 2 +
         &2 * b * real_of_int x * real_of_int y +
         c * real_of_int y pow 2`; `a:real`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MP_TAC(SPEC `a * real_of_int x + b * real_of_int y` REAL_LE_POW_2) THEN
      ASM_SMT_TAC[REAL_LT_MUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_ABS_LE_POW_2]);;

(* Step 2: a nonzero integer vector where Q is least.                        *)

let BEAL_MORDELL_REDUCTION_MIN = prove
 (`!a b c:real.
        &0 < a /\ &0 < a * c - b pow 2
        ==> ?p1 p2:int.
                ~(p1 = &0 /\ p2 = &0) /\
                !x y:int.
                    ~(x = &0 /\ y = &0)
                    ==> a * real_of_int p1 pow 2 +
                        &2 * b * real_of_int p1 * real_of_int p2 +
                        c * real_of_int p2 pow 2
                        <= a * real_of_int x pow 2 +
                           &2 * b * real_of_int x * real_of_int y +
                           c * real_of_int y pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_REDUCTION_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(ISPEC
   `IMAGE (\p:int#int. a * real_of_int(FST p) pow 2 +
                       &2 * b * real_of_int(FST p) * real_of_int(SND p) +
                       c * real_of_int(SND p) pow 2)
          {p | ~(FST p = &0 /\ SND p = &0) /\
               a * real_of_int(FST p) pow 2 +
               &2 * b * real_of_int(FST p) * real_of_int(SND p) +
               c * real_of_int(SND p) pow 2 <= a}`
   INF_FINITE_LEMMA) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x:int | -- &n <= x /\ x <= &n} CROSS
                  {y:int | -- &n <= y /\ y <= &n}` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
      ASM_SMT_TAC[IN_CROSS];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `(&1:int,&0:int)` THEN
      REWRITE_TAC[IN_ELIM_THM; int_of_num_th] THEN
      CONJ_TAC THENL [INT_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; EXISTS_PAIR_THM;
    FORALL_PAIR_THM; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_REDUCTION_POSDEF = prove
 (`!a b c x y:real.
        &0 < a /\ &0 < a * c - b pow 2 /\ ~(x = &0 /\ y = &0)
        ==> &0 < a * x pow 2 + &2 * b * x * y + c * y pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a * x pow 2 + &2 * b * x * y + c * y pow 2`; `a:real`]
    REAL_LT_LMUL_EQ) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `y = &0` THENL
   [UNDISCH_TAC `~(x = &0 /\ y = &0)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC `a * x:real` REAL_LT_POW_2) THEN
    ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`a * c - b pow 2`; `y pow 2`] REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[REAL_LT_POW_2] THEN
    MP_TAC(SPEC `(a:real) * x + b * y` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

(* Step 3: a minimal vector is primitive, hence the first vector of a basis. *)

let BEAL_MORDELL_REDUCTION_BEZOUT = prove
 (`!a b c:real. !p1 p2:int.
        &0 < a /\ &0 < a * c - b pow 2 /\ ~(p1 = &0 /\ p2 = &0) /\
        (!x y:int.
            ~(x = &0 /\ y = &0)
            ==> a * real_of_int p1 pow 2 +
                &2 * b * real_of_int p1 * real_of_int p2 +
                c * real_of_int p2 pow 2
                <= a * real_of_int x pow 2 +
                   &2 * b * real_of_int x * real_of_int y +
                   c * real_of_int y pow 2)
        ==> ?q1 q2:int. p1 * q2 - p2 * q1 = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p1:int`; `p2:int`] INT_GCD_EXISTS) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `v:int`)
     (X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` (ASSUME_TAC o SYM)))))) THEN
  SUBGOAL_THEN `(d:int) pow 2 = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(d:int = &0) /\ ~(u:int = &0 /\ v:int = &0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:int`; `v:int`]) THEN
    ASM_REWRITE_TAC[int_mul_th] THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `real_of_int u`;
                  `real_of_int v`] BEAL_MORDELL_REDUCTION_POSDEF) THEN
    ASM_REWRITE_TAC[BEAL_MORDELL_REDUCTION_CAST_EQ_0] THEN
    SUBGOAL_THEN
     `a * (real_of_int d * real_of_int u) pow 2 +
      &2 * b * (real_of_int d * real_of_int u) *
               (real_of_int d * real_of_int v) +
      c * (real_of_int d * real_of_int v) pow 2 =
      real_of_int d pow 2 *
      (a * real_of_int u pow 2 + &2 * b * real_of_int u * real_of_int v +
       c * real_of_int v pow 2)`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    SPEC_TAC(`a * real_of_int u pow 2 +
              &2 * b * real_of_int u * real_of_int v +
              c * real_of_int v pow 2`,`nu:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`real_of_int d pow 2`; `&1`; `nu:real`] REAL_LE_RMUL_EQ) THEN
    ASM_SMT_TAC[INT_ABS_LE_POW_2];
    MAP_EVERY EXISTS_TAC [`--(d * y):int`; `d * x:int`] THEN
    UNDISCH_TAC `(d:int) pow 2 = &1` THEN
    UNDISCH_TAC `p1 * x + p2 * y:int = d` THEN CONV_TAC INT_RING]);;

(* Step 4: rounding to the nearest multiple of mu.                           *)

let BEAL_MORDELL_REDUCTION_ROUND = prove
 (`!mu beta:real.
        &0 < mu ==> ?k:int. &2 * abs(beta + real_of_int k * mu) <= mu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beta / mu + &1 / &2` FLOOR) THEN
  ABBREV_TAC `n = floor(beta / mu + &1 / &2)` THEN
  POP_ASSUM(K ALL_TAC) THEN
  SUBGOAL_THEN `beta = (beta / mu) * mu` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SPEC_TAC(`beta / mu`,`t:real`) THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2 int_tybij] THEN STRIP_TAC THEN
  EXISTS_TAC `--(int_of_real n)` THEN ASM_SIMP_TAC[int_neg_th;
    REAL_ARITH `t * mu + --n * mu = (t - n) * mu`; REAL_ABS_MUL;
    REAL_ARITH `&0 < mu ==> abs mu = mu`] THEN
  MP_TAC(SPECL [`&2 * abs(t - n)`; `&1`; `mu:real`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_MUL_LID]);;

(* Step 5: the inequality, over the reals.                                   *)

let BEAL_MORDELL_REDUCTION_GRAM = prove
 (`!a b c x1 x2 y1 y2 k mu:real.
        a * x1 pow 2 + &2 * b * x1 * x2 + c * x2 pow 2 = mu /\
        x1 * y2 - x2 * y1 = &1 /\
        &0 < mu /\
        &2 * abs((a * x1 * y1 + b * (x1 * y2 + x2 * y1) + c * x2 * y2) +
                 k * mu) <= mu /\
        mu <= a * (y1 + k * x1) pow 2 +
              &2 * b * (y1 + k * x1) * (y2 + k * x2) +
              c * (y2 + k * x2) pow 2
        ==> &3 * mu pow 2 <= &4 * (a * c - b pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mu * (a * (y1 + k * x1) pow 2 +
          &2 * b * (y1 + k * x1) * (y2 + k * x2) +
          c * (y2 + k * x2) pow 2) -
    ((a * x1 * y1 + b * (x1 * y2 + x2 * y1) + c * x2 * y2) + k * mu) pow 2 =
    a * c - b pow 2`
  MP_TAC THENL
   [UNDISCH_TAC `x1 * y2 - x2 * y1 = &1` THEN
    UNDISCH_TAC `a * x1 pow 2 + &2 * b * x1 * x2 + c * x2 pow 2 = mu` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`mu:real`; `mu:real`;
    `a * (y1 + k * x1) pow 2 +
     &2 * b * (y1 + k * x1) * (y2 + k * x2) +
     c * (y2 + k * x2) pow 2`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL
   [`&2 * ((a * x1 * y1 + b * (x1 * y2 + x2 * y1) + c * x2 * y2) + k * mu)`;
    `mu:real`] REAL_LE_SQUARE_ABS) THEN
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_HERMITE = prove
 (`!a b c:real.
        &0 < a /\ &0 < a * c - b pow 2
        ==> ?p1 p2 q1 q2:int.
                p1 * q2 - p2 * q1 = &1 /\
                &3 * (a * real_of_int p1 pow 2 +
                      &2 * b * real_of_int p1 * real_of_int p2 +
                      c * real_of_int p2 pow 2) pow 2
                <= &4 * (a * c - b pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_REDUCTION_MIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:int` (X_CHOOSE_THEN `p2:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_REDUCTION_BEZOUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:int` (X_CHOOSE_TAC `q2:int`)) THEN
  ABBREV_TAC
   `mu = a * real_of_int p1 pow 2 +
         &2 * b * real_of_int p1 * real_of_int p2 +
         c * real_of_int p2 pow 2` THEN
  SUBGOAL_THEN `&0 < mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC BEAL_MORDELL_REDUCTION_POSDEF THEN
    ASM_REWRITE_TAC[BEAL_MORDELL_REDUCTION_CAST_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`mu:real`;
    `a * real_of_int p1 * real_of_int q1 +
     b * (real_of_int p1 * real_of_int q2 + real_of_int p2 * real_of_int q1) +
     c * real_of_int p2 * real_of_int q2`] BEAL_MORDELL_REDUCTION_ROUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  MAP_EVERY EXISTS_TAC
   [`p1:int`; `p2:int`; `q1 + k * p1:int`; `q2 + k * p2:int`] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `p1 * q2 - p2 * q1:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MORDELL_REDUCTION_GRAM THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int p1`; `real_of_int p2`; `real_of_int q1`; `real_of_int q2`;
    `real_of_int k`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `p1 * q2 - p2 * q1:int = &1` THEN
    REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q1 + k * p1:int`; `q2 + k * p2:int`]) THEN
  REWRITE_TAC[int_add_th; int_mul_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `p1 * q2 - p2 * q1:int = &1` THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The cubic over the reals: the same formulas as in                         *)
(* Beal/beal_mordell_cubic.ml.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_mordell_real_valid = new_definition
 `beal_mordell_real_valid (a:real,b:real,c:real,d:real,B:real) <=>
        &2 * B = b * c - a * d`;;

let beal_mordell_real_det = new_definition
 `beal_mordell_real_det (p1:real,p2:real) (q1:real,q2:real) =
        p1 * q2 - p2 * q1`;;

let beal_mordell_real_fval = new_definition
 `beal_mordell_real_fval (a:real,b:real,c:real,d:real,B:real)
                         (x:real,y:real) =
        a * x pow 3 + &3 * b * x pow 2 * y + &3 * c * x * y pow 2 +
        d * y pow 3`;;

let beal_mordell_real_disc = new_definition
 `beal_mordell_real_disc (a:real,b:real,c:real,d:real,B:real) =
        B pow 2 - (b pow 2 - a * c) * (c pow 2 - b * d)`;;

let beal_mordell_real_hdot = new_definition
 `beal_mordell_real_hdot (a:real,b:real,c:real,d:real,B:real)
                         (p1:real,p2:real) (q1:real,q2:real) =
        (b pow 2 - a * c) * p1 * q1 + B * (p1 * q2 + p2 * q1) +
        (c pow 2 - b * d) * p2 * q2`;;

let BEAL_MORDELL_REAL_OF_INT = prove
 (`!a b c d B x y u v.
        (beal_mordell_valid (a,b,c,d,B) <=>
         beal_mordell_real_valid
           (real_of_int a,real_of_int b,real_of_int c,real_of_int d,
            real_of_int B)) /\
        real_of_int(beal_mordell_det (x,y) (u,v)) =
        beal_mordell_real_det (real_of_int x,real_of_int y)
                              (real_of_int u,real_of_int v) /\
        real_of_int(beal_mordell_fval (a,b,c,d,B) (x,y)) =
        beal_mordell_real_fval
           (real_of_int a,real_of_int b,real_of_int c,real_of_int d,
            real_of_int B) (real_of_int x,real_of_int y) /\
        real_of_int(beal_mordell_disc (a,b,c,d,B)) =
        beal_mordell_real_disc
           (real_of_int a,real_of_int b,real_of_int c,real_of_int d,
            real_of_int B) /\
        real_of_int(beal_mordell_hdot (a,b,c,d,B) (x,y) (u,v)) =
        beal_mordell_real_hdot
           (real_of_int a,real_of_int b,real_of_int c,real_of_int d,
            real_of_int B) (real_of_int x,real_of_int y)
           (real_of_int u,real_of_int v)`,
  REWRITE_TAC[beal_mordell_valid; beal_mordell_det; beal_mordell_fval;
    beal_mordell_disc; beal_mordell_hdot; beal_mordell_hess_a;
    beal_mordell_hess_c; beal_mordell_real_valid; beal_mordell_real_det;
    beal_mordell_real_fval; beal_mordell_real_disc; beal_mordell_real_hdot;
    int_eq; int_add_th; int_sub_th; int_mul_th; int_pow_th; int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* The cubic covariant over the reals and the real twins of the identities   *)
(* BEAL_MORDELL_DOT_SQ, BEAL_MORDELL_BRACKET and BEAL_MORDELL_SYZYGY.        *)
(* ------------------------------------------------------------------------- *)

let beal_mordell_reduction_gval = new_definition
 `beal_mordell_reduction_gval (a:real,b:real,c:real,d:real,B:real)
                              (x:real,y:real) =
        beal_mordell_real_hdot (a,b,c,d,B)
          (b * x pow 2 + &2 * c * x * y + d * y pow 2,
           --(a * x pow 2 + &2 * b * x * y + c * y pow 2)) (x,y)`;;

let BEAL_MORDELL_REDUCTION_REAL_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[beal_mordell_reduction_gval] THEN
  REWRITE_TAC[beal_mordell_real_hdot; beal_mordell_real_disc;
              beal_mordell_real_det; beal_mordell_real_fval;
              beal_mordell_real_valid] THEN
  CONV_TAC REAL_RING;;

let BEAL_MORDELL_REDUCTION_REAL_DOT_SQ = prove
 (`!f p q.
        beal_mordell_real_hdot f p q pow 2 =
        beal_mordell_real_hdot f p p * beal_mordell_real_hdot f q q +
        beal_mordell_real_disc f * beal_mordell_real_det p q pow 2`,
  BEAL_MORDELL_REDUCTION_REAL_TAC);;

let BEAL_MORDELL_REDUCTION_REAL_BRACKET = prove
 (`!f p q.
        beal_mordell_real_valid f
        ==> beal_mordell_real_fval f q * beal_mordell_reduction_gval f p -
            beal_mordell_real_fval f p * beal_mordell_reduction_gval f q =
            beal_mordell_real_det p q *
            (&3 * beal_mordell_real_hdot f p p * beal_mordell_real_hdot f q q +
             &4 * beal_mordell_real_disc f * beal_mordell_real_det p q pow 2)`,
  BEAL_MORDELL_REDUCTION_REAL_TAC);;

let BEAL_MORDELL_REDUCTION_REAL_SYZYGY = prove
 (`!f p.
        beal_mordell_real_valid f
        ==> beal_mordell_reduction_gval f p pow 2 =
            beal_mordell_real_hdot f p p pow 3 +
            beal_mordell_real_disc f * beal_mordell_real_fval f p pow 2`,
  BEAL_MORDELL_REDUCTION_REAL_TAC);;

(* The end of the proof of BEAL_MORDELL_REAL_ROOT: at a zero r of the cubic  *)
(* the syzygy reads G(r)^2 = H(r)^3 and the bracket with a vector q of       *)
(* det(r,q) = 1 reads F(q) G(r) = 3 H(r) H(q) + 4 z.                         *)

let BEAL_MORDELL_REDUCTION_POS_LEMMA = prove
 (`!g h fq hq z:real.
        g pow 2 = h pow 3 /\ fq * g = &3 * h * hq + &4 * z /\ ~(z = &0)
        ==> &0 < h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(g = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(z = &0)` THEN
    UNDISCH_TAC `fq * g = &3 * h * hq + &4 * z` THEN
    UNDISCH_TAC `g pow 2 = h pow 3` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--h:real`; `h pow 2`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LT_POW_2]);;

(* A real cubic of nonzero discriminant vanishes at a real vector where the  *)
(* Hessian is positive. (Intermediate value theorem on x |-> F(x,1 - x^2),   *)
(* odd under x |-> -x; then the syzygy and the bracket with the vector       *)
(* (-1,x).)                                                                  *)

let BEAL_MORDELL_REAL_ROOT = prove
 (`!f. beal_mordell_real_valid f /\ ~(beal_mordell_real_disc f = &0)
       ==> ?r. beal_mordell_real_fval f r = &0 /\
               &0 < beal_mordell_real_hdot f r r`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `d:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?x. beal_mordell_real_fval (a,b,c,d,B) (x,&1 - x pow 2) = &0`
  (X_CHOOSE_TAC `x:real`) THENL
   [REWRITE_TAC[beal_mordell_real_fval] THEN
    DISJ_CASES_TAC(REAL_ARITH `&0 <= a \/ a <= &0`) THENL
     [MP_TAC(ISPECL
       [`\x. a * x pow 3 + &3 * b * x pow 2 * (&1 - x pow 2) +
             &3 * c * x * (&1 - x pow 2) pow 2 + d * (&1 - x pow 2) pow 3`;
        `-- &1`; `&1`; `&0`] REAL_IVT_INCREASING);
      MP_TAC(ISPECL
       [`\x. a * x pow 3 + &3 * b * x pow 2 * (&1 - x pow 2) +
             &3 * c * x * (&1 - x pow 2) pow 2 + d * (&1 - x pow 2) pow 3`;
        `-- &1`; `&1`; `&0`] REAL_IVT_DECREASING)] THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ALL_TAC; MESON_TAC[]]) THEN
    (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
    REPEAT(FIRST
     [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
      MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
      MATCH_MP_TAC REAL_CONTINUOUS_ON_POW]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:real`; `&1 - x pow 2`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_MORDELL_REDUCTION_POS_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`beal_mordell_reduction_gval (a,b,c,d,B) (x,&1 - x pow 2)`;
    `beal_mordell_real_fval (a,b,c,d,B) (-- &1,x)`;
    `beal_mordell_real_hdot (a,b,c,d,B) (-- &1,x) (-- &1,x)`;
    `beal_mordell_real_disc (a,b,c,d,B)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_REDUCTION_REAL_SYZYGY];
    MP_TAC(SPECL [`(a,b,c,d,B):real#real#real#real#real`;
                  `(x,&1 - x pow 2):real#real`; `(-- &1,x):real#real`]
      BEAL_MORDELL_REDUCTION_REAL_BRACKET) THEN
    ASM_REWRITE_TAC[beal_mordell_real_det;
      REAL_ARITH `x * x - (&1 - x pow 2) * -- &1 = &1`] THEN
    REAL_ARITH_TAC]);;

(* The inequalities of the proof of BEAL_MORDELL_SHORT_BOUNDS, for real      *)
(* numbers: z the discriminant, e = det(r,p), w = h(r,p), hr = H(r),         *)
(* hp = H(p), fp = F(p), gr = G(r). With u = w^2 and v = z e^2:              *)
(*   (H(r) H(p))^2 = (u - v)^2 <= (u + |v|)^2,                               *)
(*   |z| F(p)^2 H(r)^3 = |v| (3 u + v)^2 <= |v| (3 u + |v|)^2                *)
(*                     <= 2 (u + |v|)^3    (as (u - |v|)^2 (2 u + |v|) >= 0) *)
(* and then 27 (|z| F(p)^2 H(r)^3)^2 <= 108 (u + |v|)^6 <= 256 |z|^3 H(r)^6. *)

let BEAL_MORDELL_REDUCTION_SHORT_LEMMA = prove
 (`!z e w hr hp fp gr:real.
        ~(z = &0) /\ &0 < hr /\
        gr pow 2 = hr pow 3 /\
        fp * gr = e * (&3 * hr * hp + &4 * z * e pow 2) /\
        w pow 2 = hr * hp + z * e pow 2 /\
        &3 * (w pow 2 + abs z * e pow 2) pow 2 <= &4 * abs z * hr pow 2
        ==> &3 * hp pow 2 <= &4 * abs z /\ &27 * fp pow 4 <= &256 * abs z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs z` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(z * e pow 2) = abs z * e pow 2` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_POW2_ABS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs z * fp pow 2 * hr pow 3 =
    (abs z * e pow 2) * (&3 * w pow 2 + z * e pow 2) pow 2`
  MP_TAC THENL
   [UNDISCH_TAC `w pow 2 = hr * hp + z * e pow 2` THEN
    UNDISCH_TAC `fp * gr = e * (&3 * hr * hp + &4 * z * e pow 2)` THEN
    UNDISCH_TAC `gr pow 2 = hr pow 3` THEN
    SPEC_TAC(`abs z`,`az:real`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `hr * hp = w pow 2 - z * e pow 2` MP_TAC THENL
   [UNDISCH_TAC `w pow 2 = hr * hp + z * e pow 2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `&3 * (w pow 2 + abs z * e pow 2) pow 2 <= &4 * abs z * hr pow 2` THEN
  MP_TAC(SPECL [`abs z`; `e pow 2`] REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_ABS_POS; REAL_LE_POW_2] THEN
  MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
  UNDISCH_TAC `&0 < hr` THEN
  SPEC_TAC(`abs z * e pow 2`,`av:real`) THEN
  SPEC_TAC(`z * e pow 2`,`v:real`) THEN
  SPEC_TAC(`w pow 2`,`u:real`) THEN
  SPEC_TAC(`abs z`,`az:real`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`&3 * hp pow 2`; `&4 * az`; `hr pow 2`] REAL_LE_RMUL_EQ) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`u - v:real`; `u + av:real`] REAL_LE_SQUARE_ABS) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `hr * hp:real = u - v` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&3 * (u + av) pow 2 <= &4 * az * hr pow 2` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&27 * fp pow 4`; `&256 * az`; `az pow 2 * hr pow 6`]
    REAL_LE_RMUL_EQ) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `az * fp pow 2 * hr pow 3 <= &2 * (u + av) pow 3` ASSUME_TAC
  THENL
   [ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `av * (&3 * u + av) pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_SQUARE_ABS];
      MP_TAC(SPECL [`(u - av) pow 2`; `&2 * u + av`] REAL_LE_MUL) THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `az * fp pow 2 * hr pow 3`; `&2 * (u + av) pow 3`]
    REAL_POW_LE2) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`3`; `&3 * (u + av) pow 2`; `&4 * az * hr pow 2`]
    REAL_POW_LE2) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

(* A vector that is short for the Julia form of a real root r has small      *)
(* Hessian value and small cubic value.                                      *)

let BEAL_MORDELL_SHORT_BOUNDS = prove
 (`!f r p.
        beal_mordell_real_valid f /\ ~(beal_mordell_real_disc f = &0) /\
        beal_mordell_real_fval f r = &0 /\
        &0 < beal_mordell_real_hdot f r r /\
        &3 * (beal_mordell_real_hdot f r p pow 2 +
              abs(beal_mordell_real_disc f) *
              beal_mordell_real_det r p pow 2) pow 2
        <= &4 * abs(beal_mordell_real_disc f) *
           beal_mordell_real_hdot f r r pow 2
        ==> &3 * beal_mordell_real_hdot f p p pow 2
            <= &4 * abs(beal_mordell_real_disc f) /\
            &27 * beal_mordell_real_fval f p pow 4
            <= &256 * abs(beal_mordell_real_disc f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_MORDELL_REDUCTION_SHORT_LEMMA THEN
  ASM_SMT_TAC[BEAL_MORDELL_REDUCTION_REAL_SYZYGY;
    BEAL_MORDELL_REDUCTION_REAL_BRACKET; BEAL_MORDELL_REDUCTION_REAL_DOT_SQ]);;

(* ------------------------------------------------------------------------- *)
(* The Hermite bound applied to the Julia form h(r,p)^2 + |z| det(r,p)^2     *)
(* (ha, hb, hc stand for the Hessian coefficients A, B, C and az for |z|).   *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_REDUCTION_POS_A = prove
 (`!a b c:real. &0 <= a /\ &0 < a * c - b pow 2 ==> &0 < a`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let BEAL_MORDELL_REDUCTION_JULIA = prove
 (`!ha hb hc az r1 r2:real.
        &0 < az /\ &0 < ha * r1 * r1 + hb * (r1 * r2 + r2 * r1) + hc * r2 * r2
        ==> ?p1 p2 q1 q2:int.
                p1 * q2 - p2 * q1 = &1 /\
                &3 * ((ha * r1 * real_of_int p1 +
                       hb * (r1 * real_of_int p2 + r2 * real_of_int p1) +
                       hc * r2 * real_of_int p2) pow 2 +
                      az * (r1 * real_of_int p2 - r2 * real_of_int p1) pow 2)
                     pow 2
                <= &4 * az *
                   (ha * r1 * r1 + hb * (r1 * r2 + r2 * r1) + hc * r2 * r2)
                   pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`(ha * r1 + hb * r2) pow 2 + az * r2 pow 2`;
    `((ha:real) * r1 + hb * r2) * (hb * r1 + hc * r2) - az * r1 * r2`;
    `(hb * r1 + hc * r2) pow 2 + az * r1 pow 2`] BEAL_MORDELL_HERMITE) THEN
  REWRITE_TAC[REAL_ARITH
   `((ha * r1 + hb * r2) pow 2 + az * r2 pow 2) *
    ((hb * r1 + hc * r2) pow 2 + az * r1 pow 2) -
    ((ha * r1 + hb * r2) * (hb * r1 + hc * r2) - az * r1 * r2) pow 2 =
    az * (ha * r1 * r1 + hb * (r1 * r2 + r2 * r1) + hc * r2 * r2) pow 2`;
   REAL_ARITH
   `((ha * r1 + hb * r2) pow 2 + az * r2 pow 2) * x pow 2 +
    &2 * ((ha * r1 + hb * r2) * (hb * r1 + hc * r2) - az * r1 * r2) * x * y +
    ((hb * r1 + hc * r2) pow 2 + az * r1 pow 2) * y pow 2 =
    (ha * r1 * x + hb * (r1 * y + r2 * x) + hc * r2 * y) pow 2 +
    az * (r1 * y - r2 * x) pow 2`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT];
    DISCH_TAC THEN MATCH_MP_TAC BEAL_MORDELL_REDUCTION_POS_A THEN
    MAP_EVERY EXISTS_TAC
     [`((ha:real) * r1 + hb * r2) * (hb * r1 + hc * r2) - az * r1 * r2`;
      `(hb * r1 + hc * r2) pow 2 + az * r1 pow 2`] THEN
    ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_MUL]]);;

(* A basis of determinant 1 whose first vector is short, for the integral    *)
(* cubic (the result cast back to the integers).                             *)

let BEAL_MORDELL_REDUCTION_SHORT_INT = prove
 (`!f. beal_mordell_valid f /\ ~(beal_mordell_disc f = &0)
       ==> ?p q. beal_mordell_det p q = &1 /\
                 &3 * beal_mordell_hval f p pow 2
                 <= &4 * abs(beal_mordell_disc f) /\
                 &27 * beal_mordell_fval f p pow 4
                 <= &256 * abs(beal_mordell_disc f)`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`] THEN
  REWRITE_TAC[beal_mordell_hval; int_le; int_eq; int_mul_th; int_pow_th;
    int_abs_th; int_of_num_th; BEAL_MORDELL_REAL_OF_INT] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC
   `(real_of_int a,real_of_int b,real_of_int c,real_of_int d,real_of_int B)`
   BEAL_MORDELL_REAL_ROOT) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (X_CHOOSE_THEN `r2:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL
   [`real_of_int b pow 2 - real_of_int a * real_of_int c`;
    `real_of_int B`;
    `real_of_int c pow 2 - real_of_int b * real_of_int d`;
    `abs(beal_mordell_real_disc
          (real_of_int a,real_of_int b,real_of_int c,real_of_int d,
           real_of_int B))`;
    `r1:real`; `r2:real`] BEAL_MORDELL_REDUCTION_JULIA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_mordell_real_hdot];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[beal_mordell_real_det; int_eq; int_sub_th; int_mul_th;
                int_of_num_th];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MORDELL_SHORT_BOUNDS THEN
  EXISTS_TAC `(r1,r2):real#real` THEN ASM_SIMP_TAC[beal_mordell_real_hdot;
    beal_mordell_real_det]);;

(* The signs.                                                                *)

let BEAL_MORDELL_REDUCTION_SIGN = prove
 (`!x:int. ?k. k pow 2 = &1 /\ &0 <= k * x`,
  GEN_TAC THEN DISJ_CASES_TAC(INT_ARITH `&0 <= x \/ &0 <= -- &1 * x:int`) THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `-- &1:int`] THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN CONV_TAC INT_REDUCE_CONV);;

let BEAL_MORDELL_REDUCTION_SCALE = prove
 (`!f p1 p2 q1 q2 i j.
        i pow 2 = &1 /\ j pow 2 = &1
        ==> beal_mordell_fval f (i * p1,i * p2) =
            i * beal_mordell_fval f (p1,p2) /\
            beal_mordell_hval f (i * p1,i * p2) =
            beal_mordell_hval f (p1,p2) /\
            beal_mordell_det (i * p1,i * p2) (i * j * q1,i * j * q2) =
            j * beal_mordell_det (p1,p2) (q1,q2)`,
  BEAL_MORDELL_CUBIC_TAC);;

(* A basis of determinant +-1 whose first vector is short, with the signs    *)
(* of F(p) and of det^3 G(p) fixed.                                          *)

let BEAL_MORDELL_SHORT = prove
 (`!f. beal_mordell_valid f /\ ~(beal_mordell_disc f = &0)
       ==> ?p q. beal_mordell_det p q pow 2 = &1 /\
                 &0 <= beal_mordell_fval f p /\
                 &0 <= beal_mordell_det p q pow 3 * beal_mordell_gval f p /\
                 &3 * beal_mordell_hval f p pow 2
                 <= &4 * abs(beal_mordell_disc f) /\
                 &27 * beal_mordell_fval f p pow 4
                 <= &256 * abs(beal_mordell_disc f)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_MORDELL_REDUCTION_SHORT_INT) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `p2:int`; `q1:int`; `q2:int`] THEN
  STRIP_TAC THEN
  X_CHOOSE_THEN `i:int` STRIP_ASSUME_TAC
   (SPEC `beal_mordell_fval f (p1,p2)` BEAL_MORDELL_REDUCTION_SIGN) THEN
  X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC
   (SPEC `beal_mordell_gval f (i * p1,i * p2)`
     BEAL_MORDELL_REDUCTION_SIGN) THEN
  MAP_EVERY EXISTS_TAC
   [`i * p1:int`; `i * p2:int`; `i * j * q1:int`; `i * j * q2:int`] THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_REDUCTION_SCALE) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[INT_ARITH `(j:int) pow 3 = j pow 2 * j`;
                  INT_ARITH `(i * x:int) pow 4 = (i pow 2) pow 2 * x pow 4`;
                  INT_MUL_LID] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_MUL_LID]);;

let BEAL_MORDELL_POS_B = prove
 (`!a b c d B.
        beal_mordell_valid (a,b,c,d,B) /\
        ~(beal_mordell_disc (a,b,c,d,B) = &0) /\
        a = &0 /\ &0 <= beal_mordell_g (a,b,c,d,B)
        ==> &0 < b`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a:int = &0` THEN
  ASM_REWRITE_TAC[beal_mordell_valid; beal_mordell_disc; beal_mordell_g;
    beal_mordell_hess_a; beal_mordell_hess_c; INT_MUL_LZERO;
    INT_SUB_RZERO] THEN STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `&0 <= b /\ ~(b = &0) ==> &0 < b:int`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`3`; `&0:int`; `b:int`] INT_POW_LE2_ODD_EQ) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* Division with remainder.                                                  *)

let BEAL_MORDELL_REDUCTION_REM = prove
 (`!x y:int. &0 < y ==> ?k. &0 <= x + k * y /\ x + k * y < y`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `--(x div y):int` THEN
  ASM_SMT_TAC[]);;

(* The definition of normal for a cubic that is not written as a tuple.      *)

let BEAL_MORDELL_REDUCTION_NORMAL_ALT = prove
 (`!f. beal_mordell_normal f <=>
       &0 <= beal_mordell_g f /\
       &3 * beal_mordell_hess_a f pow 2 <= &4 * abs(beal_mordell_disc f) /\
       &27 * FST f pow 4 <= &256 * abs(beal_mordell_disc f) /\
       (&0 <= FST(SND f) /\ FST(SND f) < FST f \/
        FST f = &0 /\ &0 <= FST(SND(SND f)) /\
        FST(SND(SND f)) < &2 * FST(SND f))`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_mordell_normal]);;

let BEAL_MORDELL_REDUCTION_DET_SHEAR = prove
 (`!p q k.
        beal_mordell_det p (beal_mordell_combo p q (k,&1)) =
        beal_mordell_det p q`,
  BEAL_MORDELL_CUBIC_TAC);;

(* A shear q + k p of a short basis that satisfies the shear condition gives *)
(* a normal cubic.                                                           *)

let BEAL_MORDELL_REDUCTION_SHEAR = prove
 (`!f p q k.
        beal_mordell_valid f /\
        beal_mordell_det p q pow 2 = &1 /\
        &0 <= beal_mordell_det p q pow 3 * beal_mordell_gval f p /\
        &3 * beal_mordell_hval f p pow 2 <= &4 * abs(beal_mordell_disc f) /\
        &27 * beal_mordell_fval f p pow 4
        <= &256 * abs(beal_mordell_disc f) /\
        (&0 <= beal_mordell_det (beal_mordell_adj f p) q +
               k * beal_mordell_fval f p /\
         beal_mordell_det (beal_mordell_adj f p) q +
         k * beal_mordell_fval f p < beal_mordell_fval f p \/
         beal_mordell_fval f p = &0 /\
         &0 <= beal_mordell_det (beal_mordell_adj f q) p +
               k * (&2 * beal_mordell_det (beal_mordell_adj f p) q) +
               k pow 2 * beal_mordell_fval f p /\
         beal_mordell_det (beal_mordell_adj f q) p +
         k * (&2 * beal_mordell_det (beal_mordell_adj f p) q) +
         k pow 2 * beal_mordell_fval f p
         < &2 * (beal_mordell_det (beal_mordell_adj f p) q +
                 k * beal_mordell_fval f p))
        ==> beal_mordell_det p (beal_mordell_combo p q (k,&1)) pow 2 = &1 /\
            beal_mordell_normal
              (beal_mordell_trans f p (beal_mordell_combo p q (k,&1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_MORDELL_REDUCTION_NORMAL_ALT; BEAL_MORDELL_TRANS_G;
    BEAL_MORDELL_TRANS_A; BEAL_MORDELL_TRANS_DISC; beal_mordell_trans;
    BEAL_MORDELL_REDUCTION_DET_SHEAR; BEAL_MORDELL_TRANS_SHEAR_B;
    BEAL_MORDELL_TRANS_SHEAR_C; INT_POW_ONE; INT_MUL_LID]);;

let BEAL_MORDELL_REDUCE = prove
 (`!f. beal_mordell_valid f /\ ~(beal_mordell_disc f = &0)
       ==> ?p q. beal_mordell_det p q pow 2 = &1 /\
                 beal_mordell_normal (beal_mordell_trans f p q)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MORDELL_SHORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int#int` (X_CHOOSE_THEN `q:int#int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?k. &0 <= beal_mordell_det (beal_mordell_adj f p) q +
              k * beal_mordell_fval f p /\
        beal_mordell_det (beal_mordell_adj f p) q +
        k * beal_mordell_fval f p < beal_mordell_fval f p \/
        beal_mordell_fval f p = &0 /\
        &0 <= beal_mordell_det (beal_mordell_adj f q) p +
              k * (&2 * beal_mordell_det (beal_mordell_adj f p) q) +
              k pow 2 * beal_mordell_fval f p /\
        beal_mordell_det (beal_mordell_adj f q) p +
        k * (&2 * beal_mordell_det (beal_mordell_adj f p) q) +
        k pow 2 * beal_mordell_fval f p
        < &2 * (beal_mordell_det (beal_mordell_adj f p) q +
                k * beal_mordell_fval f p)`
  (X_CHOOSE_TAC `k:int`) THENL
   [ASM_CASES_TAC `beal_mordell_fval f p = &0` THENL
     [SUBGOAL_THEN `&0 < beal_mordell_det (beal_mordell_adj f p) q`
      ASSUME_TAC THENL
       [MATCH_MP_TAC BEAL_MORDELL_POS_B THEN
        MAP_EVERY EXISTS_TAC [`beal_mordell_fval f p`;
          `beal_mordell_det (beal_mordell_adj f q) p`; `beal_mordell_fval f q`;
          `beal_mordell_det p q pow 2 * beal_mordell_hdot f p q`] THEN
        ASM_SIMP_TAC[GSYM beal_mordell_trans; BEAL_MORDELL_TRANS_VALID;
          BEAL_MORDELL_TRANS_DISC; BEAL_MORDELL_TRANS_G; INT_POW_ONE;
          INT_MUL_LID];
        ALL_TAC] THEN
      MP_TAC(SPECL [`beal_mordell_det (beal_mordell_adj f q) p`;
                    `&2 * beal_mordell_det (beal_mordell_adj f p) q`]
        BEAL_MORDELL_REDUCTION_REM) THEN
      ASM_SMT_TAC[];
      MP_TAC(SPECL [`beal_mordell_det (beal_mordell_adj f p) q`;
                    `beal_mordell_fval f p`] BEAL_MORDELL_REDUCTION_REM) THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[BEAL_MORDELL_REDUCTION_SHEAR]]);;
