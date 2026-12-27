(* ========================================================================= *)
(* The finite Fourier transform of the cone class of Tunnell's ternary form  *)
(* modulo an odd prime.                                                      *)
(*                                                                           *)
(* Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 is the form of J. B. Tunnell, "A          *)
(* classical Diophantine problem and modular forms of weight 3/2", Invent.   *)
(* Math. 72 (1983), and B0(v,w) = Q0(v + w) - Q0(v) - Q0(w) its bilinear     *)
(* form (tunnell_q0 and tunnell_b0 of Congruent/tunnell.ml). Let p be an odd *)
(* prime. A cone vector is an integer vector v that is not 0 modulo p with   *)
(* p | Q0(v); the class cone_class p v w = +-1 of two cone vectors is the    *)
(* Legendre symbol of B0(v,w) if p does not divide B0(v,w), and of l if      *)
(* v = l w modulo p. The theorem of this file is the Fourier transform of    *)
(* the class on the cone modulo p with respect to B0: for a cone vector w    *)
(* and every integer vector u,                                               *)
(*                                                                           *)
(*   CONE_FOURIER                                                            *)
(*   the sum over the cone vectors v with coordinates in [0,p) of            *)
(*   cone_class p v w * exp(2 pi i B0(u,v) / p)                              *)
(*     = G * p * cone_class p u w   if u is a cone vector,                   *)
(*     = 0                          if not,                                  *)
(*                                                                           *)
(* where G is the quadratic Gauss sum, the sum over a in [0,p) of            *)
(* (a/p) exp(2 pi i a / p).                                                  *)
(*                                                                           *)
(* The proof goes through the sum of Legendre symbols                        *)
(*                                                                           *)
(*   cone_legendre_sum p w u = the sum over the same v of                    *)
(*                             cone_class p v w * (B0(u,v)/p).               *)
(*                                                                           *)
(* - For m prime to p the map v -> m v permutes the cone vectors modulo p    *)
(*   and multiplies the class by (m/p). Summing over m, with the relation    *)
(*   sum over a of (a/p) exp(2 pi i a t / p) = (t/p) G for the Gauss sum     *)
(*   (CFR_GAUSS_TWIST; K. Ireland and M. Rosen, "A Classical Introduction    *)
(*   to Modern Number Theory", chapter 6), the Fourier transform times       *)
(*   p - 1 is G * cone_legendre_sum p w u (CFR_FOURIER_LEGENDRE).            *)
(* - If u is a cone vector, a term of cone_legendre_sum p w u is             *)
(*   cone_class p u w if p does not divide B0(u,v), by the transitivity of   *)
(*   the class, and 0 otherwise. There are p (p - 1) such v: on a line       *)
(*   a + s u, s modulo p, with p not dividing B0(u,a) exactly one vector is  *)
(*   a cone vector, and B0(u,a) is not 0 modulo p for p^2 (p - 1) vectors a  *)
(*   modulo p (CFR_LINEAR_COUNT, CFR_CONE_COUNT). So the sum is              *)
(*   p (p - 1) cone_class p u w (CFR_LEGENDRE_SUM_CONE).                     *)
(* - If u is not a cone vector the sum is 0 (CFR_LEGENDRE_SUM_ZERO). Two     *)
(*   cone vectors v, v' with p | B0(v,v') are proportional modulo p          *)
(*   (CFR_CONE_ORTHOGONAL). Hence the sum of cone_legendre_sum p w over a    *)
(*   line u + s v, s modulo p, in the direction of a cone vector v is        *)
(*   p (p - 1) cone_class p v w (B0(u,v)/p) (CFR_LEGENDRE_SUM_LINE), and the *)
(*   sum of the squares cone_legendre_sum p w u ^ 2 over all u modulo p is   *)
(*   p^2 (p - 1)^2 times the number of cone vectors modulo p. The cone       *)
(*   vectors u alone contribute as much, so the other squares are 0.         *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 48 theorems of this file are kept.  *)

needs "Congruent/tunnell.ml";;
needs "ANT/form_genus_gauss.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The Legendre symbol int_jacobi(a,&p) modulo a prime p: it is 0 exactly    *)
(* for the multiples of p, and its square is 1 otherwise. CFR_ODD_PRIME,     *)
(* CFR_COPRIME and CFR_JACOBI_EQ_0 are FGS_DIVIDES_MUL_2, FGS_COPRIME and    *)
(* FGS_JACOBI_EQ_0 of ANT/form_genus_gauss.ml.                               *)
(* ------------------------------------------------------------------------- *)

let CFR_ODD_PRIME = prove
 (`!p a:int. prime p /\ ~(p = 2) ==> (&p divides &2 * a <=> &p divides a)`,
  MATCH_ACCEPT_TAC FGS_DIVIDES_MUL_2);;

let CFR_COPRIME = prove
 (`!p m:int. prime p /\ ~(&p divides m) ==> coprime(m,&p)`,
  MATCH_ACCEPT_TAC FGS_COPRIME);;

let CFR_JACOBI_EQ_0 = prove
 (`!p a. prime p ==> (int_jacobi(a,&p) = &0 <=> &p divides a)`,
  MATCH_ACCEPT_TAC FGS_JACOBI_EQ_0);;

let CFR_JACOBI_POW_2 = prove
 (`!p a. prime p
         ==> int_jacobi(a,&p) pow 2 = if &p divides a then &0 else &1`,
  ASM_SMT_TAC[CFR_JACOBI_EQ_0; INT_JACOBI_CASES]);;

(* ------------------------------------------------------------------------- *)
(* For b prime to n the map s -> a + s b permutes the residues modulo n, so  *)
(* a sum of a function of period n over an arithmetic progression of n       *)
(* terms with difference b is its sum over 0, ..., n - 1. For a prime p and  *)
(* b prime to p: the sum of the Legendre symbols of a + s b over s modulo p  *)
(* is 0 (p odd), the sum of their squares is p - 1, and exactly one a + s b  *)
(* is divisible by p. The first three are FGS_ISUM_AFFINE, FGS_VSUM_AFFINE   *)
(* and FGS_JACOBI_SUM_AFFINE of ANT/form_genus_gauss.ml.                     *)
(* ------------------------------------------------------------------------- *)

let CFR_ISUM_AFFINE = prove
 (`!n a b (f:int->int).
        ~(n = 0) /\ coprime(b,&n) /\
        (!i j. (i == j) (mod &n) ==> f i = f j)
        ==> isum (0..n-1) (\s. f(a + &s * b)) = isum (0..n-1) (\s. f(&s))`,
  MATCH_ACCEPT_TAC FGS_ISUM_AFFINE);;

let CFR_VSUM_AFFINE = prove
 (`!n a b (f:int->complex).
        ~(n = 0) /\ coprime(b,&n) /\
        (!i j. (i == j) (mod &n) ==> f i = f j)
        ==> vsum (0..n-1) (\s. f(a + &s * b)) = vsum (0..n-1) (\s. f(&s))`,
  MATCH_ACCEPT_TAC FGS_VSUM_AFFINE);;

let CFR_JACOBI_SUM_AFFINE = prove
 (`!p a b. prime p /\ ~(p = 2) /\ ~(&p divides b)
           ==> isum (0..p-1) (\s. int_jacobi(a + &s * b,&p)) = &0`,
  MATCH_ACCEPT_TAC FGS_JACOBI_SUM_AFFINE);;

let CFR_JACOBI_SQUARE_SUM = prove
 (`!p. prime p
       ==> isum (0..p-1) (\s. int_jacobi(&s,&p) pow 2) = &p - &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[CFR_JACOBI_POW_2; ISUM_CLAUSES_LEFT; LE_0; INT_DIVIDES_0;
    INT_ADD_LID; ADD_CLAUSES] THEN
  TRANS_TAC EQ_TRANS `isum (1..p-1) (\s. &1:int)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ_NUMSEG; DIVIDES_LE; num_divides];
    ASM_SMT_TAC[ISUM_CONST_NUMSEG; INT_MUL_RID; INT_OF_NUM_SUB; LE_1]]);;

let CFR_JACOBI_SQUARE_SUM_AFFINE = prove
 (`!p a b. prime p /\ ~(&p divides b)
           ==> isum (0..p-1) (\s. int_jacobi(a + &s * b,&p) pow 2) =
               &p - &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `a:int`; `b:int`;
                 `\m:int. int_jacobi(m,&p) pow 2`] CFR_ISUM_AFFINE) THEN
  ASM_SMT_TAC[CFR_JACOBI_SQUARE_SUM; CFR_COPRIME; PRIME_IMP_NZ;
    INT_JACOBI_CONG]);;

let CFR_DIVIDES_SUM_AFFINE = prove
 (`!p a b. prime p /\ ~(&p divides b)
           ==> isum (0..p-1)
                    (\s. if &p divides a + &s * b then &1 else &0) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  TRANS_TAC EQ_TRANS
   `isum (0..p-1) (\s. &1 - int_jacobi(a + &s * b,&p) pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ_NUMSEG; CFR_JACOBI_POW_2];
    ASM_SIMP_TAC[ISUM_SUB_NUMSEG; CFR_JACOBI_SQUARE_SUM_AFFINE;
      ISUM_CONST_NUMSEG; SUB_0; INT_MUL_RID; SUB_ADD; LE_1] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exponential exp(2 pi i a / n) depends on the integer a modulo n only  *)
(* (FGS_CEXP_CONG of ANT/form_genus_gauss.ml).                               *)
(* The quadratic Gauss sum of an odd prime p: the sum over a modulo p of     *)
(* (a/p) exp(2 pi i a t / p) is (t/p) times the sum for t = 1 (for t prime   *)
(* to p replace a by a t; for p | t it is the sum of the symbols, 0).        *)
(* ------------------------------------------------------------------------- *)

let CFR_CEXP_CONG = prove
 (`!n a b. ~(n = 0) /\ (a == b) (mod &n)
           ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&n)) =
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b) / Cx(&n))`,
  REWRITE_TAC[GSYM CX_DIV] THEN MESON_TAC[FGS_CEXP_CONG]);;

let CFR_GAUSS_TWIST = prove
 (`!p t. prime p /\ ~(p = 2)
         ==> vsum (0..p-1)
                  (\a. Cx(real_of_int(jacobi(a,p))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(&a * t)) / Cx(&p))) =
             Cx(real_of_int(int_jacobi(t,&p))) *
             vsum (0..p-1)
                  (\a. Cx(real_of_int(jacobi(a,p))) *
                       cexp(Cx(&2) * Cx pi * ii * Cx(&a) / Cx(&p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `&p divides (t:int)` THENL
   [SUBGOAL_THEN `int_jacobi(t,&p) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CFR_JACOBI_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..p-1) (\a. Cx(real_of_int(jacobi(a,p))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`p:num`; `&a * t:int`; `&0:int`] CFR_CEXP_CONG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN TNL_INTEGER_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[int_of_num_th; complex_div; COMPLEX_MUL_LZERO;
                  COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID];
      ASM_SMT_TAC[VSUM_CX; int_isum; JACOBI_SUM_RESIDUES; NUMSEG_LT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `&0:int`; `t:int`;
    `\m:int. Cx(real_of_int(int_jacobi(m,&p))) *
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) / Cx(&p))`]
   CFR_VSUM_AFFINE) THEN
  ASM_SIMP_TAC[CFR_COPRIME; INT_ADD_LID] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_JACOBI_CONG; CFR_CEXP_CONG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[int_of_num_th; INT_JACOBI_NUMS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM CX_MUL; GSYM int_mul_th; CX_INJ; GSYM int_eq;
    INT_JACOBI_LMUL; INT_JACOBI_NUMS] THEN
  MP_TAC(SPECL [`p:num`; `t:int`] CFR_JACOBI_POW_2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The vectors with coordinates in [0,p): there are p^3 of them. The sum of  *)
(* a function of period p in each coordinate over these vectors is invariant *)
(* under translation. Hence p times the sum is the sum, over the same        *)
(* vectors v, of the sums over the p points v + s d of the line through v    *)
(* in a given direction d.                                                   *)
(* ------------------------------------------------------------------------- *)

let CFR_CARD_SEG = prove
 (`!p. FINITE {x:int | &0 <= x /\ x < &p} /\
       CARD {x:int | &0 <= x /\ x < &p} = p`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{x:int | &0 <= x /\ x < &p} = IMAGE int_of_num {n | n < p}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; INT_OF_NUM_OF_INT];
    ASM_SMT_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_IMAGE_INJ;
      CARD_NUMSEG_LT]]);;

let CFR_BOX_CROSS = prove
 (`!p. {(x:int,y:int,z:int) |
          &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p} =
       {x:int | &0 <= x /\ x < &p} CROSS {x:int | &0 <= x /\ x < &p} CROSS
       {x:int | &0 <= x /\ x < &p}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_TRIPLE_THM;
              IN_ELIM_THM; CONJ_ASSOC]);;

let CFR_BOX = prove
 (`!p. FINITE {(x:int,y:int,z:int) |
                 &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                 &0 <= z /\ z < &p} /\
       CARD {(x:int,y:int,z:int) |
               &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
               &0 <= z /\ z < &p} = p * p * p`,
  ASM_SMT_TAC[CFR_BOX_CROSS; FINITE_CROSS; CARD_CROSS; CFR_CARD_SEG]);;

let CFR_REM_UNIQUE = prove
 (`!p x y:int. &0 <= y /\ y < &p /\ (x == y) (mod &p) ==> x rem &p = y`,
  ASM_SMT_TAC[INT_REM_EQ; INT_REM_LT]);;

let CFR_ISUM_TRANSLATE = prove
 (`!p a b c (f:int#int#int->int).
        ~(p = 0) /\
        (!x y z x' y' z'.
            (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
            ==> f(x,y,z) = f(x',y',z'))
        ==> isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p}
                 (\(x,y,z). f(x + a,y + b,z + c)) =
            isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p} f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC
   `\(x:int,y:int,z:int). (x + a) rem &p,(y + b) rem &p,(z + c) rem &p` THEN
  EXISTS_TAC
   `\(x:int,y:int,z:int). (x - a) rem &p,(y - b) rem &p,(z - c) rem &p` THEN
  ASM_SIMP_TAC[FORALL_IN_GSPEC; IN_ELIM_TRIPLE_THM; PAIR_EQ; INT_REM_POS;
    INT_LT_REM; INT_OF_NUM_LT; INT_OF_NUM_EQ; LT_NZ] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC CFR_REM_UNIQUE THEN ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
      CONV_TAC(LAND_CONV INT_REM_DOWN_CONV) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let CFR_ISUM_LINES = prove
 (`!p a b c (f:int#int#int->int) g.
        ~(p = 0) /\
        (!x y z x' y' z'.
            (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
            ==> f(x,y,z) = f(x',y',z')) /\
        (!x y z. &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                 &0 <= z /\ z < &p
                 ==> isum (0..p-1)
                          (\s. f(x + &s * a,y + &s * b,z + &s * c)) =
                     g(x,y,z))
        ==> &p * isum {(x:int,y:int,z:int) |
                         &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                         &0 <= z /\ z < &p} f =
            isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p} g`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `isum {(x:int,y:int,z:int) |
            &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}
         (\v. isum (0..p-1)
                   (\s. (\(x,y,z). (f:int#int#int->int)
                                   (x + &s * a,y + &s * b,z + &s * c))
                        v))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[FORALL_IN_GSPEC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; CFR_BOX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  TRANS_TAC EQ_TRANS
   `isum (0..p-1)
         (\s. isum {(x:int,y:int,z:int) |
                      &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                      &0 <= z /\ z < &p} (f:int#int#int->int))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CFR_ISUM_TRANSLATE THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ISUM_CONST_NUMSEG; SUB_0; SUB_ADD; LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* The bilinear form B0: symmetry, B0(v,v) = 2 Q0(v), linearity in each      *)
(* argument along a line, compatibility with congruences; Q0 on a line.      *)
(* ------------------------------------------------------------------------- *)

let CFR_B0_SYM = prove
 (`!u v. tunnell_b0 u v = tunnell_b0 v u`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN INT_ARITH_TAC);;

let CFR_B0_SELF = prove
 (`!v. tunnell_b0 v v = &2 * tunnell_q0 v`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0; tunnell_q0] THEN INT_ARITH_TAC);;

let CFR_B0_RMUL = prove
 (`!u m x y z. tunnell_b0 u (m * x,m * y,m * z) = m * tunnell_b0 u (x,y,z)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN INT_ARITH_TAC);;

let CFR_B0_RADD = prove
 (`!u x y z s a b c.
        tunnell_b0 u (x + s * a,y + s * b,z + s * c) =
        tunnell_b0 u (x,y,z) + s * tunnell_b0 u (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN INT_ARITH_TAC);;

let CFR_B0_LADD = prove
 (`!v x y z s a b c.
        tunnell_b0 (x + s * a,y + s * b,z + s * c) v =
        tunnell_b0 (x,y,z) v + s * tunnell_b0 (a,b,c) v`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN INT_ARITH_TAC);;

let CFR_B0_RCONG = prove
 (`!n u x y z x' y' z'.
        (x == x') (mod n) /\ (y == y') (mod n) /\ (z == z') (mod n)
        ==> (tunnell_b0 u (x,y,z) == tunnell_b0 u (x',y',z')) (mod n)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN CONV_TAC INTEGER_RULE);;

let CFR_B0_LCONG = prove
 (`!n v x y z x' y' z'.
        (x == x') (mod n) /\ (y == y') (mod n) /\ (z == z') (mod n)
        ==> (tunnell_b0 (x,y,z) v == tunnell_b0 (x',y',z') v) (mod n)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_b0] THEN CONV_TAC INTEGER_RULE);;

let CFR_Q0_ADD = prove
 (`!x y z s a b c.
        tunnell_q0 (x + s * a,y + s * b,z + s * c) =
        tunnell_q0 (x,y,z) + s * tunnell_b0 (a,b,c) (x,y,z) +
        s pow 2 * tunnell_q0 (a,b,c)`,
  REWRITE_TAC[tunnell_b0; tunnell_q0] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cone vectors modulo a prime p: the property depends on the vector modulo  *)
(* p only and is invariant under multiplication by a number prime to p.      *)
(* Some integer combination of the coordinates of a vector that is not 0     *)
(* modulo p is 1 modulo p.                                                   *)
(* ------------------------------------------------------------------------- *)

let CFR_CONE_VECTOR_CONG = prove
 (`!p x y z x' y' z'.
        (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
        ==> (cone_vector p (x,y,z) <=> cone_vector p (x',y',z'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cone_vector; tunnell_q0] THEN
  BINOP_TAC THENL
   [ALL_TAC; AP_TERM_TAC THEN BINOP_TAC THENL [ALL_TAC; BINOP_TAC]] THEN
  EQ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE);;

let CFR_CONE_VECTOR_SCALE = prove
 (`!p m x y z.
        prime p /\ ~(&p divides m)
        ==> (cone_vector p (m * x,m * y,m * z) <=> cone_vector p (x,y,z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[cone_vector; tunnell_q0;
    PRIME_INT_DIVPROD_EQ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[INT_CONG_0_DIVIDES;
    INT_ARITH `&2 * (m * x) pow 2 + (m * y) pow 2 + &8 * (m * z) pow 2 = (m *
    m) * (&2 * x pow 2 + y pow 2 + &8 * (z:int) pow 2)`;
    PRIME_INT_DIVPROD_EQ]);;

let CFR_UNIMODULAR = prove
 (`!p x y z:int.
        prime p /\ ~(&p divides x /\ &p divides y /\ &p divides z)
        ==> ?a b c. (a * x + b * y + c * z == &1) (mod &p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`x:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE);
    MP_TAC(SPECL [`y:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE);
    MP_TAC(SPECL [`z:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE)] THEN
  ASM_SIMP_TAC[CFR_COPRIME] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THENL
   [MAP_EVERY EXISTS_TAC [`t:int`; `&0:int`; `&0:int`];
    MAP_EVERY EXISTS_TAC [`&0:int`; `t:int`; `&0:int`];
    MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`; `t:int`]] THEN TNL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two cone vectors v, v' with p | B0(v,v') are proportional modulo p by a   *)
(* number prime to p: the second case of TNL_CONE_CLASS_CASES of             *)
(* Congruent/tunnell.ml, where p divides the three minors of (v,v').         *)
(* ------------------------------------------------------------------------- *)

let CFR_CONE_ORTHOGONAL = prove
 (`!p x y z x' y' z'.
        prime p /\ ~(p = 2) /\
        cone_vector p (x,y,z) /\ cone_vector p (x',y',z') /\
        &p divides tunnell_b0 (x,y,z) (x',y',z')
        ==> ?l. ~(&p divides l) /\
                (x' == l * x) (mod &p) /\ (y' == l * y) (mod &p) /\
                (z' == l * z) (mod &p)`,
  ASM_SMT_TAC[TNL_CONE_CLASS_CASES; CFR_B0_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A line a + s u in the direction of a cone vector u with p not dividing    *)
(* B0(u,a): the vector a + s u is a cone vector exactly if                   *)
(* p | Q0(a) + s B0(u,a).                                                    *)
(* ------------------------------------------------------------------------- *)

let CFR_CONE_LINE = prove
 (`!p a b c x y z s.
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c) /\
        ~(&p divides tunnell_b0 (a,b,c) (x,y,z))
        ==> (cone_vector p (x + s * a,y + s * b,z + s * c) <=>
             &p divides tunnell_q0 (x,y,z) + s * tunnell_b0 (a,b,c) (x,y,z))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [cone_vector] THEN
  REWRITE_TAC[CFR_Q0_ADD; INT_CONG_0_DIVIDES] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cone_vector]) THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (p <=> r) ==> (p /\ q <=> r)`) THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `~(&p divides tunnell_b0 (a,b,c) (x,y,z))` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `&p divides tunnell_q0 (a,b,c)` THEN
    REWRITE_TAC[tunnell_b0; tunnell_q0] THEN TNL_INTEGER_TAC;
    POP_ASSUM MP_TAC THEN
    SPEC_TAC(`tunnell_q0 (a,b,c)`,`q:int`) THEN
    SPEC_TAC(`tunnell_b0 (a,b,c) (x,y,z)`,`t:int`) THEN
    SPEC_TAC(`tunnell_q0 (x,y,z)`,`r:int`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THEN TNL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cone vectors with coordinates in [0,p). Multiplication by a number m  *)
(* prime to p, followed by reduction modulo p, permutes them: a sum of a     *)
(* function of period p over them does not change if v is replaced by m v.   *)
(* Those with p | B0(u,v), u a cone vector, are the p - 1 residues of the    *)
(* multiples l u, 0 < l < p.                                                 *)
(* ------------------------------------------------------------------------- *)

let CFR_CONE_BOX = prove
 (`!p. {(x:int,y:int,z:int) |
          &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p /\
          cone_vector p (x,y,z)} =
       {v | v IN {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p} /\
            cone_vector p v}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_TRIPLE_THM;
              IN_ELIM_THM; CONJ_ASSOC]);;

let CFR_FINITE_CONE_BOX = prove
 (`!p. FINITE {(x:int,y:int,z:int) |
                 &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                 &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}`,
  ASM_SIMP_TAC[CFR_CONE_BOX; FINITE_RESTRICT; CFR_BOX]);;

let CFR_VSUM_CONE_SCALE = prove
 (`!p m (f:int#int#int->complex) g.
        prime p /\ ~(&p divides m) /\
        (!x y z x' y' z'.
            (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
            ==> f(x,y,z) = f(x',y',z')) /\
        (!x y z. &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                 &0 <= z /\ z < &p /\ cone_vector p (x,y,z)
                 ==> g(x,y,z) = f(m * x,m * y,m * z))
        ==> vsum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p /\ cone_vector p (x,y,z)} g =
            vsum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p /\ cone_vector p (x,y,z)} f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`m:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE) THEN
  ASM_SIMP_TAC[CFR_COPRIME] THEN DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  SUBGOAL_THEN `~(&p divides (n:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [TNL_INTEGER_TAC;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC
   `\(x:int,y:int,z:int). (m * x) rem &p,(m * y) rem &p,(m * z) rem &p` THEN
  EXISTS_TAC
   `\(x:int,y:int,z:int). (n * x) rem &p,(n * y) rem &p,(n * z) rem &p` THEN
  ASM_SIMP_TAC[FORALL_IN_GSPEC; IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
  SUBGOAL_THEN
   `!k x y z.
        cone_vector p ((k * x) rem &p,(k * y) rem &p,(k * z) rem &p) <=>
        cone_vector p (k * x,k * y,k * z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC CFR_CONE_VECTOR_CONG THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CFR_CONE_VECTOR_SCALE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC CFR_REM_UNIQUE THEN ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
      CONV_TAC(LAND_CONV INT_REM_DOWN_CONV) THEN REWRITE_TAC[INT_REM_EQ] THEN
      TNL_INTEGER_TAC) THEN
  ASM_SMT_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let CFR_ISUM_CONE_ORTHOGONAL = prove
 (`!p a b c (f:int#int#int->int).
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c) /\
        (!x y z x' y' z'.
            (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
            ==> f(x,y,z) = f(x',y',z'))
        ==> isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
                 (\v. if &p divides tunnell_b0 (a,b,c) v then f v else &0) =
            isum (1..p-1) (\l. f(&l * a,&l * b,&l * c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `&0:int < &p /\ ~(&p:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ; LT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{v | v IN {(x:int,y:int,z:int) |
                 &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                 &0 <= z /\ z < &p /\ cone_vector p (x,y,z)} /\
         &p divides tunnell_b0 (a,b,c) v} =
    IMAGE (\l. (&l * a) rem &p,(&l * b) rem &p,(&l * c) rem &p) (1..p-1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM;
                IN_ELIM_TRIPLE_THM; IN_NUMSEG; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`;
                    `x:int`; `y:int`; `z:int`] CFR_CONE_ORTHOGONAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:int` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `num_of_int(l rem &p)` THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS] THEN
      REPEAT CONJ_TAC THENL
       [ALL_TAC; ALL_TAC; ALL_TAC; ASM_SMT_TAC[INT_REM_EQ_0];
        ASM_SMT_TAC[]] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CFR_REM_UNIQUE THEN
      ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
      CONV_TAC(LAND_CONV INT_REM_DOWN_CONV) THEN ASM_SMT_TAC[INT_REM_EQ];
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL
         [`p:num`; `(&l * a) rem &p`; `(&l * b) rem &p`; `(&l * c) rem &p`;
          `&l * a:int`; `&l * b:int`; `&l * c:int`] CFR_CONE_VECTOR_CONG) THEN
        ASM_SMT_TAC[INT_CONG_LREM; INT_CONG_REFL; CFR_CONE_VECTOR_SCALE;
          num_divides; DIVIDES_LE];
        MP_TAC(SPECL
         [`&p:int`; `(a:int,b:int,c:int)`;
          `(&l * a) rem &p`; `(&l * b) rem &p`; `(&l * c) rem &p`;
          `&l * a:int`; `&l * b:int`; `&l * c:int`] CFR_B0_RCONG) THEN
        REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL; CFR_B0_RMUL;
          CFR_B0_SELF] THEN
        UNDISCH_TAC `cone_vector p (a,b,c)` THEN
        REWRITE_TAC[cone_vector; INT_CONG_0_DIVIDES] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        SPEC_TAC(`tunnell_q0 (a,b,c)`,`q:int`) THEN
        SPEC_TAC(`tunnell_b0 (a,b,c)
                   ((&l * a) rem &p,(&l * b) rem &p,(&l * c) rem &p)`,
                 `t:int`) THEN
        CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; PAIR_EQ; INT_REM_EQ] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `m:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
    REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[num_congruent] THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`] CFR_UNIMODULAR) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[cone_vector];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
     (X_CHOOSE_TAC `k:int`))) THEN TNL_INTEGER_TAC;
    ASM_SMT_TAC[ISUM_EQ_NUMSEG; o_THM; INT_CONG_LREM; INT_CONG_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of Legendre symbols: over the cone vectors v with coordinates in  *)
(* [0,p), the sum of cone_class p v w * (B0(u,v)/p). It depends on u modulo  *)
(* p only.                                                                   *)
(* ------------------------------------------------------------------------- *)

let cone_legendre_sum = new_definition
 `cone_legendre_sum (p:num) (w:int#int#int) (u:int#int#int) =
        isum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
             (\v. cone_class p v w * int_jacobi(tunnell_b0 u v,&p))`;;

let CFR_LEGENDRE_SUM_CONG = prove
 (`!p w x y z x' y' z'.
        (x == x') (mod &p) /\ (y == y') (mod &p) /\ (z == z') (mod &p)
        ==> cone_legendre_sum p w (x,y,z) = cone_legendre_sum p w (x',y',z')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cone_legendre_sum] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:int#int#int` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
  MATCH_MP_TAC CFR_B0_LCONG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of the class and the sum of Legendre symbols: with  *)
(* S(u) the sum of cone_class p v w * exp(2 pi i B0(u,v) / p) over the cone  *)
(* vectors v with coordinates in [0,p), and G the Gauss sum,                 *)
(*   (p - 1) S(u) = G * cone_legendre_sum p w u.                             *)
(* For each m, (m/p)^2 S(u) is the sum of                                    *)
(* cone_class p v w * (m/p) * exp(2 pi i m B0(u,v) / p): replace v by m v.   *)
(* ------------------------------------------------------------------------- *)

let CFR_FOURIER_LEGENDRE = prove
 (`!p u w.
        prime p /\ ~(p = 2) /\ cone_vector p w
        ==> Cx(&p - &1) *
            vsum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
                 (\v. Cx(real_of_int(cone_class p v w)) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(tunnell_b0 u v)) / Cx(&p))) =
            vsum (0..p-1)
                 (\a. Cx(real_of_int(jacobi(a,p))) *
                      cexp(Cx(&2) * Cx pi * ii * Cx(&a) / Cx(&p))) *
            Cx(real_of_int(cone_legendre_sum p w u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC
   `S = vsum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
             (\v. Cx(real_of_int(cone_class p v w)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(tunnell_b0 u v)) / Cx(&p)))` THEN
  SUBGOAL_THEN
   `!m. Cx(real_of_int(int_jacobi(&m,&p) pow 2)) * S =
        vsum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
             (\v. Cx(real_of_int(cone_class p v w)) *
                  Cx(real_of_int(int_jacobi(&m,&p))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(&m * tunnell_b0 u v)) / Cx(&p)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN ASM_SIMP_TAC[CFR_JACOBI_POW_2] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `int_jacobi(&m,&p) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[CFR_JACOBI_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
      ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID] THEN EXPAND_TAC "S" THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CFR_VSUM_CONE_SCALE THEN
    EXISTS_TAC `&m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BINOP_TAC THENL
       [AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC CONE_CLASS_CONG THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CFR_CEXP_CONG THEN ASM_SMT_TAC[CFR_B0_RCONG]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CONE_CLASS_SCALE; CFR_B0_RMUL; int_mul_th; CX_MUL] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&p - &1) * S =
    vsum (0..p-1) (\m. Cx(real_of_int(int_jacobi(&m,&p) pow 2)) * S)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG; VSUM_CX; int_isum;
     CFR_JACOBI_SQUARE_SUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; CFR_FINITE_CONE_BOX] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; INT_JACOBI_NUMS;
    CFR_GAUSS_TWIST] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; CFR_FINITE_CONE_BOX] THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM int_mul_th; VSUM_CX; GSYM int_isum;
              cone_legendre_sum]);;

(* ------------------------------------------------------------------------- *)
(* The sum at a cone vector u. For cone vectors u, v, w the term             *)
(* cone_class p v w * (B0(u,v)/p) is cone_class p u w * (B0(u,v)/p)^2. For   *)
(* u not 0 modulo p, p^2 (p - 1) of the vectors a with coordinates in [0,p)  *)
(* have B0(u,a) not 0 modulo p (sum over lines in a direction d with         *)
(* B0(u,d) not 0); for a cone vector u, p (p - 1) of them are cone vectors   *)
(* (sum over lines in the direction u).                                      *)
(* ------------------------------------------------------------------------- *)

let CFR_CLASS_LEGENDRE = prove
 (`!p u v w.
        prime p /\ ~(p = 2) /\
        cone_vector p u /\ cone_vector p v /\ cone_vector p w
        ==> cone_class p v w * int_jacobi(tunnell_b0 u v,&p) =
            cone_class p u w * int_jacobi(tunnell_b0 u v,&p) pow 2`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&p divides tunnell_b0 u v` THENL
   [SUBGOAL_THEN `int_jacobi(tunnell_b0 u v,&p) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CFR_JACOBI_EQ_0]; INT_ARITH_TAC];
    ASM_SIMP_TAC[CFR_JACOBI_POW_2; INT_MUL_RID] THEN
    ASM_SMT_TAC[CONE_CLASS_TRANS; cone_class; INT_CONG_0_DIVIDES]]);;

let CFR_LINEAR_COUNT = prove
 (`!p a b c.
        prime p /\ ~(p = 2) /\
        ~(&p divides a /\ &p divides b /\ &p divides c)
        ==> isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p}
                 (\v. int_jacobi(tunnell_b0 (a,b,c) v,&p) pow 2) =
            &p pow 2 * (&p - &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`] CFR_UNIMODULAR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:int`; `j:int`; `k:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&p divides tunnell_b0 (a,b,c) (&4 * i,&8 * j,k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[tunnell_b0] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&p divides &2 * &2 * &2 * &2 * (&1:int)` MP_TAC THENL
     [TNL_INTEGER_TAC;
      ASM_SMT_TAC[CFR_ODD_PRIME; num_divides; DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `&4 * i:int`; `&8 * j:int`; `k:int`;
    `\v:int#int#int. int_jacobi(tunnell_b0 (a,b,c) v,&p) pow 2`;
    `\v:int#int#int. &p - &1:int`] CFR_ISUM_LINES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC INT_JACOBI_CONG THEN ASM_SIMP_TAC[CFR_B0_RCONG];
      ASM_SIMP_TAC[CFR_B0_RADD; CFR_JACOBI_SQUARE_SUM_AFFINE]];
    SIMP_TAC[ISUM_CONST; CFR_BOX; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INT_RING
     `~(p:int = &0)
      ==> p * x = (p * p * p) * q ==> x = p pow 2 * q`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]]);;

let CFR_CONE_COUNT = prove
 (`!p a b c.
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c)
        ==> isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
                 (\v. int_jacobi(tunnell_b0 (a,b,c) v,&p) pow 2) =
            &p * (&p - &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `&p divides tunnell_q0 (a,b,c) /\
                ~(&p divides a /\ &p divides b /\ &p divides c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cone_vector p (a,b,c)` THEN
    SIMP_TAC[cone_vector; INT_CONG_0_DIVIDES];
    ALL_TAC] THEN
  REWRITE_TAC[CFR_CONE_BOX; ISUM_RESTRICT_SET] THEN
  MP_TAC(ISPECL
   [`p:num`; `a:int`; `b:int`; `c:int`;
    `\v:int#int#int.
        if cone_vector p v
        then int_jacobi(tunnell_b0 (a,b,c) v,&p) pow 2 else &0`;
    `\v:int#int#int. int_jacobi(tunnell_b0 (a,b,c) v,&p) pow 2`]
   CFR_ISUM_LINES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPEC_ALL CFR_CONE_VECTOR_CONG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC INT_JACOBI_CONG THEN ASM_SIMP_TAC[CFR_B0_RCONG];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. int_jacobi
           (tunnell_b0 (a,b,c) (x + s * a,y + s * b,z + s * c),&p) =
          int_jacobi(tunnell_b0 (a,b,c) (x,y,z),&p)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
      REWRITE_TAC[CFR_B0_RADD; CFR_B0_SELF] THEN
      UNDISCH_TAC `&p divides tunnell_q0 (a,b,c)` THEN
      SPEC_TAC(`tunnell_q0 (a,b,c)`,`q:int`) THEN
      SPEC_TAC(`tunnell_b0 (a,b,c) (x,y,z)`,`t:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `&p divides tunnell_b0 (a,b,c) (x,y,z)` THENL
     [ASM_SIMP_TAC[CFR_JACOBI_POW_2; COND_ID; ISUM_0];
      ASM_SIMP_TAC[CFR_CONE_LINE; CFR_JACOBI_POW_2; CFR_DIVIDES_SUM_AFFINE]];
    ASM_SIMP_TAC[CFR_LINEAR_COUNT] THEN
    MATCH_MP_TAC(INT_RING
     `~(p:int = &0) ==> p * x = p pow 2 * q ==> x = p * q`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]]);;

let CFR_LEGENDRE_SUM_CONE = prove
 (`!p w a b c.
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c) /\ cone_vector p w
        ==> cone_legendre_sum p w (a,b,c) =
            cone_class p (a,b,c) w * &p * (&p - &1)`,
  ASM_SMT_TAC[cone_legendre_sum; ISUM_EQ; CFR_CLASS_LEGENDRE; ISUM_LMUL;
    CFR_CONE_COUNT]);;

(* ------------------------------------------------------------------------- *)
(* The sum at a vector that is not a cone vector. For a cone vector v the    *)
(* sum of cone_legendre_sum p w over the line u + s v, s modulo p, is        *)
(* p (p - 1) cone_class p v w (B0(u,v)/p): the sum over s of the symbols of  *)
(* B0(u,v') + s B0(v,v') is 0 unless p | B0(v,v'), and then v' = l v modulo  *)
(* p. So the sum of cone_legendre_sum p w u * (B0(u,v)/p) over the u with    *)
(* coordinates in [0,p) is p^2 (p - 1)^2 cone_class p v w, and the sum of    *)
(* the squares of cone_legendre_sum p w u over these u is the sum over the   *)
(* cone vectors among them.                                                  *)
(* ------------------------------------------------------------------------- *)

let CFR_LEGENDRE_SUM_LINE = prove
 (`!p w a b c x y z.
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c) /\ cone_vector p w
        ==> isum (0..p-1)
                 (\s. cone_legendre_sum p w
                        (x + &s * a,y + &s * b,z + &s * c)) =
            &p * (&p - &1) * cone_class p (a,b,c) w *
            int_jacobi(tunnell_b0 (x,y,z) (a,b,c),&p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[cone_legendre_sum; CFR_B0_LADD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; CFR_FINITE_CONE_BOX] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ISUM_LMUL] THEN
  TRANS_TAC EQ_TRANS
   `isum {(x:int,y:int,z:int) |
            &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
            &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
         (\v. if &p divides tunnell_b0 (a,b,c) v
              then &p * cone_class p v w *
                   int_jacobi(tunnell_b0 (x,y,z) v,&p)
              else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:int#int#int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `!s. int_jacobi(tunnell_b0 (x,y,z) v + s * tunnell_b0 (a,b,c) v,&p) =
            int_jacobi(tunnell_b0 (x,y,z) v,&p)`
       (fun th -> REWRITE_TAC[th])
      THENL
       [GEN_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN POP_ASSUM MP_TAC THEN
        SPEC_TAC(`tunnell_b0 (a,b,c) v`,`t:int`) THEN
        SPEC_TAC(`tunnell_b0 (x,y,z) v`,`r:int`) THEN
        CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[ISUM_CONST_NUMSEG; SUB_0; SUB_ADD; LE_1] THEN
        INT_ARITH_TAC];
      ASM_SIMP_TAC[CFR_JACOBI_SUM_AFFINE; INT_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `a:int`; `b:int`; `c:int`;
    `\v:int#int#int.
        &p * cone_class p v w * int_jacobi(tunnell_b0 (x,y,z) v,&p)`]
   CFR_ISUM_CONE_ORTHOGONAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN BINOP_TAC THENL
     [MATCH_MP_TAC CONE_CLASS_CONG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_JACOBI_CONG THEN ASM_SIMP_TAC[CFR_B0_RCONG]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum (1..p-1)
         (\l. &p * cone_class p (a,b,c) w *
              int_jacobi(tunnell_b0 (x,y,z) (a,b,c),&p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(&p divides (&l:int))` ASSUME_TAC THENL
     [ASM_SMT_TAC[num_divides; DIVIDES_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONE_CLASS_SCALE; CFR_B0_RMUL; INT_JACOBI_LMUL] THEN
    MP_TAC(SPECL [`p:num`; `&l:int`] CFR_JACOBI_POW_2) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    REWRITE_TAC[ISUM_CONST_NUMSEG] THEN
    ASM_SMT_TAC[]]);;

let CFR_LEGENDRE_SUM_MOMENT = prove
 (`!p w a b c.
        prime p /\ ~(p = 2) /\ cone_vector p (a,b,c) /\ cone_vector p w
        ==> isum {(x:int,y:int,z:int) |
                    &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                    &0 <= z /\ z < &p}
                 (\u. cone_legendre_sum p w u *
                      int_jacobi(tunnell_b0 u (a,b,c),&p)) =
            &p pow 2 * (&p - &1) pow 2 * cone_class p (a,b,c) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `&p divides tunnell_q0 (a,b,c) /\
                ~(&p divides a /\ &p divides b /\ &p divides c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cone_vector p (a,b,c)` THEN
    SIMP_TAC[cone_vector; INT_CONG_0_DIVIDES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `a:int`; `b:int`; `c:int`;
    `\u:int#int#int.
        cone_legendre_sum p w u * int_jacobi(tunnell_b0 u (a,b,c),&p)`;
    `\u:int#int#int.
        (&p * (&p - &1) * cone_class p (a,b,c) w) *
        int_jacobi(tunnell_b0 (a,b,c) u,&p) pow 2`]
   CFR_ISUM_LINES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BINOP_TAC THENL
       [MATCH_MP_TAC CFR_LEGENDRE_SUM_CONG THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC INT_JACOBI_CONG THEN ASM_SIMP_TAC[CFR_B0_LCONG]];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. int_jacobi
           (tunnell_b0 (x + s * a,y + s * b,z + s * c) (a,b,c),&p) =
          int_jacobi(tunnell_b0 (x,y,z) (a,b,c),&p)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG THEN
      REWRITE_TAC[CFR_B0_LADD; CFR_B0_SELF] THEN
      UNDISCH_TAC `&p divides tunnell_q0 (a,b,c)` THEN
      SPEC_TAC(`tunnell_q0 (a,b,c)`,`q:int`) THEN
      SPEC_TAC(`tunnell_b0 (x,y,z) (a,b,c)`,`t:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_RMUL; CFR_LEGENDRE_SUM_LINE] THEN
    ASM_SMT_TAC[CFR_B0_SYM];
    ASM_SIMP_TAC[ISUM_LMUL; CFR_LINEAR_COUNT] THEN
    MATCH_MP_TAC(INT_RING
     `~(p:int = &0)
      ==> p * x = (p * q * c) * p pow 2 * q
          ==> x = p pow 2 * q pow 2 * c`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]]);;

let CFR_LEGENDRE_SUM_ZERO = prove
 (`!p w x y z.
        prime p /\ ~(p = 2) /\ cone_vector p w /\ ~cone_vector p (x,y,z)
        ==> cone_legendre_sum p w (x,y,z) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `isum {(x:int,y:int,z:int) |
            &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}
         (\u. cone_legendre_sum p w u pow 2) =
    isum {(x:int,y:int,z:int) |
            &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
            &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
         (\u. cone_legendre_sum p w u pow 2)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum {(x:int,y:int,z:int) |
              &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
              &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
           (\v. (&p:int) pow 2 * (&p - &1) pow 2)` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `isum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}
             (\u. isum {(x:int,y:int,z:int) |
                          &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                          &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
                       (\v. cone_class p v w *
                            cone_legendre_sum p w u *
                            int_jacobi(tunnell_b0 u v,&p)))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[ISUM_EQ; INT_POW_2; cone_legendre_sum; ISUM_LMUL];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
      REWRITE_TAC[CFR_BOX; CFR_FINITE_CONE_BOX] THEN
      DISCH_THEN SUBST1_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o DEPTH_CONV) [ISUM_LMUL] THEN
      MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      ASM_SMT_TAC[CFR_LEGENDRE_SUM_MOMENT; CONE_CLASS_VALUES];
      MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CFR_LEGENDRE_SUM_CONE] THEN
      ASM_SMT_TAC[CONE_CLASS_VALUES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:int#int#int.
        if cone_vector p u then &0 else cone_legendre_sum p w u pow 2`;
    `{(x:int,y:int,z:int) |
        &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}`]
   ISUM_POS_EQ_0) THEN
  REWRITE_TAC[CFR_BOX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[INT_LE_POW_2];
      MATCH_MP_TAC(INT_ARITH
       `!a b:int. a = b /\ x = a - b ==> x = &0`) THEN
      EXISTS_TAC
       `isum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}
             (\u. cone_legendre_sum p w u pow 2)` THEN
      EXISTS_TAC
       `isum {(x:int,y:int,z:int) |
                &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\ &0 <= z /\ z < &p}
             (\u. if cone_vector p u
                  then cone_legendre_sum p w u pow 2 else &0)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[CFR_CONE_BOX; ISUM_RESTRICT_SET];
        ASM_SMT_TAC[ISUM_SUB; CFR_BOX; ISUM_EQ]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(x rem &p,y rem &p,z rem &p)`) THEN
  ASM_SIMP_TAC[IN_ELIM_TRIPLE_THM] THEN
  MP_TAC(SPECL [`p:num`; `x rem &p`; `y rem &p`; `z rem &p`;
                `x:int`; `y:int`; `z:int`] CFR_CONE_VECTOR_CONG) THEN
  ASM_SMT_TAC[INT_CONG_LREM; INT_CONG_REFL; INT_POW_EQ_0; ARITH_EQ;
    CFR_LEGENDRE_SUM_CONG]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of the cone class.                                  *)
(* ------------------------------------------------------------------------- *)

let CONE_FOURIER = prove
 (`!p u w. prime p /\ ~(p = 2) /\ cone_vector p w
           ==> vsum {(x:int,y:int,z:int) |
                       &0 <= x /\ x < &p /\ &0 <= y /\ y < &p /\
                       &0 <= z /\ z < &p /\ cone_vector p (x,y,z)}
                    (\v. Cx(real_of_int(cone_class p v w)) *
                         cexp(Cx(&2) * Cx pi * ii *
                              Cx(real_of_int(tunnell_b0 u v)) / Cx(&p))) =
               if cone_vector p u
               then vsum (0..p-1)
                         (\a. Cx(real_of_int(jacobi(a,p))) *
                              cexp(Cx(&2) * Cx pi * ii * Cx(&a) / Cx(&p))) *
                    Cx(&p) * Cx(real_of_int(cone_class p u w))
               else Cx(&0)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC `a:int` THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int`; `c:int`; `w:int#int#int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `(a:int,b:int,c:int)`; `w:int#int#int`]
    CFR_FOURIER_LEGENDRE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(&p - &1) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_SUB_0; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[CFR_LEGENDRE_SUM_CONE; int_mul_th; int_sub_th; int_of_num_th;
      CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[CFR_LEGENDRE_SUM_ZERO; int_of_num_th; COMPLEX_MUL_RZERO] THEN
    CONV_TAC COMPLEX_FIELD]);;
