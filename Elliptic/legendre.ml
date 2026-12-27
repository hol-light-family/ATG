(* ========================================================================= *)
(* Legendre's theorem: for squarefree, pairwise coprime integers a, b, c the *)
(* equation a x^2 + b y^2 + c z^2 = 0 has a nontrivial integer solution iff  *)
(* a, b, c are not all of the same sign and -bc, -ca, -ab are squares        *)
(* modulo a, b, c (LEGENDRE). Sufficiency needs only pairwise coprimality    *)
(* (LEGENDRE_SUFFICIENT); a small solution of three linear congruences comes *)
(* from the pigeonhole principle (LEGENDRE_BOX).                             *)
(*                                                                           *)
(* Removing square factors and primes dividing two coefficients reduces      *)
(* every diagonal form to Legendre's case, which gives the Hasse-Minkowski   *)
(* theorem for diagonal ternary forms over Q (HASSE_MINKOWSKI_TERNARY): a    *)
(* nontrivial integer zero exists iff there is a nontrivial real zero and,   *)
(* for every prime power, a zero modulo it that is primitive at the prime.   *)
(* ========================================================================= *)
(* Pruned for this repository: 64 of the 68 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/genocchi.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_legendre_iface = !the_interface;;
let ellport_legendre_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pigeonhole lemma: small solutions of three congruences.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pigeonhole lemma behind Legendre's theorem.                           *)
(* For a, b, c > 0 let X be the integer square root of bc below it, so that  *)
(* X^2 < bc <= (X+1)^2, and Y, Z likewise for ca and ab. If                  *)
(* (X+1)(Y+1)(Z+1) > abc, two points of [0,X] x [0,Y] x [0,Z] give the same  *)
(* residues of (by - rz, cz - sx, ax - ty) modulo (a, b, c), and their       *)
(* difference is the small solution. Otherwise the product is abc, and then  *)
(* (X+1)^2 = bc, (Y+1)^2 = ca and (Z+1)^2 = ab.                              *)
(* ------------------------------------------------------------------------- *)

let SLX_ISQRT = prove
 (`!n:int. &0 < n ==> ?k:num. &k pow 2 < n /\ n <= (&k + &1) pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?m:num. n:int = &m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `num_of_int n` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_LT;
              INT_OF_NUM_LE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?j:num. m <= j EXP 2` MP_TAC THENL
   [EXISTS_TAC `m:num` THEN REWRITE_TAC[EXP_2; LE_SQUARE_REFL];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(j:num) - 1` THEN
  ASM_SMT_TAC[]);;

let SLX_PIGEONHOLE = prove
 (`!(f:A->B) s t.
        FINITE s /\ FINITE t /\ CARD t < CARD s /\
        (!x. x IN s ==> f x IN t)
        ==> ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f x = f y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (f:A->B) s`; `t:B->bool`] CARD_SUBSET) THEN
  MP_TAC(SPEC_ALL CARD_IMAGE_EQ_INJ) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[NOT_LE]);;

let SLX_PIGEON3 = prove
 (`!(f:num->num->num->int) (g:num->num->num->int) (h:num->num->num->int)
    X Y Z a b c.
        &0 < a /\ &0 < b /\ &0 < c /\
        a * b * c < (&X + &1) * (&Y + &1) * (&Z + &1) /\
        (!x y z. x <= X /\ y <= Y /\ z <= Z
                 ==> &0 <= f x y z /\ f x y z < a /\
                     &0 <= g x y z /\ g x y z < b /\
                     &0 <= h x y z /\ h x y z < c)
        ==> ?x1 y1 z1 x2 y2 z2.
              x1 <= X /\ y1 <= Y /\ z1 <= Z /\
              x2 <= X /\ y2 <= Y /\ z2 <= Z /\
              ~(x1 = x2 /\ y1 = y2 /\ z1 = z2) /\
              f x1 y1 z1 = f x2 y2 z2 /\ g x1 y1 z1 = g x2 y2 z2 /\
              h x1 y1 z1 = h x2 y2 z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:num#num#num.
       num_of_int(f (FST p) (FST(SND p)) (SND(SND p))),
       num_of_int(g (FST p) (FST(SND p)) (SND(SND p))),
       num_of_int(h (FST p) (FST(SND p)) (SND(SND p)))`;
    `{x:num | x <= X} CROSS {y:num | y <= Y} CROSS {z:num | z <= Z}`;
    `{i | i < num_of_int a} CROSS {j | j < num_of_int b} CROSS
     {k | k < num_of_int c}`]
   SLX_PIGEONHOLE) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LE; FINITE_NUMSEG_LT; CARD_CROSS;
           CARD_NUMSEG_LE; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[INT_OF_NUM_LT; INT_OF_NUM_MUL; INT_OF_NUM_ADD;
       INT_LT_IMP_LE];
      ASM_SMT_TAC[IN_CROSS]];
    ASM_SMT_TAC[IN_CROSS]]);;

let SLX_PROD3_LE = prove
 (`!p q r P Q R:int.
        &0 < p /\ &0 < q /\ &0 < r /\ p <= P /\ q <= Q /\ r <= R /\
        P * Q * R <= p * q * r
        ==> P = p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM INT_LE_ANTISYM;
    GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < (P - p) * (Q * R) /\ &0 <= p * ((Q - q) * R) /\
    &0 <= (p * q) * (R - r):int`
  MP_TAC THENL
   [ASM_SMT_TAC[INT_LT_MUL; INT_LE_MUL];
    ASM_INT_ARITH_TAC]);;

let SLX_SQUARES_EQ = prove
 (`!a b c u v w:int.
        &0 < a /\ &0 < b /\ &0 < c /\ &0 <= u /\ &0 <= v /\ &0 <= w /\
        b * c <= u pow 2 /\ c * a <= v pow 2 /\ a * b <= w pow 2 /\
        u * v * w <= a * b * c
        ==> u pow 2 = b * c /\ v pow 2 = c * a /\ w pow 2 = a * b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u pow 2) * (v pow 2) * (w pow 2) <= (b * c) * (c * a) * (a * b):int`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `u * v * w:int`; `a * b * c:int`] INT_POW_LE2) THEN
    ASM_SIMP_TAC[INT_LE_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SLX_PROD3_LE THENL
   [MAP_EVERY EXISTS_TAC
     [`c * a:int`; `a * b:int`; `(v pow 2):int`; `(w pow 2):int`];
    MAP_EVERY EXISTS_TAC
     [`a * b:int`; `b * c:int`; `(w pow 2):int`; `(u pow 2):int`];
    MAP_EVERY EXISTS_TAC
     [`b * c:int`; `c * a:int`; `(u pow 2):int`; `(v pow 2):int`]] THEN
  ASM_SIMP_TAC[INT_LT_MUL] THEN ASM_INT_ARITH_TAC);;

let SLX_DIFF_SQ = prove
 (`!x1 x2 X:num n:int.
        x1 <= X /\ x2 <= X /\ &X pow 2 < n ==> (&x1 - &x2) pow 2 < n`,
  REPEAT STRIP_TAC THEN TRANS_TAC INT_LET_TRANS `(&X:int) pow 2` THEN
  ASM_SMT_TAC[INT_LE_SQUARE_ABS]);;

let SLX_CONG_DIFF = prove
 (`!m b r y1 y2 z1 z2:int.
        (b * y1 - r * z1 == b * y2 - r * z2) (mod m)
        ==> (b * (y1 - y2) == r * (z1 - z2)) (mod m)`,
  INTEGER_TAC);;

let LEGENDRE_BOX = prove
 (`!a b c r s t:int.
        &0 < a /\ &0 < b /\ &0 < c
        ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     x pow 2 < b * c /\ y pow 2 < c * a /\ z pow 2 < a * b /\
                     (b * y == r * z) (mod a) /\ (c * z == s * x) (mod b) /\
                     (a * x == t * y) (mod c)) \/
            (?x y z:int. x pow 2 = b * c /\ y pow 2 = c * a /\
                         z pow 2 = a * b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (t,v) ->
    MP_TAC(SPEC t SLX_ISQRT) THEN ASM_SIMP_TAC[INT_LT_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN v STRIP_ASSUME_TAC))
   [`b * c:int`,`X:num`; `c * a:int`,`Y:num`; `a * b:int`,`Z:num`] THEN
  ASM_CASES_TAC `a * b * c < (&X + &1) * (&Y + &1) * (&Z + &1):int` THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL
     [`\x:num y:num z:num. (b * &y - r * &z) rem a`;
      `\x:num y:num z:num. (c * &z - s * &x) rem b`;
      `\x:num y:num z:num. (a * &x - t * &y) rem c`;
      `X:num`; `Y:num`; `Z:num`; `a:int`; `b:int`; `c:int`]
     SLX_PIGEON3) THEN
    ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_POS_NZ; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SMT_TAC[SLX_DIFF_SQ;
      SLX_CONG_DIFF];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`&X + &1:int`; `&Y + &1:int`; `&Z + &1:int`] THEN
    MATCH_MP_TAC SLX_SQUARES_EQ THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's theorem: sufficiency.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Divisibility of the form by each coefficient, for a small zero of the    *)
(* box lemma applied to (a,b,-c) (so c < 0 in the application).             *)
(* ------------------------------------------------------------------------- *)

let SLU_DIVIDES_A = prove
 (`!a b c r x y z:int.
        coprime(a,b) /\ (b * y == r * z) (mod a) /\
        (r pow 2 == --(b * c)) (mod a)
        ==> a divides (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  INTEGER_TAC);;

let SLU_DIVIDES_B = prove
 (`!a b c s x y z:int.
        coprime(b,c) /\ (--c * z == s * x) (mod b) /\
        (s pow 2 == --(c * a)) (mod b)
        ==> b divides (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  INTEGER_TAC);;

let SLU_DIVIDES_C = prove
 (`!a b c t x y z:int.
        coprime(c,a) /\ (a * x == t * y) (mod --c) /\
        (t pow 2 == --(a * b)) (mod c)
        ==> c divides (a * x pow 2 + b * y pow 2 + c * z pow 2)`,
  INTEGER_TAC);;

let SLU_DIVIDES_PROD = prove
 (`!a b c f:int.
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a) /\
        a divides f /\ b divides f /\ c divides f
        ==> (a * b * --c) divides f`,
  INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* A multiple of n strictly between -n and 2n is 0 or n.                    *)
(* ------------------------------------------------------------------------- *)

let SLU_DISCRETE = prove
 (`!n f:int. &0 < n /\ n divides f /\ --n < f /\ f < &2 * n
             ==> f = &0 \/ f = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:int) divides (f - n)` MP_TAC THENL
   [UNDISCH_TAC `(n:int) divides f` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

(* ------------------------------------------------------------------------- *)
(* From a point with f(u,v,w) = -abc to a nontrivial zero (a, b > 0).       *)
(* ------------------------------------------------------------------------- *)

let SLU_FIX = prove
 (`!a b c u v w:int.
        &0 < a /\ &0 < b /\
        a * u pow 2 + b * v pow 2 + c * w pow 2 = --(a * b * c)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`u * w + b * v:int`; `v * w - a * u:int`; `w pow 2 + a * b:int`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INT_LE_POW_2; INT_LT_MUL];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* The case a > 0, b > 0, c < 0.                                            *)
(* ------------------------------------------------------------------------- *)

let SLU_CORE = prove
 (`!a b c r s t:int.
        &0 < a /\ &0 < b /\ c < &0 /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a) /\
        (r pow 2 == --(b * c)) (mod a) /\
        (s pow 2 == --(c * a)) (mod b) /\
        (t pow 2 == --(a * b)) (mod c)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `--c:int`; `r:int`; `s:int`; `t:int`]
    LEGENDRE_BOX) THEN
  ASM_REWRITE_TAC[INT_NEG_GT0] THEN
  DISCH_THEN(DISJ_CASES_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)))) THENL
   [ALL_TAC;
    MATCH_MP_TAC SLU_FIX THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING] THEN
  SUBGOAL_THEN
   `a * x pow 2 < a * (b * --c) /\ b * y pow 2 < b * (--c * a) /\
    --c * z pow 2 < --c * (a * b:int)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_LT_LMUL_EQ; INT_NEG_GT0]; ALL_TAC] THEN
  MP_TAC(SPECL [`a * b * --c:int`;
                `a * x pow 2 + b * y pow 2 + (c:int) * z pow 2`]
    SLU_DISCRETE) THEN
  ASM_SMT_TAC[SLU_DIVIDES_PROD; SLU_DIVIDES_A;
    SLU_DIVIDES_B; SLU_DIVIDES_C; SLU_FIX; INT_LE_MUL; INT_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Negating all three coefficients.                                         *)
(* ------------------------------------------------------------------------- *)

let SLU_CONG_NEG = prove
 (`!x:int y:int n:int. (x == y) (mod --n) <=> (x == y) (mod n)`,
  INTEGER_TAC);;

let SLU_NEG_SUM = prove
 (`!x:int y:int z:int. --x + --y + --z = &0 <=> x + y + z = &0`,
  INT_ARITH_TAC);;

let SLU_CORE_SIGN = prove
 (`!a b c r s t:int.
        (&0 < a /\ &0 < b /\ c < &0 \/ a < &0 /\ b < &0 /\ &0 < c) /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a) /\
        (r pow 2 == --(b * c)) (mod a) /\
        (s pow 2 == --(c * a)) (mod b) /\
        (t pow 2 == --(a * b)) (mod c)
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC STRIP_ASSUME_TAC) THENL
   [ASM_SIMP_TAC[SLU_CORE];
    MP_TAC(SPECL [`--a:int`; `--b:int`; `--c:int`; `r:int`; `s:int`;
                  `t:int`] SLU_CORE) THEN
    ASM_REWRITE_TAC[INT_NEG_GT0; INT_NEG_LT0; INT_COPRIME_NEG; INT_NEG_MUL2;
                    SLU_CONG_NEG; INT_MUL_LNEG; SLU_NEG_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Sign patterns and rotations.                                             *)
(* ------------------------------------------------------------------------- *)

let SLU_SIGNS = prove
 (`!a:int b:int c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)
        ==> (&0 < a /\ &0 < b /\ c < &0 \/ a < &0 /\ b < &0 /\ &0 < c) \/
            (&0 < b /\ &0 < c /\ a < &0 \/ b < &0 /\ c < &0 /\ &0 < a) \/
            (&0 < c /\ &0 < a /\ b < &0 \/ c < &0 /\ a < &0 /\ &0 < b)`,
  ASM_SMT_TAC[]);;

let SLU_ROT = prove
 (`!a b c:int.
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 b * x pow 2 + c * y pow 2 + a * z pow 2 = &0)
        ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     a * x pow 2 + b * y pow 2 + c * z pow 2 = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`z:int`; `x:int`; `y:int`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                              *)
(* ------------------------------------------------------------------------- *)

let LEGENDRE_SUFFICIENT = prove
 (`!a b c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a) /\
        ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0) /\
        (?r. (r pow 2 == --(b * c)) (mod a)) /\
        (?r. (r pow 2 == --(c * a)) (mod b)) /\
        (?r. (r pow 2 == --(a * b)) (mod c))
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPLICATE_TAC 8 DISCH_TAC THEN
  X_GEN_TAC `r:int` THEN DISCH_TAC THEN
  X_GEN_TAC `s:int` THEN DISCH_TAC THEN
  X_GEN_TAC `t:int` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL SLU_SIGNS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
   [MATCH_MP_TAC SLU_CORE_SIGN THEN
    MAP_EVERY EXISTS_TAC [`r:int`; `s:int`; `t:int`];
    MATCH_MP_TAC SLU_ROT THEN MATCH_MP_TAC SLU_CORE_SIGN THEN
    MAP_EVERY EXISTS_TAC [`s:int`; `t:int`; `r:int`];
    MATCH_MP_TAC SLU_ROT THEN MATCH_MP_TAC SLU_ROT THEN
    MATCH_MP_TAC SLU_CORE_SIGN THEN
    MAP_EVERY EXISTS_TAC [`t:int`; `r:int`; `s:int`]] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Primitive zeros and the residue condition at a prime.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Dividing a nonzero triple by the gcd of its entries.                     *)
(* ------------------------------------------------------------------------- *)

let SLO_GCD3_EXISTS = INTEGER_RULE
 `!u v w:int. ?u' v' w'. u = gcd(u,gcd(v,w)) * u' /\
                         v = gcd(u,gcd(v,w)) * v' /\
                         w = gcd(u,gcd(v,w)) * w'`;;

let SLO_GCD3_COPRIME = INTEGER_RULE
 `!u v w u' v' w' q:int.
     ~(gcd(u,gcd(v,w)) = &0) /\
     u = gcd(u,gcd(v,w)) * u' /\
     v = gcd(u,gcd(v,w)) * v' /\
     w = gcd(u,gcd(v,w)) * w' /\
     q divides u' /\ q divides v' /\ q divides w'
     ==> q divides &1`;;

let SLO_PRIMITIVE_PART = prove
 (`!u v w:int.
        ~(u = &0 /\ v = &0 /\ w = &0)
        ==> ?d u' v' w'.
              ~(d = &0) /\ u = d * u' /\ v = d * v' /\ w = d * w' /\
              !q. q divides u' /\ q divides v' /\ q divides w'
                  ==> q divides &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `gcd(u:int,gcd(v,w))` THEN
  ASM_SMT_TAC[SLO_GCD3_EXISTS; SLO_GCD3_COPRIME]);;

let TERNARY_PRIMITIVE = prove
 (`!a b c x y z:int.
        ~(x = &0 /\ y = &0 /\ z = &0) /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0
        ==> ?x' y' z'.
              (!p. prime p
                   ==> ~(&p divides x' /\ &p divides y' /\ &p divides z')) /\
              a * x' pow 2 + b * y' pow 2 + c * z' pow 2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SLO_PRIMITIVE_PART)
                             ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `u:int`; `v:int`; `w:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `v:int`; `w:int`] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[num_divides; DIVIDES_ONE; PRIME_1];
    MATCH_MP_TAC(INT_RING
     `!d:int. ~(d = &0) /\
              a * (d * u) pow 2 + b * (d * v) pow 2 + c * (d * w) pow 2 = &0
              ==> a * u pow 2 + b * v pow 2 + c * w pow 2 = &0`) THEN
    EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue condition at a prime p with p || a, from a zero modulo p^2   *)
(* that is primitive at p.                                                  *)
(* ------------------------------------------------------------------------- *)

let SLO_DIVIDES_MIDDLE = INTEGER_RULE
 `!p a b c u v w:int.
     p divides a /\ p divides w /\
     (p pow 2) divides (a * u pow 2 + b * v pow 2 + c * w pow 2)
     ==> p divides (b * v pow 2)`;;

let SLO_DIVIDES_FIRST = INTEGER_RULE
 `!p a b c u v w:int.
     p divides a /\ coprime(p,u) /\ p divides v /\ p divides w /\
     (p pow 2) divides (a * u pow 2 + b * v pow 2 + c * w pow 2)
     ==> (p pow 2) divides a`;;

let SLO_INVERSE = INTEGER_RULE
 `!p w:int. coprime(p,w) ==> ?t. (w * t == &1) (mod p)`;;

let SLO_RESIDUE = INTEGER_RULE
 `!p a b c u v w t:int.
     p divides a /\ (w * t == &1) (mod p) /\
     (p pow 2) divides (a * u pow 2 + b * v pow 2 + c * w pow 2)
     ==> ((b * v * t) pow 2 == --(b * c)) (mod p)`;;

let TERNARY_LOCAL_RESIDUE = prove
 (`!p a b c x y z:int.
        prime p /\ &p divides a /\ ~(&p pow 2 divides a) /\ coprime(a,b) /\
        ~(&p divides x /\ &p divides y /\ &p divides z) /\
        &p pow 2 divides (a * x pow 2 + b * y pow 2 + c * z pow 2)
        ==> ?r. (r pow 2 == --(b * c)) (mod &p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&p:int,z)` MP_TAC THENL
   [ASM_SMT_TAC[INT_PRIME_COPRIME_EQ; SLO_DIVIDES_MIDDLE; INT_PRIME_DIVPROD_EQ;
     INT_COPRIME_PRIME; INT_PRIME_DIVPOW; SLO_DIVIDES_FIRST; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `t:int` o MATCH_MP SLO_INVERSE) THEN
    EXISTS_TAC `b * y * t:int` THEN
    ASM_SIMP_TAC[SLO_RESIDUE]]);;

(* ------------------------------------------------------------------------- *)
(* Square roots modulo a squarefree number.                                  *)
(* ------------------------------------------------------------------------- *)

let SLC_SQUARE_MOD_MUL = prove
 (`!a b n:int.
        coprime(a,b) /\ (?r. (r pow 2 == n) (mod a)) /\
        (?r. (r pow 2 == n) (mod b))
        ==> ?r. (r pow 2 == n) (mod (a * b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `r1:int`) (X_CHOOSE_TAC `r2:int`))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `r1:int`; `r2:int`]
    INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_SMT_TAC[INT_CONG_CHINESE; INT_CONG_TRANS; INT_CONG_POW]);;

let SLC_SQUARE_MOD_NUM = prove
 (`!n:int k.
        squarefree k /\
        (!p. prime p /\ p divides k ==> ?r. (r pow 2 == n) (mod &p))
        ==> ?r. (r pow 2 == n) (mod &k)`,
  GEN_TAC THEN MATCH_MP_TAC COMPLETE_FACTOR_INDUCT THEN
  REWRITE_TAC[SQUAREFREE_0; INT_CONG_MOD_1] THEN
  ASM_SMT_TAC[DIVIDES_REFL; SQUAREFREE_MUL; INT_OF_NUM_MUL; SLC_SQUARE_MOD_MUL;
    num_coprime; DIVIDES_RMUL]);;

let SQUARE_MOD_SQUAREFREE = prove
 (`!m n:int.
        squarefree(num_of_int(abs m))
        ==> ((?r. (r pow 2 == n) (mod m)) <=>
             !p. prime p /\ &p divides m ==> ?r. (r pow 2 == n) (mod &p))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [MESON_TAC[INT_CONG_INT_DIVIDES_MODULUS]; DISCH_TAC] THEN
  ONCE_REWRITE_TAC[GSYM INT_CONG_MOD_ABS] THEN
  ASM_SMT_TAC[SLC_SQUARE_MOD_NUM; num_divides;
    INT_DIVIDES_RABS]);;

(* ------------------------------------------------------------------------- *)
(* Reductions of diagonal ternary forms.                                     *)
(* ------------------------------------------------------------------------- *)

let SLT_PRIME_DIVIDES_MUL = prove
 (`!p q x:int.
        prime p /\ prime q
        ==> (&q divides &p * x <=> p = q \/ &q divides x)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `p:num = q` THEN
  ASM_REWRITE_TAC[] THENL
  [CONV_TAC INTEGER_RULE;
   MATCH_MP_TAC(INTEGER_RULE
    `!p q x:int. coprime(q,p) ==> (q divides p * x <=> q divides x)`) THEN
   ASM_SMT_TAC[num_coprime; DISTINCT_PRIME_COPRIME]]);;

let SLT_PRIME_POW_CANCEL = prove
 (`!p q n k f:int.
        prime p /\ prime q /\ &q pow (n + k) divides &p pow k * f
        ==> &q pow n divides f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q:num = p` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
  [ASM_SMT_TAC[INT_DIVIDES_CMUL2; INT_POW_EQ_0; PRIME_IMP_NZ; INT_POW_ADD];
   TRANS_TAC INT_DIVIDES_TRANS `(&q:int) pow (n + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `(&p:int) pow k` THEN
    ASM_REWRITE_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW; GSYM num_coprime] THEN
    ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]]]);;

let SLT_DIVIDES_EQ = prove
 (`!a b c:int. a divides b ==> b = c ==> a divides c`,
  MESON_TAC[]);;

let SLT_DIVIDES_MUL_EQ = prove
 (`!a b c m:int. a divides b ==> c = m * b ==> a divides c`,
  MESON_TAC[INT_DIVIDES_LMUL]);;

let TERNARY_REDUCE_SQUARE = prove
 (`!p a b c d:int.
        prime p /\ a = &p pow 2 * d
        ==> ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                      real_of_int c * z pow 2 = &0)
             ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                          real_of_int d * x pow 2 + real_of_int b * y pow 2 +
                          real_of_int c * z pow 2 = &0)) /\
            ((!q n. prime q
                    ==> ?x y z. ~(&q divides x /\ &q divides y /\
                                  &q divides z) /\
                                &q pow n divides
                                (a * x pow 2 + b * y pow 2 + c * z pow 2))
             ==> (!q n. prime q
                        ==> ?x y z. ~(&q divides x /\ &q divides y /\
                                      &q divides z) /\
                                    &q pow n divides
                                    (d * x pow 2 + b * y pow 2 +
                                     c * z pow 2))) /\
            ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      d * x pow 2 + b * y pow 2 + c * z pow 2 = &0)
             ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                          a * x pow 2 + b * y pow 2 + c * z pow 2 = &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REPEAT CONJ_TAC THENL
  [REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
   DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
    (X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC [`&p * x:real`; `y:real`; `z:real`] THEN
   ASM_SMT_TAC[REAL_ENTIRE];
   DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `(n:num) + 2`]) THEN
   ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
   ASM_CASES_TAC `&p divides (y:int) /\ &p divides (z:int)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:int` SUBST_ALL_TAC)
     (X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) o REWRITE_RULE[int_divides]) THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `w:int`] THEN CONJ_TAC THENL
    [ASM_MESON_TAC[INT_DIVIDES_LMUL];
     MATCH_MP_TAC SLT_PRIME_POW_CANCEL THEN
     MAP_EVERY EXISTS_TAC [`p:num`; `2`] THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`&p * x:int`; `y:int`; `z:int`] THEN
    CONJ_TAC THENL
    [ASM_SMT_TAC[SLT_PRIME_DIVIDES_MUL];
     TRANS_TAC INT_DIVIDES_TRANS `(&q:int) pow (n + 2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP SLT_DIVIDES_EQ) THEN
      CONV_TAC INT_RING]]];
   DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC [`x:int`; `&p * y:int`; `&p * z:int`] THEN
   ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
   FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING]);;

let TERNARY_REDUCE_PAIR = prove
 (`!p a b c d e:int.
        prime p /\ a = &p * d /\ b = &p * e
        ==> ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                      real_of_int c * z pow 2 = &0)
             ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                          real_of_int d * x pow 2 + real_of_int e * y pow 2 +
                          real_of_int(&p * c) * z pow 2 = &0)) /\
            ((!q n. prime q
                    ==> ?x y z. ~(&q divides x /\ &q divides y /\
                                  &q divides z) /\
                                &q pow n divides
                                (a * x pow 2 + b * y pow 2 + c * z pow 2))
             ==> (!q n. prime q
                        ==> ?x y z. ~(&q divides x /\ &q divides y /\
                                      &q divides z) /\
                                    &q pow n divides
                                    (d * x pow 2 + e * y pow 2 +
                                     (&p * c) * z pow 2))) /\
            ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      d * x pow 2 + e * y pow 2 + (&p * c) * z pow 2 = &0)
             ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                          a * x pow 2 + b * y pow 2 + c * z pow 2 = &0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST1_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REPEAT CONJ_TAC THENL
  [REWRITE_TAC[int_mul_th; int_of_num_th] THEN
   DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
    (X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC [`&p * x:real`; `&p * y:real`; `z:real`] THEN
   ASM_REWRITE_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ] THEN
   FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC REAL_RING;
   DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `(n:num) + 1`]) THEN
   ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   REPEAT GEN_TAC THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
   ASM_CASES_TAC `&p divides (z:int)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `w:int`] THEN CONJ_TAC THENL
    [ASM_MESON_TAC[INT_DIVIDES_LMUL];
     MATCH_MP_TAC SLT_PRIME_POW_CANCEL THEN
     MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`&p * x:int`; `&p * y:int`; `z:int`] THEN
    CONJ_TAC THENL
    [ASM_SMT_TAC[SLT_PRIME_DIVIDES_MUL];
     TRANS_TAC INT_DIVIDES_TRANS `(&q:int) pow (n + 1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP SLT_DIVIDES_MUL_EQ) THEN
      EXISTS_TAC `&p:int` THEN CONV_TAC INT_RING]]];
   DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&p * z:int`] THEN
   ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
   FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's theorem.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Necessity of the sign and residue conditions.                             *)
(* ------------------------------------------------------------------------- *)

let SLG_SQUAREFREE_NZ = prove
 (`!a:int. squarefree(num_of_int(abs a)) ==> ~(a = &0)`,
  ASM_SMT_TAC[SQUAREFREE_0]);;

let SLG_SQUAREFREE_PRIME = prove
 (`!a p. squarefree(num_of_int(abs a)) /\ prime p ==> ~(&p pow 2 divides a)`,
  ASM_SMT_TAC[SQUAREFREE_PRIME; num_divides; INT_OF_NUM_POW;
    INT_DIVIDES_RABS]);;

let SLG_POS_ZERO = prove
 (`!a b c x y z:int.
        &0 < a /\ &0 < b /\ &0 < c /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0
        ==> x = &0 /\ y = &0 /\ z = &0`,
  ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2; INT_ENTIRE;
    INT_POW_EQ_0]);;

let SLG_SIGNS = prove
 (`!a b c x y z:int.
        ~(x = &0 /\ y = &0 /\ z = &0) /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0
        ==> ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPEC_ALL SLG_POS_ZERO);
    MP_TAC(SPECL [`--a:int`; `--b:int`; `--c:int`; `x:int`; `y:int`;
                  `z:int`] SLG_POS_ZERO)] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let SLG_RESIDUE = prove
 (`!a b c x y z:int.
        squarefree(num_of_int(abs a)) /\ coprime(a,b) /\
        (!p. prime p ==> ~(&p divides x /\ &p divides y /\ &p divides z)) /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0
        ==> ?r. (r pow 2 == --(b * c)) (mod a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SQUARE_MOD_SQUAREFREE] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPEC_ALL TERNARY_LOCAL_RESIDUE) THEN
  REPEAT CONJ_TAC THEN ASM_SIMP_TAC[SLG_SQUAREFREE_PRIME; INT_DIVIDES_0]);;

let SLG_RESIDUES = prove
 (`!a b c x y z:int.
        squarefree(num_of_int(abs a)) /\ squarefree(num_of_int(abs b)) /\
        squarefree(num_of_int(abs c)) /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a) /\
        (!p. prime p ==> ~(&p divides x /\ &p divides y /\ &p divides z)) /\
        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0
        ==> (?r. (r pow 2 == --(b * c)) (mod a)) /\
            (?r. (r pow 2 == --(c * a)) (mod b)) /\
            (?r. (r pow 2 == --(a * b)) (mod c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SLG_RESIDUE THENL
   [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`];
    MAP_EVERY EXISTS_TAC [`y:int`; `z:int`; `x:int`];
    MAP_EVERY EXISTS_TAC [`z:int`; `x:int`; `y:int`]] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's theorem.                                                       *)
(* ------------------------------------------------------------------------- *)

let LEGENDRE = prove
 (`!a b c:int.
        squarefree(num_of_int(abs a)) /\ squarefree(num_of_int(abs b)) /\
        squarefree(num_of_int(abs c)) /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a)
        ==> ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      a * x pow 2 + b * y pow 2 + c * z pow 2 = &0) <=>
             ~(&0 < a /\ &0 < b /\ &0 < c) /\
             ~(a < &0 /\ b < &0 /\ c < &0) /\
             (?r. (r pow 2 == --(b * c)) (mod a)) /\
             (?r. (r pow 2 == --(c * a)) (mod b)) /\
             (?r. (r pow 2 == --(a * b)) (mod c)))`,
  ASM_SMT_TAC[SLG_SIGNS; TERNARY_PRIMITIVE; SLG_RESIDUES;
    LEGENDRE_SUFFICIENT; SLG_SQUAREFREE_NZ]);;

(* ------------------------------------------------------------------------- *)
(* An odd number is 1 modulo 4 iff it is not 3 modulo 4.                     *)
(* ------------------------------------------------------------------------- *)

let SLG_ODD_MOD4 = prove
 (`!p. ODD p ==> ((p == 1) (mod 4) <=> ~((p == 3) (mod 4)))`,
  GEN_TAC THEN REWRITE_TAC[ODD_MOD; CONG] THEN
  ONCE_REWRITE_TAC[GSYM(SPECL [`p:num`; `2`; `2`] MOD_MOD)] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse-Minkowski theorem for diagonal ternary forms.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Induction on |abc|, with the rotations of (a,b,c) built in.               *)
(* ------------------------------------------------------------------------- *)

let SHM_WF_INT_MEASURE_3 = prove
 (`!(P:A->B->C->bool) (m:A->B->C->int).
        (!x y z. &0 <= m x y z) /\
        (!x y z. (!x' y' z'. m x' y' z' < m x y z ==> P x' y' z')
                 ==> P x y z)
        ==> !x y z. P x y z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "ind")) THEN
  SUBGOAL_THEN
   `!n x:A y:B z:C. (m:A->B->C->int) x y z = &n
                    ==> (P:A->B->C->bool) x y z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[num_WF; INT_OF_NUM_OF_INT];
    ASM_SMT_TAC[INT_OF_NUM_OF_INT]]);;

let SHM_INDUCT = prove
 (`!(P:int->int->int->bool) (C:int->int->int->bool).
        (!a b c. P a b c ==> P b c a) /\
        (!a b c. (!a' b' c'. abs(a' * b' * c') < abs(a * b * c)
                             ==> P a' b' c') /\
                 C a b c
                 ==> P a b c) /\
        (!a b c. ~C a b c /\ ~C b c a /\ ~C c a b ==> P a b c)
        ==> !a b c. P a b c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rot")
   (CONJUNCTS_THEN2 (LABEL_TAC "red") (LABEL_TAC "core"))) THEN
  MATCH_MP_TAC SHM_WF_INT_MEASURE_3 THEN
  EXISTS_TAC `\a b c:int. abs(a * b * c)` THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integer zeros, real zeros and local zeros are invariant under rotation.   *)
(* ------------------------------------------------------------------------- *)

let SHM_IZ_ROTATE = prove
 (`!a b c:int.
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 a * x pow 2 + b * y pow 2 + c * z pow 2 = &0) <=>
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 b * x pow 2 + c * y pow 2 + a * z pow 2 = &0)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
   (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THENL
   [MAP_EVERY EXISTS_TAC [`y:int`; `z:int`; `x:int`];
    MAP_EVERY EXISTS_TAC [`z:int`; `x:int`; `y:int`]] THEN
  ASM_SMT_TAC[]);;

let SHM_RZ_ROTATE = prove
 (`!a b c:int.
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                 real_of_int c * z pow 2 = &0) <=>
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 real_of_int b * x pow 2 + real_of_int c * y pow 2 +
                 real_of_int a * z pow 2 = &0)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
   (X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC))) THENL
   [MAP_EVERY EXISTS_TAC [`y:real`; `z:real`; `x:real`];
    MAP_EVERY EXISTS_TAC [`z:real`; `x:real`; `y:real`]] THEN
  ASM_SMT_TAC[]);;

let SHM_LOC_ROTATE = prove
 (`!a b c:int.
        (!p n. prime p
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow n divides
                           (a * x pow 2 + b * y pow 2 + c * z pow 2)) <=>
        (!p n. prime p
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow n divides
                           (b * x pow 2 + c * y pow 2 + a * z pow 2))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
   (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THENL
   [MAP_EVERY EXISTS_TAC [`y:int`; `z:int`; `x:int`];
    MAP_EVERY EXISTS_TAC [`z:int`; `x:int`; `y:int`]] THEN
  ASM_SMT_TAC[]);;

let SHM_Q_ROTATE = prove
 (`!a b c:int.
        (~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
         (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                  real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                  real_of_int c * z pow 2 = &0) /\
         (!p n. prime p
                ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                            &p pow n divides
                            (a * x pow 2 + b * y pow 2 + c * z pow 2))
         ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     a * x pow 2 + b * y pow 2 + c * z pow 2 = &0)
        ==> ~(b = &0) /\ ~(c = &0) /\ ~(a = &0) /\
            (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     real_of_int b * x pow 2 + real_of_int c * y pow 2 +
                     real_of_int a * z pow 2 = &0) /\
            (!p n. prime p
                   ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                 &p divides z) /\
                               &p pow n divides
                               (b * x pow 2 + c * y pow 2 + a * z pow 2))
            ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                        b * x pow 2 + c * y pow 2 + a * z pow 2 = &0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun th -> SUBST1_TAC(SPECL [`a:int`; `b:int`; `c:int`] th))
   [SHM_IZ_ROTATE; SHM_RZ_ROTATE; SHM_LOC_ROTATE] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let SHM_ABS_LT_MUL = prove
 (`!k x:int. &1 < k /\ ~(x = &0) ==> abs x < abs(k * x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
  SUBGOAL_THEN `abs(k:int) = k` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
  ASM_SIMP_TAC[INT_LT_RMUL_EQ; GSYM INT_ABS_NZ]);;

let SHM_SQUAREFREE_INT = prove
 (`!a:int. squarefree(num_of_int(abs a)) <=>
           !p. prime p ==> ~(&p pow 2 divides a)`,
  ASM_SMT_TAC[SQUAREFREE_PRIME; num_divides; INT_OF_NUM_POW;
    INT_DIVIDES_RABS]);;

let SHM_COPRIME_INT = prove
 (`!a b:int.
        coprime(a,b) <=> !p. prime p ==> ~(&p divides a /\ &p divides b)`,
  ASM_SMT_TAC[INT_COPRIME_PRIME_EQ; INT_PRIME; INT_OF_NUM_OF_INT; INT_ABS_POS;
    INT_PRIME_ABS; INT_DIVIDES_LABS]);;

(* ------------------------------------------------------------------------- *)
(* The squarefree, pairwise coprime case, by LEGENDRE_SUFFICIENT.            *)
(* ------------------------------------------------------------------------- *)

let SHM_REAL_DEFINITE = prove
 (`!A B C x y z:real.
        &0 < A /\ &0 < B /\ &0 < C /\
        A * x pow 2 + B * y pow 2 + C * z pow 2 = &0
        ==> x = &0 /\ y = &0 /\ z = &0`,
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_ENTIRE;
    REAL_POW_EQ_0]);;

let SHM_SIGNS = prove
 (`!a b c:int.
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                 real_of_int c * z pow 2 = &0)
        ==> ~(&0 < a /\ &0 < b /\ &0 < c) /\ ~(a < &0 /\ b < &0 /\ c < &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
   (X_CHOOSE_THEN `z:real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  MATCH_MP_TAC(TAUT `(q1 ==> p) /\ (q2 ==> p) ==> ~p ==> ~q1 /\ ~q2`) THEN
  CONJ_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SHM_REAL_DEFINITE THENL
   [MAP_EVERY EXISTS_TAC
     [`real_of_int a`; `real_of_int b`; `real_of_int c`];
    MAP_EVERY EXISTS_TAC
     [`--real_of_int a`; `--real_of_int b`; `--real_of_int c`] THEN
    REWRITE_TAC[REAL_MUL_LNEG; GSYM REAL_NEG_ADD; REAL_NEG_EQ_0;
                REAL_NEG_GT0]] THEN
  ASM_SMT_TAC[]);;

let SHM_RESIDUE = prove
 (`!a b c:int.
        squarefree(num_of_int(abs a)) /\ coprime(a,b) /\
        (!p n. prime p
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow n divides
                           (a * x pow 2 + b * y pow 2 + c * z pow 2))
        ==> ?r. (r pow 2 == --(b * c)) (mod a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SQUARE_MOD_SQUAREFREE] THEN
  ASM_SMT_TAC[TERNARY_LOCAL_RESIDUE; SHM_SQUAREFREE_INT]);;

let SHM_CORE = prove
 (`!a b c:int.
        squarefree(num_of_int(abs a)) /\ squarefree(num_of_int(abs b)) /\
        squarefree(num_of_int(abs c)) /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a)
        ==> ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
            (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                     real_of_int c * z pow 2 = &0) /\
            (!p n. prime p
                   ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                 &p divides z) /\
                               &p pow n divides
                               (a * x pow 2 + b * y pow 2 + c * z pow 2))
            ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL SHM_LOC_ROTATE) THEN
  ASM_SIMP_TAC[SHM_LOC_ROTATE; SHM_SIGNS; LEGENDRE_SUFFICIENT; SHM_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* The reduction steps: p^2 divides a, or p divides a and b.                 *)
(* ------------------------------------------------------------------------- *)

let SHM_REDUCE = prove
 (`!a b c:int.
        (!a' b' c'.
            abs(a' * b' * c') < abs(a * b * c)
            ==> ~(a' = &0) /\ ~(b' = &0) /\ ~(c' = &0) /\
                (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                         real_of_int a' * x pow 2 +
                         real_of_int b' * y pow 2 +
                         real_of_int c' * z pow 2 = &0) /\
                (!p n. prime p
                       ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                     &p divides z) /\
                                   &p pow n divides
                                   (a' * x pow 2 + b' * y pow 2 +
                                    c' * z pow 2))
                ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                            a' * x pow 2 + b' * y pow 2 + c' * z pow 2 =
                            &0) /\
        ((?p. prime p /\ &p pow 2 divides a) \/
         (?p. prime p /\ &p divides a /\ &p divides b))
        ==> ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
            (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                     real_of_int c * z pow 2 = &0) /\
            (!p n. prime p
                   ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                 &p divides z) /\
                               &p pow n divides
                               (a * x pow 2 + b * y pow 2 + c * z pow 2))
            ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                        a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  let MP_ASSUM_TAC th = FIRST_ASSUM(ASSUME_TAC o MATCH_MP th) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") MP_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o
      GEN_REWRITE_RULE I [int_divides]) THEN
    MP_TAC(SPEC_ALL TERNARY_REDUCE_SQUARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_ASSUM_TAC
     (CONJUNCTS_THEN2 MP_ASSUM_TAC MATCH_MP_TAC)) THEN
    SUBGOAL_THEN `~((d:int) = &0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`d:int`; `b:int`; `c:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_MUL_ASSOC] THEN
      ASM_SMT_TAC[SHM_ABS_LT_MUL; INT_ENTIRE; INT_POW_LT_1; PRIME_GE_2];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(X_CHOOSE_TAC `e:int` o
      GEN_REWRITE_RULE I [int_divides]) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o
      GEN_REWRITE_RULE I [int_divides]) THEN
    MP_TAC(SPEC_ALL TERNARY_REDUCE_PAIR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_ASSUM_TAC
     (CONJUNCTS_THEN2 MP_ASSUM_TAC MATCH_MP_TAC)) THEN
    SUBGOAL_THEN
     `~((d:int) = &0) /\ ~((e:int) = &0) /\ ~(&p * (c:int) = &0)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~((a:int) = &0)`; `~((b:int) = &0)`] THEN
      ASM_SIMP_TAC[INT_ENTIRE; INT_OF_NUM_EQ; PRIME_IMP_NZ];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`d:int`; `e:int`; `&p * c:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(&p * d) * (&p * e) * c:int = &p * d * e * &p * c`
      SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[SHM_ABS_LT_MUL; INT_ENTIRE; PRIME_GE_2];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse-Minkowski theorem for diagonal ternary forms.                   *)
(* ------------------------------------------------------------------------- *)

let SHM_NECESSARY = prove
 (`!a b c:int.
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 a * x pow 2 + b * y pow 2 + c * z pow 2 = &0)
        ==> (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                     real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                     real_of_int c * z pow 2 = &0) /\
            (!p n. prime p
                   ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                 &p divides z) /\
                               &p pow n divides
                               (a * x pow 2 + b * y pow 2 + c * z pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
   (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`real_of_int x`; `real_of_int y`; `real_of_int z`] THEN
    ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES];
    ASM_SMT_TAC[TERNARY_PRIMITIVE; INT_DIVIDES_0]]);;

let SHM_SUFFICIENT = prove
 (`!a b c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\
        (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                 real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                 real_of_int c * z pow 2 = &0) /\
        (!p n. prime p
               ==> ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                           &p pow n divides
                           (a * x pow 2 + b * y pow 2 + c * z pow 2))
        ==> ?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                    a * x pow 2 + b * y pow 2 + c * z pow 2 = &0`,
  MATCH_MP_TAC SHM_INDUCT THEN
  EXISTS_TAC `\a b c:int. (?p. prime p /\ &p pow 2 divides a) \/
                          (?p. prime p /\ &p divides a /\ &p divides b)` THEN
  REWRITE_TAC[SHM_Q_ROTATE; SHM_REDUCE] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[DE_MORGAN_THM; NOT_EXISTS_THM]) THEN
  MATCH_MP_TAC SHM_CORE THEN
  ASM_REWRITE_TAC[SHM_SQUAREFREE_INT; SHM_COPRIME_INT] THEN
  ASM_MESON_TAC[]);;

let HASSE_MINKOWSKI_TERNARY = prove
 (`!a b c:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(c = &0)
        ==> ((?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      a * x pow 2 + b * y pow 2 + c * z pow 2 = &0) <=>
             (?x y z. ~(x = &0 /\ y = &0 /\ z = &0) /\
                      real_of_int a * x pow 2 + real_of_int b * y pow 2 +
                      real_of_int c * z pow 2 = &0) /\
             (!p n. prime p
                    ==> ?x y z. ~(&p divides x /\ &p divides y /\
                                  &p divides z) /\
                                &p pow n divides
                                (a * x pow 2 + b * y pow 2 + c * z pow 2)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[SHM_NECESSARY];
    DISCH_TAC THEN MATCH_MP_TAC SHM_SUFFICIENT THEN ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_legendre_iface;;
type_invention_error := ellport_legendre_tie;;
