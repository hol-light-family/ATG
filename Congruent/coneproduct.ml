(* ========================================================================= *)
(* The product formula for the cone classes of Tunnell's ternary form        *)
(* Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 (Congruent/tunnell.ml).                   *)
(*                                                                           *)
(* Let n = 1 (mod 8) be squarefree and v, w integer vectors with Q0(v) =     *)
(* Q0(w) = n. For a prime p of n the cone class c_p(v,w) = cone_class p v w  *)
(* is a sign, and                                                            *)
(*                                                                           *)
(*   the product over the primes p of n of c_p(v,w) is e(v) e(w),            *)
(*                                                                           *)
(* where e(x,y,z) = (-1)^(x/2 + z) is the parity (CONE_PRODUCT_FORMULA).     *)
(* The proof is local: if the middle coordinates of v and w are congruent    *)
(* modulo 4, then for every prime p of n                                     *)
(*                                                                           *)
(*   c_p(v,w) = (a,-n)_p,   a = Q0((v + w)/2),                               *)
(*                                                                           *)
(* the Hilbert symbol at p (CONE_CLASS_HILBERT); the symbol (a,-n)_l is 1    *)
(* at the odd primes l that do not divide n (CPR_AWAY) and at the real       *)
(* place, and (a,-n)_2 = e(v) e(w), because a is odd and a = 1 modulo 4 if   *)
(* and only if e(v) = e(w) (CPR_MIDPOINT); so the formula is Hilbert's       *)
(* reciprocity law (HILBERT_RECIPROCITY, Elliptic/hilbert.ml; in the form    *)
(* used here: CPR_RECIPROCITY). The other case is reduced to this one by     *)
(* the reflection y -> -y, which multiplies c_p by (-1/p); the product of    *)
(* the (-1/p) over the primes of n is 1 (CPR_MINUS_ONE).                     *)
(*                                                                           *)
(* The local formula, with s = v + w and d = v - w (orthogonal vectors,      *)
(* Q0(s) = 4 a, Q0(s) + Q0(d) = 4 n):                                        *)
(* - two isotropic vectors modulo an odd prime that are orthogonal are       *)
(*   proportional (CPR_PROPORTIONAL);                                        *)
(* - if u is isotropic and not zero modulo p and t is orthogonal to u with   *)
(*   Q0(t) prime to p, then -Q0(t) is a square modulo p                      *)
(*   (CPR_ORTHOGONAL_SQUARE);                                                *)
(* - if p does not divide Q0(s), then c_p(v,w) = (Q0(s)/p) by definition;    *)
(* - if p divides Q0(s) and s is not zero modulo p, then v = l w modulo p,   *)
(*   c_p(v,w) = (l/p), and n (l + 1)^2 = l Q0(s) modulo p^2;                 *)
(* - if s is zero modulo p, then c_p(v,w) = (-1/p); for the primitive part   *)
(*   u of s either p does not divide Q0(u), and -Q0(u) is a square modulo    *)
(*   p, or u = k d modulo p and Q0(u) = -4 k^2 n modulo p^2.                 *)
(* In each case the Hilbert symbol is given by the formulas of               *)
(* Elliptic/hilbert.ml for arguments that are units or exactly divisible     *)
(* by p (CPR_LOCAL). Away from n (CPR_AWAY): if an odd prime l divides       *)
(* Q0(u) and not n, then -Q0(d) is a square modulo l and Q0(d) = 4 n         *)
(* modulo l.                                                                 *)
(*                                                                           *)
(* The cone classes are the genus characters of the ternary lattice in the   *)
(* proof of the theorem of Y. Tian, X. Yuan and S. Zhang, "Genus periods,    *)
(* genus points and congruent number problem", Asian J. Math. 21 (2017),     *)
(* for the coefficients of Tunnell's form (J. Tunnell, "A classical          *)
(* Diophantine problem and modular forms of weight 3/2", Invent. Math. 72    *)
(* (1983)). Hilbert symbols: J.-P. Serre, "A Course in Arithmetic",          *)
(* chapter III.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 41 theorems of this file are kept.  *)

needs "Congruent/tunnell.ml";;
needs "Elliptic/hilbert.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Odd primes as integers.                                                   *)
(* ------------------------------------------------------------------------- *)

let CPR_ODD_PRIME = prove
 (`!p. prime p /\ ~(p = 2)
       ==> int_prime(&p) /\ ~(&p:int = &0) /\ coprime(&2:int,&p) /\
           ~((&p:int) divides &2)`,
  ASM_SMT_TAC[INT_PRIME; num_coprime; num_divides; PRIME_IMP_NZ;
    DIVIDES_PRIME_PRIME; PRIME_2; PRIME_COPRIME_EQ]);;

let CPR_POW2_CANCEL = prove
 (`!p:int k c:int.
        int_prime p /\ ~(p divides &2) /\ p divides &2 pow k * c
        ==> p divides c`,
  ASM_SMT_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME_DIVPOW]);;

(* ------------------------------------------------------------------------- *)
(* Isotropic vectors of Q0 modulo an odd prime p that are orthogonal are     *)
(* proportional. CPR_PROPORTIONAL is TNL_CONE_PROPORTIONAL of                *)
(* Congruent/tunnell.ml with the two forms written out.                      *)
(* ------------------------------------------------------------------------- *)

let CPR_PROPORTIONAL = prove
 (`!p x y z x' y' z':int.
        prime p /\ ~(p = 2) /\
        &p divides (&2 * x pow 2 + y pow 2 + &8 * z pow 2) /\
        &p divides (&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2) /\
        &p divides (&4 * x * x' + &2 * y * y' + &16 * z * z') /\
        ~(&p divides x' /\ &p divides y' /\ &p divides z')
        ==> ?l. (x == l * x') (mod &p) /\ (y == l * y') (mod &p) /\
                (z == l * z') (mod &p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TNL_CONE_PROPORTIONAL THEN
  ASM_REWRITE_TAC[cone_vector; tunnell_q0; tunnell_b0; INT_CONG_0_DIVIDES]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonal complement of an isotropic vector. If v = (x,y,z) is       *)
(* isotropic and not zero modulo p, and w is orthogonal to v with Q0(w)      *)
(* prime to p, then -Q0(w) is a square modulo p: the Gram determinant of     *)
(* v, w and a vector e of the standard basis is 16 det(v,w,e)^2, and it is   *)
(* -(B(v,e)/2)^2 Q0(w) modulo p.                                             *)
(* ------------------------------------------------------------------------- *)

let CPR_ORTHOGONAL_DIVIDES = prove
 (`!p x y z x' y' z':int.
        p divides (&2 * x pow 2 + y pow 2 + &8 * z pow 2) /\
        p divides (&4 * x * x' + &2 * y * y' + &16 * z * z')
        ==> p divides &2 pow 3 *
              ((&2 * (y * z' - z * y')) pow 2 +
               (&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2) * x pow 2) /\
            p divides &2 pow 3 *
              ((&4 * (z * x' - x * z')) pow 2 +
               (&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2) * y pow 2) /\
            p divides &2 pow 3 *
              ((x * y' - y * x') pow 2 +
               (&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2) * (&2 * z) pow 2)`,
  CONV_TAC INTEGER_RULE);;

let CPR_ORTHOGONAL_SQUARE = prove
 (`!p x y z x' y' z':int.
        prime p /\ ~(p = 2) /\
        &p divides (&2 * x pow 2 + y pow 2 + &8 * z pow 2) /\
        ~(&p divides x /\ &p divides y /\ &p divides z) /\
        &p divides (&4 * x * x' + &2 * y * y' + &16 * z * z') /\
        ~(&p divides (&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2))
        ==> int_jacobi(--(&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2),&p) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SQR_INT_JACOBI_PRIME; INT_DIVIDES_RNEG] THEN
  MATCH_MP_TAC(MESON[] `P ==> (if P then &1 else --(&1):int) = &1`) THEN
  MP_TAC(SPECL [`&p:int`; `x:int`; `y:int`; `z:int`;
                `x':int`; `y':int`; `z':int`] CPR_ORTHOGONAL_DIVIDES) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!k c:int. &p divides &2 pow k * c ==> &p divides c`
   (fun th -> DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN
                (ASSUME_TAC o MATCH_MP th)))
  THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPR_POW2_CANCEL; CPR_ODD_PRIME];
    ALL_TAC] THEN
  UNDISCH_TAC `~(&p divides x /\ &p divides y /\ &p divides (z:int))` THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC SGA_QR_TRANSFER THENL
   [MAP_EVERY EXISTS_TAC [`x:int`; `&2 * (y * z' - z * y'):int`];
    MAP_EVERY EXISTS_TAC [`y:int`; `&4 * (z * x' - x * z'):int`];
    MAP_EVERY EXISTS_TAC [`&2 * z:int`; `x * y' - y * x':int`]] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[INT_COPRIME_LMUL; INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ;
       CPR_ODD_PRIME];
     MATCH_MP_TAC(INTEGER_RULE
      `!p m q c:int. p divides m + q * c ==> (m == --q * c) (mod p)`) THEN
     ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Hilbert symbols at an odd prime p. (0,b)_p = 1; (a,b)_p = 1 if b is a     *)
(* square and a unit modulo p; (a,-n)_p = (a/p) if a is a unit and p         *)
(* divides n exactly; and if p divides n exactly, p divides s and            *)
(* n e^2 = t s modulo p^2 with a unit e, then (s,-n)_p = (t/p).              *)
(* ------------------------------------------------------------------------- *)

let CPR_EXACT_DIVISOR = prove
 (`!p n:int. p divides n /\ ~(p pow 2 divides n)
             ==> ?m. n = p * m /\ ~(p divides m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:int` THEN
  DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  TNL_INTEGER_TAC);;

let CPR_HILBERT_ZERO = prove
 (`!p b:int. prime p ==> hilbert_symbol p (&0) b = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  MATCH_MP_TAC(MESON[] `P ==> (if P then &1 else --(&1):int) = &1`) THEN
  X_GEN_TAC `k:num` THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `&0:int`] THEN
  ASM_SMT_TAC[SHO_PRIME_NDIV1; INT_DIVIDES_0]);;

let CPR_HILBERT_SQUARE_UNIT = prove
 (`!p a b:int.
        prime p /\ ~(p = 2) /\ int_jacobi(b,&p) = &1
        ==> hilbert_symbol p a b = &1`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `a:int = &0` THEN ASM_SIMP_TAC[CPR_HILBERT_ZERO] THEN
  SUBGOAL_THEN `~(&p divides (b:int))` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQR_INT_JACOBI_PRIME];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `k:num`; `0`; `u:int`; `b:int`]
    HILBERT_SYMBOL_ODD) THEN
  ASM_REWRITE_TAC[INT_POW; INT_MUL_LID; MULT_CLAUSES; INT_POW_ONE]);;

let CPR_HILBERT_UNIT_EXACT = prove
 (`!p a n:int.
        prime p /\ ~(p = 2) /\ ~(&p divides a) /\
        &p divides n /\ ~(&p pow 2 divides n)
        ==> hilbert_symbol p a (--n) = int_jacobi(a,&p)`,
  ASM_SMT_TAC[CPR_EXACT_DIVISOR; HILBERT_SYMBOL_SYM; SHO_HALF;
    INT_DIVIDES_RNEG]);;

let CPR_JACOBI_SQUARE_CLASS = prove
 (`!p a b e f:int.
        prime p /\ ~(&p divides e) /\ ~(&p divides f) /\
        (a * e pow 2 == b * f pow 2) (mod &p)
        ==> int_jacobi(a,&p) = int_jacobi(b,&p)`,
  ASM_SMT_TAC[INT_JACOBI_CONG; INT_JACOBI_LMUL; INT_POW_2; SHO_JACOBI_POW2]);;

let CPR_HILBERT_EXACT = prove
 (`!p n s e t:int.
        prime p /\ ~(p = 2) /\
        &p divides n /\ ~(&p pow 2 divides n) /\ &p divides s /\
        ~(&p divides e) /\ (n * e pow 2 == t * s) (mod (&p pow 2))
        ==> hilbert_symbol p s (--n) = int_jacobi(t,&p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` CPR_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&p:int`; `n:int`] CPR_EXACT_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  UNDISCH_TAC `(&p:int) divides s` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `((m:int) * e pow 2 == t * u) (mod &p)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `((&p * (m:int)) * e pow 2 == t * &p * u) (mod (&p pow 2))` THEN
    REWRITE_TAC[int_congruent] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:int` THEN UNDISCH_TAC `~(&p:int = &0)` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (t * u:int))` MP_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides m * e pow 2` MP_TAC THENL
     [TNL_INTEGER_TAC;
      ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ] THEN
      ASM_MESON_TAC[INT_PRIME_DIVPOW]];
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; DE_MORGAN_THM] THEN STRIP_TAC] THEN
  REWRITE_TAC[GSYM INT_MUL_RNEG] THEN
  ASM_SIMP_TAC[SHO_BOTH; INT_DIVIDES_RNEG] THEN
  MATCH_MP_TAC CPR_JACOBI_SQUARE_CLASS THEN
  MAP_EVERY EXISTS_TAC [`e:int`; `u:int`] THEN ASM_REWRITE_TAC[] THEN
  TNL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cone class from its definition: the Legendre symbol of B(v,w) if p    *)
(* does not divide it.                                                       *)
(* ------------------------------------------------------------------------- *)

let CPR_CONE_CLASS_GENERIC = prove
 (`!p x y z x' y' z':int.
        ~(&p divides (&4 * x * x' + &2 * y * y' + &16 * z * z'))
        ==> cone_class p (x,y,z) (x',y',z') =
            int_jacobi(&4 * x * x' + &2 * y * y' + &16 * z * z',&p)`,
  SIMP_TAC[cone_class; tunnell_b0;
           INTEGER_RULE `(a:int == &0) (mod n) <=> n divides a`]);;

(* ------------------------------------------------------------------------- *)
(* The primitive part of a nonzero vector at a prime p.                      *)
(* ------------------------------------------------------------------------- *)

let CPR_PRIMITIVE_PART = prove
 (`!p x y z:int.
        prime p /\ ~(x = &0 /\ y = &0 /\ z = &0)
        ==> ?j x1 y1 z1.
              x = &p pow j * x1 /\ y = &p pow j * y1 /\ z = &p pow j * z1 /\
              ~(&p divides x1 /\ &p divides y1 /\ &p divides z1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?M. ~(&p pow M divides (x:int) /\ &p pow M divides (y:int) /\
          &p pow M divides (z:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SHC_POW_NOT_DIVIDES; PRIME_GE_2];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SHC_REMOVE_POWER) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum s = v + w and the difference d = v - w of two vectors of the      *)
(* same norm n: they are orthogonal, Q0(s) + Q0(d) = 4 n, and s is q times   *)
(* a vector u that is not zero modulo p; then u is orthogonal to d and       *)
(* Q0(s) = q^2 Q0(u).                                                        *)
(* ------------------------------------------------------------------------- *)

let CPR_MIDPOINT_REDUCE = prove
 (`!p n x y z x' y' z':int.
        prime p /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(x + x' = &0 /\ y + y' = &0 /\ z + z' = &0)
        ==> ?q u1 u2 u3.
              ~(q = &0) /\
              ~(&p divides u1 /\ &p divides u2 /\ &p divides u3) /\
              (&p divides x + x' /\ &p divides y + y' /\ &p divides z + z'
               ==> &p divides q) /\
              &4 * u1 * (x - x') + &2 * u2 * (y - y') +
              &16 * u3 * (z - z') = &0 /\
              &2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2 =
              q pow 2 * (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2) /\
              &2 * (x - x') pow 2 + (y - y') pow 2 + &8 * (z - z') pow 2 =
              &4 * n - q pow 2 * (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x + x':int`; `y + y':int`; `z + z':int`]
    CPR_PRIMITIVE_PART) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `u1:int`; `u2:int`; `u3:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(&p:int) pow j`; `u1:int`; `u2:int`; `u3:int`] THEN
  SUBGOAL_THEN `~((&p:int) pow j = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INT_POW; INT_DIVIDES_RPOW; INT_DIVIDES_REFL];
    MAP_EVERY UNDISCH_TAC
     [`~((&p:int) pow j = &0)`;
      `(x:int) + x' = &p pow j * u1`; `(y:int) + y' = &p pow j * u2`;
      `(z:int) + z' = &p pow j * u3`;
      `&2 * x pow 2 + y pow 2 + &8 * z pow 2 = (n:int)`;
      `&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = (n:int)`] THEN
    CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`(x:int) + x' = &p pow j * u1`; `(y:int) + y' = &p pow j * u2`;
      `(z:int) + z' = &p pow j * u3`;
      `&2 * x pow 2 + y pow 2 + &8 * z pow 2 = (n:int)`;
      `&2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = (n:int)`] THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Congruences for two vectors v, w of norm n and a prime p of n. A vector   *)
(* of norm n is not zero modulo p if p^2 does not divide n. With s = v + w:  *)
(* B(v,w) = Q0(s) modulo p. If v = l w modulo p, then                        *)
(* Q0(v - l w) = 0 modulo p^2, which is n (l + 1)^2 = l Q0(s) modulo p^2.    *)
(* In the same way, if u = k d modulo p, u is orthogonal to d and            *)
(* Q0(d) = 4 n modulo p^2, then Q0(u) = -4 k^2 n modulo p^2.                 *)
(* ------------------------------------------------------------------------- *)

let CPR_PRIMITIVE = prove
 (`!p n x y z:int.
        ~(p pow 2 divides n) /\ &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n
        ==> ~(p divides x /\ p divides y /\ p divides z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let CPR_B0_CONG = prove
 (`!p n x y z x' y' z':int.
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        p divides n
        ==> (&4 * x * x' + &2 * y * y' + &16 * z * z' ==
             &2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
            (mod p)`,
  CONV_TAC INTEGER_RULE);;

let CPR_CONG_SIMPLE = prove
 (`!p n l x y z x' y' z':int.
        (x == l * x') (mod p) /\ (y == l * y') (mod p) /\
        (z == l * z') (mod p) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n
        ==> (n * (l + &1) pow 2 ==
             l * (&2 * (x + x') pow 2 + (y + y') pow 2 +
                  &8 * (z + z') pow 2))
            (mod (p pow 2))`,
  CONV_TAC INTEGER_RULE);;

let CPR_CONG_CORE = prove
 (`!p n k u1 u2 u3 d1 d2 d3:int.
        (u1 == k * d1) (mod p) /\ (u2 == k * d2) (mod p) /\
        (u3 == k * d3) (mod p) /\
        &4 * u1 * d1 + &2 * u2 * d2 + &16 * u3 * d3 = &0 /\
        (&2 * d1 pow 2 + d2 pow 2 + &8 * d3 pow 2 == &4 * n) (mod (p pow 2))
        ==> (n * (&2 * k) pow 2 ==
             -- &1 * (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2))
            (mod (p pow 2))`,
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The local formula c_p(v,w) = (Q0(v + w),-n)_p at a prime p that divides   *)
(* n exactly, when v + w is not zero modulo p: either p does not divide      *)
(* Q0(v + w), or v and w are proportional modulo p.                          *)
(* ------------------------------------------------------------------------- *)

let CPR_LOCAL_GENERIC = prove
 (`!p n x y z x' y' z':int.
        prime p /\ ~(p = 2) /\ &p divides n /\ ~(&p pow 2 divides n) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(&p divides
          (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2))
        ==> cone_class p (x,y,z) (x',y',z') =
            hilbert_symbol p
             (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
             (--n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&p:int`; `n:int`; `x:int`; `y:int`; `z:int`;
                `x':int`; `y':int`; `z':int`] CPR_B0_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(&p divides (&4 * x * x' + &2 * y * y' + &16 * z * z':int))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN TNL_INTEGER_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[CPR_CONE_CLASS_GENERIC; CPR_HILBERT_UNIT_EXACT;
    INT_JACOBI_CONG]);;

let CPR_LOCAL_SIMPLE = prove
 (`!p n x y z x' y' z':int.
        prime p /\ ~(p = 2) /\ &p divides n /\ ~(&p pow 2 divides n) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(&p divides x + x' /\ &p divides y + y' /\ &p divides z + z') /\
        &p divides
        (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
        ==> cone_class p (x,y,z) (x',y',z') =
            hilbert_symbol p
             (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
             (--n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&p:int`; `n:int`; `x:int`; `y:int`; `z:int`;
                `x':int`; `y':int`; `z':int`] CPR_B0_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&p divides (&4 * x * x' + &2 * y * y' + &16 * z * z':int)`
  ASSUME_TAC THENL
   [TNL_INTEGER_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CPR_PROPORTIONAL) THEN
  ASM_SIMP_TAC[CPR_PRIMITIVE] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TNL_CLASS_PROPORTIONAL; cone_vector; tunnell_q0;
    INT_CONG_0_DIVIDES; CPR_PRIMITIVE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPR_HILBERT_EXACT THEN
  EXISTS_TAC `l + &1:int` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(&p divides x + x' /\ &p divides y + y' /\
        &p divides (z:int) + z')` THEN
    REWRITE_TAC[] THEN TNL_INTEGER_TAC;
    MATCH_MP_TAC CPR_CONG_SIMPLE THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol when v + w is zero modulo p: u is the primitive part   *)
(* of v + w and d = v - w, which is isotropic and not zero modulo p.         *)
(* ------------------------------------------------------------------------- *)

let CPR_LOCAL_CORE = prove
 (`!p n u1 u2 u3 d1 d2 d3:int.
        prime p /\ ~(p = 2) /\ &p divides n /\ ~(&p pow 2 divides n) /\
        ~(&p divides u1 /\ &p divides u2 /\ &p divides u3) /\
        ~(&p divides d1 /\ &p divides d2 /\ &p divides d3) /\
        &4 * u1 * d1 + &2 * u2 * d2 + &16 * u3 * d3 = &0 /\
        (&2 * d1 pow 2 + d2 pow 2 + &8 * d3 pow 2 == &4 * n)
        (mod (&p pow 2))
        ==> hilbert_symbol p
              (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2) (--n) =
            int_jacobi(-- &1,&p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(&p:int) divides (&2 * d1 pow 2 + d2 pow 2 + &8 * d3 pow 2)`
  ASSUME_TAC THENL
   [TNL_INTEGER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * d1 * u1 + &2 * d2 * u2 + &16 * d3 * (u3:int) = &0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&4 * u1 * d1 + &2 * u2 * d2 + &16 * u3 * (d3:int) = &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(&p:int) divides (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2)`
  THENL
   [MP_TAC(SPECL [`p:num`; `u1:int`; `u2:int`; `u3:int`;
                  `d1:int`; `d2:int`; `d3:int`] CPR_PROPORTIONAL) THEN
    ASM_SIMP_TAC[INT_DIVIDES_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CPR_HILBERT_EXACT THEN EXISTS_TAC `&2 * k:int` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; CPR_ODD_PRIME] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~(&p divides u1 /\ &p divides u2 /\ &p divides (u3:int))` THEN
      REWRITE_TAC[] THEN TNL_INTEGER_TAC;
      ASM_SIMP_TAC[CPR_CONG_CORE]];
    ASM_SIMP_TAC[CPR_HILBERT_UNIT_EXACT] THEN
    MP_TAC(SPECL [`p:num`; `d1:int`; `d2:int`; `d3:int`;
                  `u1:int`; `u2:int`; `u3:int`] CPR_ORTHOGONAL_SQUARE) THEN
    ASM_SIMP_TAC[INT_DIVIDES_0] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
     [INT_ARITH `a:int = -- &1 * --a`] THEN
    ASM_SIMP_TAC[INT_JACOBI_LMUL; INT_MUL_RID]]);;

let CPR_LOCAL_ANTIPODAL = prove
 (`!p n x y z x' y' z':int.
        prime p /\ ~(p = 2) /\ &p divides n /\ ~(&p pow 2 divides n) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(x + x' = &0 /\ y + y' = &0 /\ z + z' = &0) /\
        &p divides x + x' /\ &p divides y + y' /\ &p divides z + z'
        ==> cone_class p (x,y,z) (x',y',z') =
            hilbert_symbol p
             (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
             (--n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&p:int`; `n:int`; `x:int`; `y:int`; `z:int`]
    CPR_PRIMITIVE) THEN
  MP_TAC(SPECL [`&p:int`; `n:int`; `x':int`; `y':int`; `z':int`]
    CPR_PRIMITIVE) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `z:int`; `x':int`; `y':int`;
                `z':int`; `-- &1:int`] TNL_CLASS_PROPORTIONAL) THEN
  ASM_SIMP_TAC[cone_vector; tunnell_q0; INT_CONG_0_DIVIDES] THEN
  ANTS_TAC THENL [TNL_INTEGER_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL CPR_MIDPOINT_REDUCE) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HILBERT_SYMBOL_MUL_SQUARE] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPR_LOCAL_CORE THEN
  MAP_EVERY EXISTS_TAC [`x - x':int`; `y - y':int`; `z - z':int`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(&p divides x /\ &p divides y /\ &p divides (z:int))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&p divides &2 * (x:int) /\ &p divides &2 * (y:int) /\
      &p divides &2 * (z:int)`
    MP_TAC THENL
     [POP_ASSUM MP_TAC THEN TNL_INTEGER_TAC;
      ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; CPR_ODD_PRIME]];
    TNL_INTEGER_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The local formula at the primes of n: for a prime p that divides n        *)
(* exactly and two vectors v, w of norm n with v + w not zero,               *)
(* c_p(v,w) = (Q0(v + w),-n)_p.                                              *)
(* ------------------------------------------------------------------------- *)

let CPR_LOCAL = prove
 (`!p n x y z x' y' z':int.
        prime p /\ ~(p = 2) /\ &p divides n /\ ~(&p pow 2 divides n) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(x + x' = &0 /\ y + y' = &0 /\ z + z' = &0)
        ==> cone_class p (x,y,z) (x',y',z') =
            hilbert_symbol p
             (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
             (--n)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `&p divides (x:int) + x' /\ &p divides (y:int) + y' /\
    &p divides (z:int) + z'`
  THENL
   [MATCH_MP_TAC CPR_LOCAL_ANTIPODAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `&p divides
    (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z':int) pow 2)`
  THENL
   [MATCH_MP_TAC CPR_LOCAL_SIMPLE; MATCH_MP_TAC CPR_LOCAL_GENERIC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Away from n: (Q0(v + w),-n)_p = 1 at an odd prime p that does not divide  *)
(* n. If p divides Q0(u), u the primitive part of v + w, then -Q0(v - w) is  *)
(* a square modulo p, and Q0(v - w) = 4 n modulo p.                          *)
(* ------------------------------------------------------------------------- *)

let CPR_AWAY = prove
 (`!p n x y z x' y' z':int.
        prime p /\ ~(p = 2) /\ ~(&p divides n) /\
        &2 * x pow 2 + y pow 2 + &8 * z pow 2 = n /\
        &2 * x' pow 2 + y' pow 2 + &8 * z' pow 2 = n /\
        ~(x + x' = &0 /\ y + y' = &0 /\ z + z' = &0)
        ==> hilbert_symbol p
             (&2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2)
             (--n) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CPR_MIDPOINT_REDUCE) THEN
  ASM_SIMP_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HILBERT_SYMBOL_MUL_SQUARE] THEN
  ASM_CASES_TAC
   `(&p:int) divides (&2 * u1 pow 2 + u2 pow 2 + &8 * u3 pow 2)`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC HILBERT_SYMBOL_UNIT THEN
    ASM_SIMP_TAC[INT_DIVIDES_RNEG]] THEN
  MATCH_MP_TAC CPR_HILBERT_SQUARE_UNIT THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `u1:int`; `u2:int`; `u3:int`;
                `x - x':int`; `y - y':int`; `z - z':int`]
    CPR_ORTHOGONAL_SQUARE) THEN
  ASM_SIMP_TAC[INT_DIVIDES_0] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &2 pow 2 * n` MP_TAC THENL
     [TNL_INTEGER_TAC;
      DISCH_TAC THEN
      MP_TAC(SPECL [`&p:int`; `2`; `n:int`] CPR_POW2_CANCEL) THEN
      ASM_SIMP_TAC[CPR_ODD_PRIME]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CPR_JACOBI_SQUARE_CLASS THEN
  MAP_EVERY EXISTS_TAC [`&2:int`; `&1:int`] THEN
  ASM_SIMP_TAC[SHO_PRIME_NDIV1; CPR_ODD_PRIME] THEN TNL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The place 2. For v = (x,y,z) and w = (x',y',z') with x, x' even, y odd    *)
(* and y = y' modulo 4, the number a = Q0((v + w)/2) = 2 ((x + x')/2)^2 +    *)
(* ((y + y')/2)^2 + 2 (z + z')^2 is odd, 4 a = Q0(v + w), and a = 1 modulo   *)
(* 4 if and only if x/2 + z and x'/2 + z' have the same parity.              *)
(* ------------------------------------------------------------------------- *)

let CPR_DIV_2 = prove
 (`!a b:int. a = &2 * b ==> a div &2 = b`,
  SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ]);;

let CPR_CONG_1_MOD_SQUARE = prove
 (`!n g h:int. (n * g + (n * n) * h + &1 == &1) (mod (n * n)) <=>
               n * n divides n * g`,
  REPEAT GEN_TAC THEN EQ_TAC THEN CONV_TAC INTEGER_RULE);;

let CPR_MIDPOINT = prove
 (`!x y z x' y' z':int.
        (x == &0) (mod &2) /\ (x' == &0) (mod &2) /\
        (y == &1) (mod &2) /\ (y == y') (mod &4)
        ==> ~(y + y' = &0) /\
            &2 * (x + x') pow 2 + (y + y') pow 2 + &8 * (z + z') pow 2 =
            &2 pow 2 *
            (&2 * ((x + x') div &2) pow 2 + ((y + y') div &2) pow 2 +
             &2 * (z + z') pow 2) /\
            ~(&2 divides
              (&2 * ((x + x') div &2) pow 2 + ((y + y') div &2) pow 2 +
               &2 * (z + z') pow 2)) /\
            ((&2 * ((x + x') div &2) pow 2 + ((y + y') div &2) pow 2 +
              &2 * (z + z') pow 2 == &1) (mod &4) <=>
             (&2 divides x div &2 + z <=> &2 divides x' div &2 + z'))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [int_congruent] THEN
  REWRITE_TAC[INT_SUB_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:int` SUBST1_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int` SUBST1_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:int`) (X_CHOOSE_TAC `m:int`)))) THEN
  SUBGOAL_THEN `y:int = &2 * c + &1` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y':int = &2 * (c - &2 * m) + &1` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&2 * a + &2 * b) div &2 = a + b /\ (&2 * a) div &2 = a /\
    (&2 * b) div &2 = b /\
    ((&2 * c + &1) + (&2 * (c - &2 * m) + &1)) div &2 =
    &2 * (c - m) + &1:int`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CPR_DIV_2 THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL; INT_DIVIDES_REFL;
     SJL_TWO_ODD];
    INT_ARITH_TAC;
    REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL; INT_2_DIVIDES_POW;
                INT_DIVIDES_REFL; SJL_TWO_ODD];
    SUBGOAL_THEN
     `&2 * ((a:int) + b) pow 2 + (&2 * (c - m) + &1) pow 2 +
      &2 * (z + z') pow 2 =
      &2 * ((a + b) pow 2 + (z + z') pow 2) +
      (&2 * &2) * ((c - m) * (c - m + &1)) + &1`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    SUBST1_TAC(INT_ARITH `&4:int = &2 * &2`) THEN
    SIMP_TAC[CPR_CONG_1_MOD_SQUARE; INT_DIVIDES_LMUL2_EQ; INT_OF_NUM_EQ;
      ARITH_EQ; INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW] THEN
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The parity e(v) = (-1)^|x/2 + z| as a sign.                               *)
(* ------------------------------------------------------------------------- *)

let CPR_SIGN_POW = prove
 (`!t:int. --(&1:int) pow num_of_int(abs t) =
           if &2 divides t then &1 else --(&1)`,
  ASM_SMT_TAC[INT_POW_NEG; INT_POW_ONE; INT_DIVIDES_RABS; num_divides;
    DIVIDES_2]);;

(* ------------------------------------------------------------------------- *)
(* Numbers congruent to 1 modulo 8: n is odd, and -n is not 1 modulo 4.      *)
(* ------------------------------------------------------------------------- *)

let CPR_ODD_OF_CONG = prove
 (`!n. (n == 1) (mod 8) ==> ODD n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `1`; `8`; `2`] CONG_DIVIDES_MODULUS) THEN
  ASM_REWRITE_TAC[CONG_MOD_2; NUMBER_RULE `2 divides 8`; ARITH_EVEN;
    NOT_EVEN]);;

let CPR_NOT_CONG_1_MOD_4 = prove
 (`!n. (n == 1) (mod 8) ==> ~((--(&n:int) == &1) (mod &4))`,
  GEN_TAC THEN REWRITE_TAC[num_congruent; int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
  SUBGOAL_THEN `&2 * (e + &2 * d) = --(&1:int)` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `(divides) (&2:int)`) THEN
  REWRITE_TAC[INT_2_DIVIDES_MUL; INT_DIVIDES_REFL; INT_DIVIDES_RNEG;
              SJL_TWO_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The local formula in the coordinates of the midpoint: for a prime p of    *)
(* a squarefree n = 1 (mod 8) and v = (x,y,z), w = (x',y',z') of norm n      *)
(* with y = y' modulo 4, c_p(v,w) = (a,-n)_p, a = Q0((v + w)/2).             *)
(* ------------------------------------------------------------------------- *)

let CONE_CLASS_HILBERT = prove
 (`!n p x y z x' y' z'.
        squarefree n /\ (n == 1) (mod 8) /\ prime p /\ p divides n /\
        tunnell_q0 (x,y,z) = &n /\ tunnell_q0 (x',y',z') = &n /\
        (y == y') (mod &4)
        ==> cone_class p (x,y,z) (x',y',z') =
            hilbert_symbol p
              (&2 * ((x + x') div &2) pow 2 + ((y + y') div &2) pow 2 +
               &2 * (z + z') pow 2)
              (-- &n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_VECTORS_1_MOD_8) THEN
  MP_TAC(SPECL [`n:num`; `x':int`; `y':int`; `z':int`]
    TUNNELL_VECTORS_1_MOD_8) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CPR_MIDPOINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tunnell_q0]) THEN
  MP_TAC(SPECL [`p:num`; `&n:int`; `x:int`; `y:int`; `z:int`;
                `x':int`; `y':int`; `z':int`] CPR_LOCAL) THEN
  ASM_SIMP_TAC[HILBERT_SYMBOL_MUL_SQUARE;
    INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; num_divides; SQUAREFREE_PRIME; CPR_ODD_OF_CONG;
    DIVIDES_2]);;

(* ------------------------------------------------------------------------- *)
(* The product formula for (a,-n) with n = 1 (mod 8) and a odd, when the     *)
(* symbol is 1 at the odd primes that do not divide n: the product over the  *)
(* primes of n, the symbol at 2, which is 1 if and only if a = 1 modulo 4    *)
(* (because -n = 7 modulo 8), and the sign at the real place (-1 if and      *)
(* only if a < 0, because -n < 0) have product 1.                            *)
(* ------------------------------------------------------------------------- *)

let CPR_RECIPROCITY = prove
 (`!n a. (n == 1) (mod 8) /\ ~(a = &0) /\ ~(&2 divides a) /\
         (!p. prime p /\ ~(p = 2) /\ ~(p divides n)
              ==> hilbert_symbol p a (-- &n) = &1)
         ==> iproduct {p | prime p /\ p divides n}
                      (\p. hilbert_symbol p a (-- &n)) *
             (if (a == &1) (mod &4) then &1 else -- &1) *
             (if a < &0 then -- &1 else &1) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * a * -- &n:int`; `2`] STL_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[PRIME_2; INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ;
                  ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:int`; `-- &n:int`; `s:num->bool`]
    HILBERT_RECIPROCITY) THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ; INT_NEG_LT0; INT_OF_NUM_LT;
                  LT_NZ] THEN
  SUBGOAL_THEN
   `iproduct s (\p. hilbert_symbol p a (-- &n)) =
    hilbert_symbol 2 a (-- &n) *
    iproduct {p | prime p /\ p divides n}
             (\p. hilbert_symbol p a (-- &n))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iproduct (2 INSERT {p | prime p /\ p divides n})
               (\p. hilbert_symbol p a (-- &n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IPRODUCT_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[INT_DIVIDES_LMUL;
          INT_DIVIDES_RNEG; num_divides];
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS; IPRODUCT_CLAUSES; DIVIDES_2]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HILBERT_SYMBOL_TWO_UNITS; INT_DIVIDES_RNEG; GSYM num_divides;
    DIVIDES_2; NOT_EVEN; CPR_NOT_CONG_1_MOD_4; INT_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The product formula for two vectors whose middle coordinates are          *)
(* congruent modulo 4: a = Q0((v + w)/2) is positive and odd.                *)
(* ------------------------------------------------------------------------- *)

let CPR_PRODUCT_ALIGNED = prove
 (`!n x y z x' y' z'.
        squarefree n /\ (n == 1) (mod 8) /\
        tunnell_q0 (x,y,z) = &n /\ tunnell_q0 (x',y',z') = &n /\
        (y == y') (mod &4)
        ==> cone_character n (x,y,z) (x',y',z') =
            tunnell_parity (x,y,z) * tunnell_parity (x',y',z')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_VECTORS_1_MOD_8) THEN
  MP_TAC(SPECL [`n:num`; `x':int`; `y':int`; `z':int`]
    TUNNELL_VECTORS_1_MOD_8) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 * (x:int) pow 2 + y pow 2 + &8 * z pow 2 = &n /\
    &2 * (x':int) pow 2 + y' pow 2 + &8 * z' pow 2 = &n`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM tunnell_q0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL CPR_MIDPOINT) THEN
  ASM_SIMP_TAC[cone_character; CONE_CLASS_HILBERT] THEN
  ABBREV_TAC
   `a:int = &2 * ((x + x') div &2) pow 2 + ((y + y') div &2) pow 2 +
            &2 * (z + z') pow 2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a:int = &0) /\ ~(a < &0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_0; INT_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CPR_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `&n:int`; `x:int`; `y:int`; `z:int`;
                  `x':int`; `y':int`; `z':int`] CPR_AWAY) THEN
    ASM_SIMP_TAC[GSYM num_divides; HILBERT_SYMBOL_MUL_SQUARE; INT_OF_NUM_EQ;
      ARITH_EQ];
    ASM_SMT_TAC[tunnell_parity; CPR_SIGN_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The product of the Legendre symbols (-1/p) over the primes p of a         *)
(* squarefree n = 1 (mod 8) is 1: the product formula for (-1,-n).           *)
(* ------------------------------------------------------------------------- *)

let CPR_MINUS_ONE = prove
 (`!n. squarefree n /\ (n == 1) (mod 8)
       ==> iproduct {p | prime p /\ p divides n}
                    (\p. int_jacobi(-- &1,&p)) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  MP_TAC(SPECL [`n:num`; `-- &1:int`] CPR_RECIPROCITY) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG; SJL_TWO_ODD; GSYM INT_REM_EQ] THEN
  ASM_SMT_TAC[INT_MUL_RID;
    HILBERT_SYMBOL_UNIT; INT_DIVIDES_RNEG; SHO_PRIME_NDIV1; num_divides;
    IPRODUCT_EQ; CPR_HILBERT_UNIT_EXACT; INT_OF_NUM_POW; DIVIDES_2;
      SQUAREFREE_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Two odd numbers are congruent modulo 4 up to a sign.                      *)
(* ------------------------------------------------------------------------- *)

let CPR_ALIGN = prove
 (`!y y':int. (y == &1) (mod &2) /\ (y' == &1) (mod &2) /\
              ~((y == y') (mod &4))
              ==> (y == --y') (mod &4)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_RULE `(a:int == b) (mod n) <=> n divides (a - b)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `c:int` o REWRITE_RULE[int_divides])
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_divides])
     MP_TAC)) THEN
  SUBGOAL_THEN
   `(y:int) - y' = &2 * (c - d) /\ y - --y' = &2 * ((c + d) + &1)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBST1_TAC(INT_ARITH `&4:int = &2 * &2`) THEN
  SIMP_TAC[INT_DIVIDES_LMUL2_EQ; INT_OF_NUM_EQ; ARITH_EQ; INT_2_DIVIDES_ADD;
    INT_2_DIVIDES_SUB; SJL_TWO_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The product formula. If the middle coordinates of v and w are not         *)
(* congruent modulo 4, replace w = (x',y',z') by (x',-y',z'): the parity     *)
(* does not change, and every c_p(v,w) is multiplied by (-1/p).              *)
(* ------------------------------------------------------------------------- *)

let CONE_PRODUCT_FORMULA = prove
 (`!n v w. squarefree n /\ (n == 1) (mod 8) /\
           tunnell_q0 v = &n /\ tunnell_q0 w = &n
           ==> cone_character n v w = tunnell_parity v * tunnell_parity w`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `x:int`; `y:int`; `z:int`; `x':int`; `y':int`; `z':int`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(y:int == y') (mod &4)` THENL
   [MATCH_MP_TAC CPR_PRODUCT_ALIGNED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tunnell_q0 (x',--y',z') = &n` ASSUME_TAC THENL
   [UNDISCH_TAC `tunnell_q0 (x',y',z') = &n` THEN
    REWRITE_TAC[tunnell_q0; INT_POW_NEG; ARITH_EVEN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `y:int`; `z:int`;
                `x':int`; `--y':int`; `z':int`] CPR_PRODUCT_ALIGNED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[CPR_ALIGN; TUNNELL_VECTORS_1_MOD_8];
    ALL_TAC] THEN
  REWRITE_TAC[tunnell_parity] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `iproduct {p | prime p /\ p divides n}
             (\p. cone_class p (x,y,z) (x',--y',z') *
                  int_jacobi(-- &1,&p))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cone_character] THEN ASM_SMT_TAC[IPRODUCT_EQ; DIVIDES_2;
     CONE_VECTOR_OF_NORM; CONE_CLASS_NEG_Y;
     CONE_CLASS_TRANS];
    ASM_SIMP_TAC[IPRODUCT_MUL; CPR_MINUS_ONE; INT_MUL_RID; cone_character]]);;
