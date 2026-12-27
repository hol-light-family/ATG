(* ========================================================================= *)
(* The coefficients of Tunnell's ternary form and the genus sums of Tian,    *)
(* Yuan and Zhang: for squarefree d = 1 (mod 8), the signed number of the    *)
(* representations of d by 2 x^2 + y^2 + 8 z^2 is 2 * 2^omega(d) times an    *)
(* integer of the parity of the genus sum of d.                              *)
(*                                                                           *)
(* Notation (Congruent/tunnell.ml). Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 is       *)
(* tunnell_q0, s(v) = (-1)^z is tunnell_sign v, e(v) = (-1)^(x/2 + z) is     *)
(* tunnell_parity v, and A(n) = tunnell_sum n is the sum of the s(v) over    *)
(* the set V(n) of the integer vectors v with Q0(v) = n. For odd n it is     *)
(* twice the coefficient of q^n in the form eta(8t) eta(16t) theta(2t) of    *)
(* J. B. Tunnell (that is neither used nor proved here). For an odd prime    *)
(* p, c_p(v,w) = cone_class p v w is the class of two cone vectors modulo    *)
(* p, c_d(v,w) = cone_character d v w is the product of the c_p(v,w) over    *)
(* the primes p of d, and, for a base vector w that is a cone vector at      *)
(* every prime of d,                                                         *)
(*                                                                           *)
(*   T_d(m) = tunnell_twisted_sum d w m,   the sum of c_d(v,w) s(v),         *)
(*   N_d(m) = tunnell_twisted_count d w m, the sum of c_d(v,w),              *)
(*                                                                           *)
(* over the v in V(d m). omega(n) is the number of the primes of n, g(n) =   *)
(* genus_class_number n the number of squares in the ideal class group of    *)
(* Q(sqrt(-n)), and GS(n) = tyz1_genus_sum genus_class_number n the sum,     *)
(* over the finite sets of numbers greater than 1 and congruent to 1         *)
(* modulo 8 with product n, of the products of the g(x), x in the set        *)
(* (Congruent/genussums.ml).                                                 *)
(*                                                                           *)
(* TUNNELL_GENUS_PARITY: for squarefree d = 1 (mod 8) there is an integer    *)
(* l with A(d) = 2 * 2^omega(d) * l and l = GS(d) (mod 2).                   *)
(*                                                                           *)
(* So 2^omega(d) divides the coefficient A(d)/2 of Tunnell's form, and       *)
(* the quotient has the parity of the genus sum. Compare Theorem 1.1 of      *)
(* Tian, Yuan and Zhang: the same congruence for an integer defined by       *)
(* the central value of the L-function of the congruent number curve of      *)
(* d. No L-function of an elliptic curve is used here.                       *)
(*                                                                           *)
(* The proof is an induction on the divisors, from five facts. Let n be      *)
(* squarefree, n = 1 (mod 8); every vector of V(n) has x even and y odd,     *)
(* and is a cone vector at every prime of n.                                 *)
(*                                                                           *)
(*  (Z) T_d(m) = N_d(m) = 0 for odd squarefree d not congruent to 1          *)
(*      modulo 8 (TUNNELL_TWISTED_ZERO, Congruent/tunnell.ml);               *)
(*  (M) 2 T_d(m) = T_d(1) A(m) for squarefree d = 1 (mod 8) and m = 1        *)
(*      (mod 8) (TUNNELL_TWISTED_SUM, Congruent/tunnellprop.ml);             *)
(*  (N) N_d(m) = 0 for these d and m if d > 1 (TUNNELL_TWISTED_COUNT,        *)
(*      Congruent/tunnellprop.ml);                                           *)
(*  (P) c_n(v,w) = e(v) e(w) for v, w in V(n) (CONE_PRODUCT_FORMULA,         *)
(*      Congruent/coneproduct.ml);                                           *)
(*  (E) V(n) has 4 * 2^omega(n) * g(n) elements if n > 1                     *)
(*      (TUNNELL_VECTOR_COUNT, Congruent/threesquares_classes.ml).           *)
(*                                                                           *)
(* The steps, for a base vector w in V(n):                                   *)
(*                                                                           *)
(* - The map r(x,y,z) = (2 z,-y,x/2) is an involution of V(n). It is the     *)
(*   product of the reflections in (2,0,-1) and in (0,1,0), each with the    *)
(*   symbol (-1/p), so it preserves every class c_p(v,w) (TPA_CLASS_SWAP);   *)
(*   it preserves e, and s(r v) = e(v) s(v) (TPA_SWAP). Hence the sum over   *)
(*   V(n) of e(v) c(v) s(v) is the sum of c(v) s(v), for every function c    *)
(*   that is invariant under r: the vectors with e(v) = -1 cancel            *)
(*   (TPA_TYPE_CANCEL).                                                      *)
(* - TUNNELL_TWISTED_ONE: T_d(1) = A(d) for a base vector w in V(d) with     *)
(*   e(w) = 1, by (P) and the cancellation.                                  *)
(* - V(n) has a vector w with e(w) = 1 (TPA_BASE_EXISTS): it is not          *)
(*   empty, as n is a sum of three squares, and if e were -1 on all of       *)
(*   V(n) then N_n(1) would be the number of the elements of V(n) by (P),    *)
(*   against (N).                                                            *)
(* - TUNNELL_TWISTED_SQUARE: 4 T_d(n/d)^2 = A(d)^2 A(n/d)^2 for a divisor    *)
(*   d = 1 (mod 8) of n. By (M), 2 T_d(n/d) = T_d(1) A(n/d), and the         *)
(*   change of the base vector w to a vector u of V(d) with e(u) = 1         *)
(*   multiplies T_d(1) by the sign c_d(u,w) (TPA_CHARACTER_TRANS).           *)
(* - TUNNELL_TWISTED_SYMMETRY: T_(n/d)(d) = T_d(n/d) for d | n, if           *)
(*   e(w) = 1. On V(n), c_d c_(n/d) = c_n = e by (P), so c_(n/d) = e c_d,    *)
(*   and the cancellation applies to c(v) = c_d(v,w).                        *)
(* - TUNNELL_ORTHOGONALITY: the sum over the divisors d of n of T_d(n/d)     *)
(*   is 2^omega(n) G, where G is the sum of the s(v) over the set V+ of      *)
(*   the v in V(n) with c_p(v,w) = 1 for all primes p of n. Indeed the       *)
(*   sum over d of c_d(v,w) is the product over p of 1 + c_p(v,w)            *)
(*   (TPA_ISUM_DIVISORS), which is 2^omega(n) on V+ and 0 elsewhere          *)
(*   (TPA_ORTHOGONALITY).                                                    *)
(* - TUNNELL_PATTERN_COUNT: V+ has 4 g(n) elements if n > 1. This is the     *)
(*   same computation with counts: the terms with d > 1 vanish by (N)        *)
(*   and (Z), and the term d = 1 is given by (E).                            *)
(* - TUNNELL_GENUS_PERIOD: G = 4 g(n) (mod 8) if n > 1 and e(w) = 1. G is    *)
(*   the number of the elements of V+ minus twice the number of those        *)
(*   with z odd. By (P), e = 1 on V+; so r maps the vectors of V+ with z     *)
(*   odd to such vectors, and so does t(x,y,z) = (-x,y,-z), the product      *)
(*   of two reflections with the symbol (-2/p) (TPA_CLASS_NEG_XZ). r         *)
(*   exchanges the vectors with y > 0 and those with y < 0, and t is an      *)
(*   involution without fixed points of those with y > 0. So the number      *)
(*   of the vectors of V+ with z odd is divisible by 4                       *)
(*   (TPA_CARD_DIVISIBLE_4).                                                 *)
(* - TYZ1_GENUS_SUM_RECURSION: for squarefree n > 1 and any function g,      *)
(*   the genus sum GS(n) of g has the parity of                              *)
(*                                                                           *)
(*     [n = 1 (mod 8)] g(n) + the sum of GS(d) GS(n/d) over the divisors     *)
(*     d of n with d = n/d = 1 (mod 8) and 1 < d < n/d.                      *)
(*                                                                           *)
(*   Let q be a prime of n. Sorting the sets with product n by their         *)
(*   member e that q divides: GS(n) is the sum of g(e) GS(n/e) over the      *)
(*   divisors e = 1 (mod 8) of n that q divides (TPA_GENUS_SUM_PRIME).       *)
(*   In the sum over the pairs d, n/d take the member c that q does not      *)
(*   divide (TPA_GENUS_SUM_PAIRS), expand GS(n/c) by this formula and        *)
(*   exchange the summations. The sum becomes the sum over e of g(e)         *)
(*   times the sum of GS(c) GS((n/e)/c) over the divisors c = 1 (mod 8),     *)
(*   c > 1, of n/e; the inner sum has the parity of GS(n/e) if e < n and     *)
(*   is empty if e = n (GSM_SPLIT_ODD of Congruent/genussums.ml). So the     *)
(*   sum over the pairs has the parity of GS(n) - g(n)                       *)
(*   (TPA_GENUS_SUM_EXCHANGE).                                               *)
(* - The induction. A(1) = 2. Let n > 1 and e(w) = 1. In the sum of the      *)
(*   T_d(n/d) over the divisors d of n the terms d = 1 and d = n are         *)
(*   A(n); T_(n/d)(d) = T_d(n/d), and d = n/d does not occur as n is not     *)
(*   a square (TPA_PAIR_SUM); the terms with d not congruent to 1 modulo     *)
(*   8 are 0 by (Z); and for d = 1 (mod 8), 1 < d < n/d, the statement       *)
(*   for d and for n/d and TUNNELL_TWISTED_SQUARE give T_d(n/d) =            *)
(*   2 * 2^omega(n) * t with t = l(d) l(n/d) or -l(d) l(n/d), an integer     *)
(*   of the parity of GS(d) GS(n/d). So, with G = 4 g(n) + 8 j,              *)
(*                                                                           *)
(*     2 A(n) + 4 * 2^omega(n) * (the sum of the t) = 2^omega(n) G,          *)
(*     A(n) = 2 * 2^omega(n) * (g(n) + 2 j - the sum of the t),              *)
(*                                                                           *)
(*   and the last factor has the parity of GS(n) by the recursion.           *)
(*                                                                           *)
(* Sources: Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus points      *)
(* and congruent number problem", Asian J. Math. 21 (2017) (Theorem 1.1      *)
(* and section 2.3: the induction on the factorizations); J. B. Tunnell,     *)
(* "A classical Diophantine problem and modular forms of weight 3/2",        *)
(* Invent. Math. 72 (1983) (the form 2 x^2 + y^2 + 8 z^2).                   *)
(* ========================================================================= *)

needs "Congruent/genussums.ml";;
needs "Congruent/tunnell.ml";;
needs "Congruent/tunnellprop.ml";;
needs "Congruent/coneproduct.ml";;
needs "Congruent/threesquares_classes.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two signs of a vector are 1 or -1. The map (2 x,y,z) -> (2 z,-y,x)    *)
(* preserves the form and the parity e, and multiplies the sign s by e.      *)
(* ------------------------------------------------------------------------- *)

let TPA_SIGN_VALUES = prove
 (`!v. (tunnell_sign v = &1 \/ tunnell_sign v = -- &1) /\
       (tunnell_parity v = &1 \/ tunnell_parity v = -- &1)`,
  REWRITE_TAC[FORALL_PAIR_THM; tunnell_sign; tunnell_parity; CPR_SIGN_POW] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let TPA_SWAP = prove
 (`!x y z. tunnell_q0 (&2 * z,--y,x) = tunnell_q0 (&2 * x,y,z) /\
           tunnell_parity (&2 * z,--y,x) = tunnell_parity (&2 * x,y,z) /\
           tunnell_sign (&2 * z,--y,x) =
           tunnell_parity (&2 * x,y,z) * tunnell_sign (&2 * x,y,z)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tunnell_q0; tunnell_parity; tunnell_sign; CPR_SIGN_POW; INT_DIV_MUL;
    INT_OF_NUM_EQ; ARITH_EQ; INT_2_DIVIDES_ADD] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same map and the map (x,y,z) -> (-x,y,-z) on cone vectors modulo an   *)
(* odd prime p. Each is a product of two reflections with equal symbols:     *)
(* the exchange (2 x,y,z) -> (2 z,y,x) and y -> -y with (-1/p), x -> -x      *)
(* and z -> -z with (-2/p). So neither changes the class relative to a       *)
(* base vector.                                                              *)
(* ------------------------------------------------------------------------- *)

let TPA_CONE_VECTOR_SWAP = prove
 (`!p x y z. prime p /\ ~(p = 2) /\ cone_vector p (&2 * x,y,z)
             ==> cone_vector p (&2 * z,y,x) /\ cone_vector p (&2 * z,--y,x)`,
  ASM_SMT_TAC[cone_vector; tunnell_q0; INT_DIVIDES_RNEG;
    TNL_ODD_PRIME_DIVIDES]);;

let TPA_CONE_VECTOR_NEG = prove
 (`!p x y z. cone_vector p (x,y,z)
             ==> cone_vector p (x,y,--z) /\ cone_vector p (--x,y,--z)`,
  ASM_SIMP_TAC[cone_vector; tunnell_q0; INT_POW_NEG; ARITH_EVEN;
    INT_DIVIDES_RNEG]);;

let TPA_CLASS_SWAP = prove
 (`!p x y z w.
        prime p /\ ~(p = 2) /\ cone_vector p (&2 * x,y,z) /\ cone_vector p w
        ==> cone_class p (&2 * z,--y,x) w = cone_class p (&2 * x,y,z) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPA_CONE_VECTOR_SWAP) THEN
  ASM_SMT_TAC[CONE_CLASS_TRANS; CONE_CLASS_NEG_Y; CONE_CLASS_SWAP]);;

let TPA_CLASS_NEG_XZ = prove
 (`!p x y z w.
        prime p /\ ~(p = 2) /\ cone_vector p (x,y,z) /\ cone_vector p w
        ==> cone_class p (--x,y,--z) w = cone_class p (x,y,z) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPA_CONE_VECTOR_NEG) THEN
  ASM_SMT_TAC[CONE_CLASS_TRANS; CONE_CLASS_NEG_X; CONE_CLASS_NEG_Z]);;

(* ------------------------------------------------------------------------- *)
(* The primes of an odd number are odd and finitely many; 1 has no prime.    *)
(* A divisor d of a squarefree n: d and n/d are squarefree with product      *)
(* n, n/(n/d) = d, and for n = 1 (mod 8) the cofactor n/d is 1 modulo 8      *)
(* if and only if d is. The primes of n are those of d together with         *)
(* those of n/d, and no prime divides both; a prime of n divides exactly     *)
(* one of d, n/d; and n/d = d only for n = 1.                                *)
(* ------------------------------------------------------------------------- *)

let TPA_FINITE_PRIMES = prove
 (`!d. ODD d ==> FINITE {p | prime p /\ p divides d}`,
  ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS]);;

let TPA_PRIMES_1 = prove
 (`{p | prime p /\ p divides 1} = {}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; DIVIDES_ONE] THEN
  MESON_TAC[PRIME_1]);;

let TPA_DIVISOR = prove
 (`!n d. squarefree n /\ d divides n
         ==> squarefree d /\ squarefree(n DIV d) /\
             ~(d = 0) /\ ~(n DIV d = 0) /\
             d * n DIV d = n /\ n DIV d divides n /\ n DIV (n DIV d) = d /\
             (ODD n ==> ODD d /\ ODD(n DIV d)) /\
             ((n == 1) (mod 8)
              ==> ((n DIV d == 1) (mod 8) <=> (d == 1) (mod 8)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `e:num` SUBST1_TAC o GEN_REWRITE_RULE I [divides])) THEN
  REWRITE_TAC[SQUAREFREE_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d * e) DIV d = e /\ (d * e) DIV e = d`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ASM_MESON_TAC[DIV_MULT; MULT_SYM; SQUAREFREE_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[ODD_MULT; SQUAREFREE_IMP_NZ] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SPEC_TAC(`8`,`m:num`) THEN GEN_TAC THEN
  DISCH_TAC THEN EQ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE);;

let TPA_PRIMES_SPLIT = prove
 (`!n d. squarefree n /\ d divides n
         ==> FINITE {p | prime p /\ p divides d} /\
             FINITE {p | prime p /\ p divides (n DIV d)} /\
             DISJOINT {p | prime p /\ p divides d}
                      {p | prime p /\ p divides (n DIV d)} /\
             {p | prime p /\ p divides n} =
             {p | prime p /\ p divides d} UNION
             {p | prime p /\ p divides (n DIV d)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TPA_DIVISOR) THEN
  ASM_SIMP_TAC[FINITE_SPECIAL_DIVISORS] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[coprime; PRIME_1; SQUAREFREE_MUL];
    ASM_SMT_TAC[PRIME_DIVPROD_EQ]]);;

let TPA_OMEGA_SPLIT = prove
 (`!n d. squarefree n /\ d divides n
         ==> CARD {p | prime p /\ p divides n} =
             CARD {p | prime p /\ p divides d} +
             CARD {p | prime p /\ p divides (n DIV d)}`,
  ASM_SMT_TAC[TPA_PRIMES_SPLIT; CARD_UNION; DISJOINT]);;

let TPA_SQUAREFREE_PRIME = prove
 (`!n q a b. squarefree n /\ prime q /\ (a * b) divides n /\ q divides a
             ==> ~(q divides b)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o GEN_REWRITE_RULE I [squarefree]) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    MAP_EVERY UNDISCH_TAC
     [`(q:num) divides b`; `(q:num) divides a`; `(a * b) divides n`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_MESON_TAC[PRIME_1]]);;

let TPA_DIVISOR_PRIME = prove
 (`!n q d. squarefree n /\ prime q /\ q divides n /\ d divides n
           ==> (q divides (n DIV d) <=> ~(q divides d))`,
  REPEAT STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `d:num`; `n DIV d`]
      TPA_SQUAREFREE_PRIME) THEN
    ASM_SIMP_TAC[DIVIDES_REFL; TPA_DIVISOR];
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; TPA_DIVISOR]]);;

let TPA_DIVISOR_NOT_SQUARE = prove
 (`!n d. squarefree n /\ 1 < n /\ d divides n ==> ~(n DIV d = d)`,
  ASM_SMT_TAC[TPA_DIVISOR; squarefree; EXP_2; DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The character modulo d of cone vectors: it is 1 for d = 1, its square     *)
(* is 1, it is transitive, it is invariant under the map (2 x,y,z) ->        *)
(* (2 z,-y,x) of the first argument, and for a divisor d of a squarefree     *)
(* n the character modulo n is the product of those modulo d and n/d. A      *)
(* vector of squarefree norm n is a cone vector at the primes of every       *)
(* divisor of n, and for d | n the twisted sums T_d(n/d), N_d(n/d) are       *)
(* sums over the vectors of norm n.                                          *)
(* ------------------------------------------------------------------------- *)

let TPA_CHARACTER_SQUARE = prove
 (`!d v w. ODD d /\
           (!p. prime p /\ p divides d ==> cone_vector p v /\ cone_vector p w)
           ==> cone_character d v w pow 2 = &1`,
  ASM_SMT_TAC[cone_character; INT_POW_2; IPRODUCT_MUL; TPA_FINITE_PRIMES;
    IPRODUCT_EQ_1; TNL_CLASS_SQUARE; TCU_ODD_PRIME_FACTOR]);;

let TPA_CHARACTER_TRANS = prove
 (`!d u v w.
        ODD d /\
        (!p. prime p /\ p divides d
             ==> cone_vector p u /\ cone_vector p v /\ cone_vector p w)
        ==> cone_character d u w =
            cone_character d u v * cone_character d v w`,
  ASM_SMT_TAC[cone_character; IPRODUCT_MUL; TPA_FINITE_PRIMES; IPRODUCT_EQ;
    CONE_CLASS_TRANS; TCU_ODD_PRIME_FACTOR]);;

let TPA_CHARACTER_SWAP = prove
 (`!d x y z w.
        ODD d /\
        (!p. prime p /\ p divides d
             ==> cone_vector p (&2 * x,y,z) /\ cone_vector p w)
        ==> cone_character d (&2 * z,--y,x) w =
            cone_character d (&2 * x,y,z) w`,
  ASM_SMT_TAC[cone_character; IPRODUCT_EQ; TPA_CLASS_SWAP;
    TCU_ODD_PRIME_FACTOR]);;

let TPA_CHARACTER_SPLIT = prove
 (`!n d v w. squarefree n /\ d divides n
             ==> cone_character n v w =
                 cone_character d v w * cone_character (n DIV d) v w`,
  ASM_SMT_TAC[cone_character; TPA_PRIMES_SPLIT; IPRODUCT_UNION]);;

let TPA_CONE_DIVISOR = prove
 (`!n d w p. squarefree n /\ d divides n /\ tunnell_q0 w = &n /\
             prime p /\ p divides d
             ==> cone_vector p w`,
  ASM_SMT_TAC[CONE_VECTOR_OF_NORM; DIVIDES_TRANS]);;

let TPA_TWISTED_DIV = prove
 (`!n d w. squarefree n /\ d divides n
           ==> tunnell_twisted_sum d w (n DIV d) =
               isum {v | tunnell_q0 v = &n}
                    (\v. cone_character d v w * tunnell_sign v) /\
               tunnell_twisted_count d w (n DIV d) =
               isum {v | tunnell_q0 v = &n} (\v. cone_character d v w)`,
  ASM_SIMP_TAC[TPA_DIVISOR; tunnell_twisted_sum; tunnell_twisted_count]);;

(* ------------------------------------------------------------------------- *)
(* The vectors with e(v) = -1 cancel: for n = 1 (mod 8) and a function c     *)
(* on the vectors of norm n that is invariant under r(x,y,z) =               *)
(* (2 z,-y,x/2), the sum of e(v) c(v) s(v) is the sum of c(v) s(v). The      *)
(* difference of the summands changes its sign under the involution r.       *)
(* ------------------------------------------------------------------------- *)

let TPA_TYPE_CANCEL = prove
 (`!n c. (n == 1) (mod 8) /\
         (!x y z. tunnell_q0 (&2 * x,y,z) = &n
                  ==> c (&2 * z,--y,x) = c (&2 * x,y,z))
         ==> isum {v | tunnell_q0 v = &n}
                  (\v. tunnell_parity v * c v * tunnell_sign v) =
             isum {v | tunnell_q0 v = &n} (\v. c v * tunnell_sign v)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
  SIMP_TAC[GSYM ISUM_SUB; TUNNELL_VECTORS_FINITE] THEN
  MATCH_MP_TAC TNL_ISUM_ODD_INVOLUTION THEN
  EXISTS_TAC
   `\v:int#int#int. &2 * SND(SND v),--(FST(SND v)),FST v div &2` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_VECTORS_1_MOD_8) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[int_congruent; INT_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC) THEN
  SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ; INT_NEG_NEG] THEN
  ASM_SMT_TAC[TPA_SWAP; TPA_SIGN_VALUES]);;

(* ------------------------------------------------------------------------- *)
(* The twisted sum T_d(1) for a base vector of norm d with e = 1, and the    *)
(* symmetry T_(n/d)(d) = T_d(n/d).                                           *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_TWISTED_ONE = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\ tunnell_q0 w = &d /\
         tunnell_parity w = &1
         ==> tunnell_twisted_sum d w 1 = tunnell_sum d`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tunnell_twisted_sum; tunnell_sum; MULT_CLAUSES] THEN
  MP_TAC(SPECL [`d:num`; `\v:int#int#int. &1:int`] TPA_TYPE_CANCEL) THEN
  ASM_REWRITE_TAC[INT_MUL_LID; ETA_AX] THEN ASM_SMT_TAC[ISUM_EQ;
    CONE_PRODUCT_FORMULA]);;

let TUNNELL_TWISTED_SYMMETRY = prove
 (`!n d w. squarefree n /\ (n == 1) (mod 8) /\ d divides n /\
           tunnell_q0 w = &n /\ tunnell_parity w = &1
           ==> tunnell_twisted_sum (n DIV d) w d =
               tunnell_twisted_sum d w (n DIV d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  MP_TAC(SPECL [`n:num`; `n DIV d`; `w:int#int#int`] TPA_TWISTED_DIV) THEN
  MP_TAC(SPEC_ALL TPA_TWISTED_DIV) THEN
  ASM_SIMP_TAC[TPA_DIVISOR] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`n:num`; `\v:int#int#int. cone_character d v w`]
    TPA_TYPE_CANCEL) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TPA_CHARACTER_SWAP; TPA_CONE_DIVISOR; TPA_DIVISOR];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:int#int#int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CONE_PRODUCT_FORMULA) THEN
  MP_TAC(SPEC_ALL TPA_CHARACTER_SPLIT) THEN
  MP_TAC(SPEC_ALL TPA_CHARACTER_SQUARE) THEN
  ASM_SIMP_TAC[TPA_DIVISOR] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[TPA_CONE_DIVISOR]; ALL_TAC] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* A number n = 1 (mod 8) is a sum of three squares, one of them odd and     *)
(* the two others congruent modulo 4; so it has the form Q0(v). For          *)
(* squarefree n there is such a v with e(v) = 1: otherwise all characters    *)
(* c_n(v,w) of the vectors of norm n would be 1 by the product formula,      *)
(* and the twisted count N_n(1), which is 0, would be their number.          *)
(* ------------------------------------------------------------------------- *)

let TPA_VECTOR_EXISTS = prove
 (`!n. (n == 1) (mod 8) ==> ?v. tunnell_q0 v = &n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` TSC_THREE_SQUARES_EXISTS) THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `4`; `2`] (NUMBER_RULE
     `!n d e. (n == 1) (mod (d * e)) ==> (n == 1) (mod d)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TSC_SQUARES_MOD_8) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; tunnell_q0] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o GEN_REWRITE_RULE I [int_congruent] o
    check ((=) `&4:int` o rand o rand o concl)) THENL
   [MAP_EVERY EXISTS_TAC [`c + &2 * d:int`; `a:int`; `d:int`];
    MAP_EVERY EXISTS_TAC [`a + &2 * d:int`; `b:int`; `d:int`];
    MAP_EVERY EXISTS_TAC [`b + &2 * d:int`; `c:int`; `d:int`]] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let TPA_BASE_EXISTS = prove
 (`!n. squarefree n /\ (n == 1) (mod 8)
       ==> ?w. tunnell_q0 w = &n /\ tunnell_parity w = &1`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 1` THENL
   [EXISTS_TAC `(&0:int,&1:int,&0:int)` THEN
    ASM_REWRITE_TAC[tunnell_q0; tunnell_parity; CPR_SIGN_POW] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_IMP_NZ;
                  ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` TPA_VECTOR_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:int#int#int`) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  SUBGOAL_THEN
   `tunnell_twisted_count n u 1 = &(CARD {v | tunnell_q0 v = &n})`
  ASSUME_TAC THENL
   [REWRITE_TAC[tunnell_twisted_count; MULT_CLAUSES] THEN
    TRANS_TAC EQ_TRANS `isum {v | tunnell_q0 v = &n} (\v. &1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ; CONE_PRODUCT_FORMULA; TPA_SIGN_VALUES];
      SIMP_TAC[ISUM_CONST; TUNNELL_VECTORS_FINITE; INT_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(1 == 1) (mod 8)` ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `u:int#int#int`; `1`] TUNNELL_TWISTED_COUNT) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; CONE_VECTOR_OF_NORM; CARD_EQ_0;
    TUNNELL_VECTORS_FINITE; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The square of T_d(n/d) for a divisor d = 1 (mod 8) of n.                  *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_TWISTED_SQUARE = prove
 (`!n d w. squarefree n /\ (n == 1) (mod 8) /\ d divides n /\
           (d == 1) (mod 8) /\ tunnell_q0 w = &n
           ==> tunnell_twisted_sum d w (n DIV d) pow 2 * &4 =
               tunnell_sum d pow 2 * tunnell_sum (n DIV d) pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  MP_TAC(SPECL [`d:num`; `w:int#int#int`; `n DIV d`] TUNNELL_TWISTED_SUM) THEN
  ASM_SIMP_TAC[TPA_CONE_DIVISOR; TPA_DIVISOR] THEN
  MP_TAC(SPEC `d:num` TPA_BASE_EXISTS) THEN ASM_SIMP_TAC[TPA_DIVISOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int#int#int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`d:num`; `u:int#int#int`] TUNNELL_TWISTED_ONE) THEN
  ASM_SIMP_TAC[TPA_DIVISOR] THEN
  SUBGOAL_THEN
   `tunnell_twisted_sum d w 1 =
    cone_character d u w * tunnell_twisted_sum d u 1`
  SUBST1_TAC THENL
   [REWRITE_TAC[tunnell_twisted_sum; MULT_CLAUSES; GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:int#int#int` THEN
    ASM_SMT_TAC[TPA_CHARACTER_TRANS; CONE_VECTOR_OF_NORM;
      TPA_CONE_DIVISOR; TPA_DIVISOR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `u:int#int#int`; `w:int#int#int`]
    TPA_CHARACTER_SQUARE) THEN
  ASM_SIMP_TAC[TPA_CONE_DIVISOR] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[CONE_VECTOR_OF_NORM; TPA_DIVISOR]; ALL_TAC] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality. A product of factors 1 + a(p) over a finite set is the     *)
(* sum over its subsets of the products of the a(p); for squarefree n the    *)
(* subsets of the set of the primes of n are the sets of the primes of       *)
(* the divisors of n; and if all a(p) are 1 or -1, the product is            *)
(* 2^(number of factors) or 0 according as all a(p) are 1 or not. So the     *)
(* sum over d | n of the sums of c_d(v,w) f(v) over the vectors of norm n    *)
(* is 2^omega(n) times the sum of f over the v whose classes c_p(v,w)        *)
(* are 1 at all primes p of n.                                               *)
(* ------------------------------------------------------------------------- *)

let TPA_IPRODUCT_ADD_1 = prove
 (`!(a:A->int) s.
        FINITE s
        ==> iproduct s (\p. &1 + a p) =
            isum {t | t SUBSET s} (\t. iproduct t a)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[POWERSET_CLAUSES; ISUM_SING; IPRODUCT_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `isum ({t | t SUBSET s} UNION
          IMAGE (\t. (x:A) INSERT t) {t | t SUBSET s})
         (\t. iproduct t a) =
    isum {t | t SUBSET s} (\t. iproduct t a) +
    isum (IMAGE (\t. (x:A) INSERT t) {t | t SUBSET s})
         (\t. iproduct t (a:A->int))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_UNION THEN
    ASM_SIMP_TAC[FINITE_POWERSET; FINITE_IMAGE; DISJOINT; EXTENSION; IN_INTER;
      NOT_IN_EMPTY; IN_IMAGE; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (IMAGE (\t. (x:A) INSERT t) {t | t SUBSET s})
         (\t. iproduct t (a:A->int)) =
    a x * isum {t | t SUBSET s} (\t. iproduct t a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ISUM_IMAGE; ISUM_LMUL; o_DEF; ISUM_EQ;
     FINITE_SUBSET; IPRODUCT_CLAUSES];
    INT_ARITH_TAC]);;

let TPA_ISUM_DIVISORS = prove
 (`!a n. squarefree n
         ==> isum {d | d divides n}
                  (\d. iproduct {p | prime p /\ p divides d} a) =
             iproduct {p | prime p /\ p divides n} (\p. &1 + a p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_SIMP_TAC[TPA_IPRODUCT_ADD_1; FINITE_SPECIAL_DIVISORS] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\d. {p | prime p /\ p divides d}`; `\U. nproduct U (\p:num. p)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `U:num->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL SNC_PRIME_SUPPORT) THEN ASM_SMT_TAC[FINITE_SUBSET;
      FINITE_SPECIAL_DIVISORS; SQUAREFREE_DIVIDES];
    ASM_SMT_TAC[SQUAREFREE_DIVISOR; SQUAREFREE_EXPAND; DIVIDES_TRANS]]);;

let TPA_IPRODUCT_SIGNS = prove
 (`!(a:A->int) s.
        FINITE s /\ (!p. p IN s ==> a p = &1 \/ a p = -- &1)
        ==> iproduct s (\p. &1 + a p) =
            if !p. p IN s ==> a p = &1 then &2 pow CARD s else &0`,
  ASM_SMT_TAC[IPRODUCT_EQ; IPRODUCT_CONST; IPRODUCT_EQ_0]);;

let TPA_ORTHOGONALITY = prove
 (`!n w f.
        squarefree n /\ ODD n /\ tunnell_q0 w = &n
        ==> isum {d | d divides n}
                 (\d. isum {v | tunnell_q0 v = &n}
                           (\v. cone_character d v w * f v)) =
            &2 pow CARD {p | prime p /\ p divides n} *
            isum {v | tunnell_q0 v = &n /\
                      !p. prime p /\ p divides n ==> cone_class p v w = &1}
                 f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS; TUNNELL_VECTORS_FINITE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ISUM_RMUL; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `{v | tunnell_q0 v = &n /\
         !p. prime p /\ p divides n ==> cone_class p v w = &1} =
    {v | v IN {v | tunnell_q0 v = &n} /\
         !p. prime p /\ p divides n ==> cone_class p v w = &1}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `v:int#int#int` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[cone_character; TPA_ISUM_DIVISORS] THEN
  MP_TAC(ISPECL [`\p. cone_class p v w`; `{p | prime p /\ p divides n}`]
    TPA_IPRODUCT_SIGNS) THEN
  ASM_SMT_TAC[TPA_FINITE_PRIMES; CONE_CLASS_VALUES;
    TCU_ODD_PRIME_FACTOR; CONE_VECTOR_OF_NORM]);;

let TUNNELL_ORTHOGONALITY = prove
 (`!n w. squarefree n /\ (n == 1) (mod 8) /\ tunnell_q0 w = &n
         ==> isum {d | d divides n} (\d. tunnell_twisted_sum d w (n DIV d)) =
             &2 pow CARD {p | prime p /\ p divides n} *
             isum {v | tunnell_q0 v = &n /\
                       !p. prime p /\ p divides n ==> cone_class p v w = &1}
                  tunnell_sign`,
  ASM_SIMP_TAC[CPR_ODD_OF_CONG; TPA_ORTHOGONALITY; TPA_TWISTED_DIV]);;

let TUNNELL_PATTERN_COUNT = prove
 (`!n w. squarefree n /\ (n == 1) (mod 8) /\ 1 < n /\ tunnell_q0 w = &n
         ==> CARD {v | tunnell_q0 v = &n /\
                       !p. prime p /\ p divides n ==> cone_class p v w = &1} =
             4 * genus_class_number n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPECL [`n:num`; `w:int#int#int`; `\v:int#int#int. &1:int`]
    TPA_ORTHOGONALITY) THEN
  ASM_REWRITE_TAC[INT_MUL_RID] THEN
  SUBGOAL_THEN
   `isum {d | d divides n}
         (\d. isum {v | tunnell_q0 v = &n} (\v. cone_character d v w)) =
    &(CARD {v | tunnell_q0 v = &n})`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum {1}
           (\d. isum {v | tunnell_q0 v = &n} (\v. cone_character d v w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN
      REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; IN_SING; DIVIDES_1] THEN
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TPA_TWISTED_DIV) THEN
      ASM_SMT_TAC[TPA_DIVISOR; TUNNELL_TWISTED_COUNT; TPA_CONE_DIVISOR;
        TUNNELL_TWISTED_ZERO];
      SIMP_TAC[ISUM_SING; TTH_CONE_CHARACTER_1; ISUM_CONST;
               TUNNELL_VECTORS_FINITE; INT_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {v | tunnell_q0 v = &n /\
                !p. prime p /\ p divides n ==> cone_class p v w = &1}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TUNNELL_VECTORS_FINITE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_CONST; TUNNELL_VECTOR_COUNT; INT_MUL_RID] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[ARITH_RULE `4 * a * g = a * 4 * g`; EQ_MULT_LCANCEL;
              EXP_EQ_0; ARITH_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus period. A sum of signs over a finite set is its number of       *)
(* elements minus twice the number of the elements with sign -1. A           *)
(* finite set with an involution r that exchanges a property P and its       *)
(* negation, and an involution t without fixed points that preserves P,      *)
(* has a number of elements divisible by 4. A vector (x,y,z) of norm n       *)
(* whose classes relative to w are 1 at all primes of n, e(w) = 1, has       *)
(* y not 0, x even and x/2 = z modulo 2; the maps (2 x,y,z) ->               *)
(* (2 z,-y,x) and (x,y,z) -> (-x,y,-z) preserve the set of these vectors.    *)
(* ------------------------------------------------------------------------- *)

let TPA_ISUM_SIGN = prove
 (`!(P:A->bool) s.
        FINITE s
        ==> isum s (\v. if P v then &1 else -- &1) =
            &(CARD s) - &2 * &(CARD {v | v IN s /\ ~P v})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\v:A. if P v then &1 else -- &1:int) =
    (\v. &1 - &2 * (if ~P v then &1 else &0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB; ISUM_CONST; ISUM_LMUL; GSYM ISUM_RESTRICT_SET;
               FINITE_RESTRICT; INT_MUL_RID]);;

let TPA_CARD_DIVISIBLE_4 = prove
 (`!(r:A->A) t P s.
        FINITE s /\
        (!v. v IN s ==> r v IN s /\ r(r v) = v /\ (P(r v) <=> ~P v)) /\
        (!v. v IN s
             ==> t v IN s /\ t(t v) = v /\ ~(t v = v) /\ (P(t v) <=> P v))
        ==> 4 divides CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(s:A->bool) = CARD {v | v IN s /\ P v} + CARD {v | v IN s /\ ~P v}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_UNION_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {v:A | v IN s /\ ~P v} = CARD {v | v IN s /\ P v}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
    ASM_SMT_TAC[FINITE_RESTRICT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:A->A`; `{v:A | v IN s /\ P v}`]
    INVOLUTION_EVEN_NOFIXPOINTS) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; EVEN_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[divides] THEN EXISTS_TAC `k:num` THEN ARITH_TAC);;

let TPA_PATTERN_TYPE = prove
 (`!n w x y z.
        squarefree n /\ (n == 1) (mod 8) /\
        tunnell_q0 w = &n /\ tunnell_parity w = &1 /\
        tunnell_q0 (x,y,z) = &n /\
        (!p. prime p /\ p divides n ==> cone_class p (x,y,z) w = &1)
        ==> ~(y = &0) /\
            ?a. x = &2 * a /\ (&2 divides a <=> &2 divides z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_VECTORS_1_MOD_8) THEN
  ASM_SMT_TAC[int_congruent; CONE_PRODUCT_FORMULA;
    cone_character; IPRODUCT_EQ_1; tunnell_parity; CPR_SIGN_POW;
    INT_2_DIVIDES_ADD]);;

let TPA_PATTERN_SWAP = prove
 (`!n w x y z.
        squarefree n /\ ODD n /\ tunnell_q0 w = &n /\
        tunnell_q0 (&2 * x,y,z) = &n /\
        (!p. prime p /\ p divides n ==> cone_class p (&2 * x,y,z) w = &1)
        ==> tunnell_q0 (&2 * z,--y,x) = &n /\
            (!p. prime p /\ p divides n
                 ==> cone_class p (&2 * z,--y,x) w = &1)`,
  ASM_SMT_TAC[TPA_SWAP; TPA_CLASS_SWAP; TCU_ODD_PRIME_FACTOR;
    CONE_VECTOR_OF_NORM]);;

let TPA_PATTERN_NEG = prove
 (`!n w x y z.
        squarefree n /\ ODD n /\ tunnell_q0 w = &n /\
        tunnell_q0 (x,y,z) = &n /\
        (!p. prime p /\ p divides n ==> cone_class p (x,y,z) w = &1)
        ==> tunnell_q0 (--x,y,--z) = &n /\
            (!p. prime p /\ p divides n
                 ==> cone_class p (--x,y,--z) w = &1)`,
  ASM_SMT_TAC[tunnell_q0; TPA_CLASS_NEG_XZ;
    TCU_ODD_PRIME_FACTOR; CONE_VECTOR_OF_NORM]);;

let TUNNELL_GENUS_PERIOD = prove
 (`!n w. squarefree n /\ (n == 1) (mod 8) /\ 1 < n /\ tunnell_q0 w = &n /\
         tunnell_parity w = &1
         ==> (isum {v | tunnell_q0 v = &n /\
                        !p. prime p /\ p divides n ==> cone_class p v w = &1}
                   tunnell_sign ==
              &4 * &(genus_class_number n)) (mod &8)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  ABBREV_TAC
   `s = {v | tunnell_q0 v = &n /\
             !p. prime p /\ p divides n ==> cone_class p v w = &1}` THEN
  SUBGOAL_THEN `FINITE(s:int#int#int->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TUNNELL_VECTORS_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(s:int#int#int->bool) = 4 * genus_class_number n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TUNNELL_PATTERN_COUNT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tunnell_sign =
    \v:int#int#int. if &2 divides SND(SND v) then &1 else -- &1:int`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; tunnell_sign; CPR_SIGN_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TPA_ISUM_SIGN] THEN
  MP_TAC(ISPECL
   [`\v:int#int#int. &2 * SND(SND v),--(FST(SND v)),FST v div &2`;
    `\v:int#int#int. --(FST v),FST(SND v),--(SND(SND v))`;
    `\v:int#int#int. &0 < FST(SND v)`;
    `{v:int#int#int | v IN s /\ ~(&2 divides SND(SND v))}`]
   TPA_CARD_DIVISIBLE_4) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    REWRITE_TAC[int_congruent; GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `-- &k:int` THEN INT_ARITH_TAC] THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `z:int`] THEN
  ASM_SMT_TAC[TPA_PATTERN_TYPE; INT_DIV_MUL; TPA_PATTERN_SWAP;
    TPA_PATTERN_NEG; INT_DIVIDES_RNEG;
    INT_DIVIDES_0]);;

(* ------------------------------------------------------------------------- *)
(* The genus sum of a squarefree n sorted by the factor that a prime q of    *)
(* n divides. A prime that divides a product over a finite set divides a     *)
(* member; exactly one member e of a set with product n is divisible by      *)
(* q, the product of the other members is n/e, and q divides none of         *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TPA_PRIME_DIVIDES_NPRODUCT = prove
 (`!q s. FINITE s /\ prime q /\ q divides nproduct s (\x. x)
         ==> ?x. x IN s /\ q divides x`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; NPRODUCT_CLAUSES; DIVIDES_ONE;
    PRIME_1; PRIME_DIVPROD_EQ]);;

let TPA_FACTOR_REST = prove
 (`!n q e t x.
        squarefree n /\ prime q /\ e divides n /\ q divides e /\
        FINITE t /\ nproduct t (\x. x) = n DIV e /\ x IN t
        ==> ~(q divides x)`,
  ASM_SMT_TAC[TPA_SQUAREFREE_PRIME; DIVIDES_DIVIDES_DIV_EQ;
    TZG_DIVIDES_NPRODUCT]);;

let TPA_GENUS_SUM_PRIME = prove
 (`!g n q. squarefree n /\ prime q /\ q divides n
           ==> tyz1_genus_sum g n =
               nsum {e | e divides n /\ q divides e /\ (e == 1) (mod 8)}
                    (\e. g e * tyz1_genus_sum g (n DIV e))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  REWRITE_TAC[tyz1_genus_sum; GSYM NSUM_LMUL] THEN
  MP_TAC(ISPECL
   [`{e | e divides n /\ q divides e /\ (e == 1) (mod 8)}`;
    `\e. {s | FINITE s /\
              (!x. x IN s ==> 1 < x /\ (x == 1) (mod 8)) /\
              nproduct s (\x. x) = n DIV e}`;
    `\(e:num) (s:num->bool). (g:num->num) e * nproduct s g`]
   NSUM_NSUM_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GSM_FINITE_DIVISORS] THEN
    ASM_SMT_TAC[GSM_INDEX_FINITE; GSM_DIV_NZ];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_EQ_GENERAL THEN
  EXISTS_TAC `\p:num#(num->bool). FST p INSERT SND p` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM;
              EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:num->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL TPA_PRIME_DIVIDES_NPRODUCT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`e:num`; `s DELETE (e:num)`] THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INSERT_DELETE] THEN
      MP_TAC(ISPECL [`\x:num. x`; `s:num->bool`; `e:num`]
        NPRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `1 < e ==> ~(e = 0)`]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT] THEN CONV_TAC NUMBER_RULE;
      MAP_EVERY X_GEN_TAC
       [`e:num`; `t:num->bool`; `e':num`; `t':num->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `q:num`; `e:num`; `t:num->bool`]
        TPA_FACTOR_REST) THEN
      MP_TAC(SPECL [`n:num`; `q:num`; `e':num`; `t':num->bool`]
        TPA_FACTOR_REST) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TPA_FACTOR_REST; NPRODUCT_CLAUSES; FINITE_INSERT;
    TPA_DIVISOR; DIVIDES_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The recursion for the parity of the genus sum. Write U for                *)
(* tyz1_genus_sum g. The sum of U(c) U(n/c) over the divisors c = 1          *)
(* (mod 8), c > 1, of n that q does not divide is, by the formula for        *)
(* U(n/c) and an exchange of the summations, the sum over the divisors       *)
(* e = 1 (mod 8) of n that q divides of g(e) times the sum of                *)
(* U(c) U((n/e)/c) over the divisors c = 1 (mod 8), c > 1, of n/e; the       *)
(* inner sum has the parity of U(n/e) if e < n and is 0 if e = n. For        *)
(* n = 1 (mod 8) the divisors c are in bijection with the pairs d < n/d      *)
(* of complementary divisors 1 modulo 8: c is the member of the pair         *)
(* that q does not divide.                                                   *)
(* ------------------------------------------------------------------------- *)

let TPA_GENUS_SUM_EXCHANGE = prove
 (`!g n q. squarefree n /\ prime q /\ q divides n
           ==> (ODD(nsum {c | c divides n /\ (c == 1) (mod 8) /\ 1 < c /\
                              ~(q divides c)}
                         (\c. tyz1_genus_sum g c *
                              tyz1_genus_sum g (n DIV c))) <=>
                ODD(nsum {e | e divides n /\ q divides e /\
                              (e == 1) (mod 8) /\ ~(e = n)}
                         (\e. g e * tyz1_genus_sum g (n DIV e))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:num->num`; `tyz1_genus_sum g`; `\c:num. ~(q divides c)`;
    `\e:num. q divides e /\ (e == 1) (mod 8)`; `n:num`]
   GSM_EXCHANGE_ODD) THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC TPA_GENUS_SUM_PRIME THEN
    ASM_SIMP_TAC[TPA_DIVISOR_PRIME] THEN
    ASM_MESON_TAC[SQUAREFREE_DIVISOR; DIVIDES_DIV_SELF];
    ASM_MESON_TAC[TPA_SQUAREFREE_PRIME; MULT_SYM]]);;

let TPA_GENUS_SUM_PAIRS = prove
 (`!g n q. squarefree n /\ (n == 1) (mod 8) /\ 1 < n /\
           prime q /\ q divides n
           ==> nsum {d | d divides n /\ (d == 1) (mod 8) /\ 1 < d /\
                         (n DIV d == 1) (mod 8) /\ d < n DIV d}
                    (\d. tyz1_genus_sum g d * tyz1_genus_sum g (n DIV d)) =
               nsum {c | c divides n /\ (c == 1) (mod 8) /\ 1 < c /\
                         ~(q divides c)}
                    (\c. tyz1_genus_sum g c * tyz1_genus_sum g (n DIV c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\d. if q divides d then n DIV d else d`;
    `\c. if c < n DIV c then c else n DIV c`] THEN
  ASM_SMT_TAC[TPA_DIVISOR; TPA_DIVISOR_PRIME;
    DIVIDES_LE; PRIME_GE_2]);;

let TYZ1_GENUS_SUM_RECURSION = prove
 (`!g n. squarefree n /\ 1 < n
         ==> (ODD(tyz1_genus_sum g n) <=>
              ODD((if (n == 1) (mod 8) then g n else 0) +
                  nsum {d | d divides n /\ (d == 1) (mod 8) /\ 1 < d /\
                            (n DIV d == 1) (mod 8) /\ d < n DIV d}
                       (\d. tyz1_genus_sum g d *
                            tyz1_genus_sum g (n DIV d))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_CASES_TAC `(n == 1) (mod 8)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `tyz1_genus_sum g n = 0` SUBST1_TAC THENL
     [ASM_MESON_TAC[TYZ1_GENUS_SUM_SUPPORT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{d | d divides n /\ (d == 1) (mod 8) /\ 1 < d /\
           (n DIV d == 1) (mod 8) /\ d < n DIV d} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      UNDISCH_TAC `~((n == 1) (mod 8))` THEN REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL TPA_DIVISOR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o el 4 o CONJUNCTS) THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!d e m. (d == 1) (mod m) /\ (e == 1) (mod m)
                ==> (d * e == 1) (mod m)`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NSUM_CLAUSES; ADD_CLAUSES]]] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN
  ANTS_TAC THENL [UNDISCH_TAC `1 < n` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TPA_GENUS_SUM_PAIRS; TPA_GENUS_SUM_EXCHANGE; ODD_ADD;
    TPA_GENUS_SUM_PRIME] THEN
  MP_TAC(ISPECL
   [`\e. g e * tyz1_genus_sum g (n DIV e)`;
    `{e | e divides n /\ q divides e /\ (e == 1) (mod 8)}`; `n:num`]
   NSUM_DELETE) THEN
  ASM_SIMP_TAC[GSM_FINITE_DIVISORS; IN_ELIM_THM; DIVIDES_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[DIV_REFL; TYZ1_GENUS_SUM_1; MULT_CLAUSES; ODD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_DELETE; IN_ELIM_THM; CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The vectors of norm 1 are (0,1,0) and (0,-1,0), and A(1) = 2.             *)
(* ------------------------------------------------------------------------- *)

let TPA_SUM_1 = prove
 (`tunnell_sum 1 = &2`,
  SIMP_TAC[tunnell_sum; TPR_VECTORS_1; ISUM_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; tunnell_sign; CPR_SIGN_POW;
    INT_DIVIDES_0] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Congruences: a sum of integers congruent to natural numbers; numbers      *)
(* of equal parity; products and their negatives modulo 2. A sum over        *)
(* the divisors of a squarefree n > 1 of a function invariant under          *)
(* d -> n/d is twice the sum over the divisors d < n/d. The arithmetic       *)
(* of the last step of the induction.                                        *)
(* ------------------------------------------------------------------------- *)

let TPA_ISUM_CONG_NSUM = prove
 (`!(t:A->int) c m s.
        FINITE s /\ (!x. x IN s ==> (t x == &(c x)) (mod m))
        ==> (isum s t == &(nsum s c)) (mod m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; FORALL_IN_INSERT;
           GSYM INT_OF_NUM_ADD] THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  TNL_INTEGER_TAC);;

let TPA_PARITY_CONG = prove
 (`!a b. (ODD a <=> ODD b) ==> (&a:int == &b) (mod &2)`,
  REWRITE_TAC[GSYM num_congruent; CONG_MOD_2; GSYM NOT_ODD] THEN
  CONV_TAC TAUT);;

let TPA_CONG_MUL_2 = prove
 (`!x y a b:int.
        (x == a) (mod &2) /\ (y == b) (mod &2)
        ==> (x * y == a * b) (mod &2) /\ (--(x * y) == a * b) (mod &2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `d:int`) (X_CHOOSE_TAC `e:int`)) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `a * e + b * d + &2 * d * e:int`;
    EXISTS_TAC `--(a * b) - (a * e + b * d + &2 * d * e):int`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let TPA_PAIR_SUM = prove
 (`!n (f:num->int).
        squarefree n /\ 1 < n /\ (!d. d divides n ==> f(n DIV d) = f d)
        ==> isum {d | d divides n} f =
            &2 * isum {d | d divides n /\ d < n DIV d} f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN
   `{d | d divides n} =
    {d | d divides n /\ d < n DIV d} UNION {d | d divides n /\ n DIV d < d}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TPA_DIVISOR_NOT_SQUARE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSM_FINITE_DIVISORS; DISJOINT; EXTENSION; IN_INTER;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[LT_ANTISYM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(INT_ARITH `b:int = a ==> a + b = &2 * a`) THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\d. n DIV d`; `\d. n DIV d`] THEN
  ASM_SMT_TAC[TPA_DIVISOR]);;

let TPA_PARITY_ARITH = prove
 (`!p G X A S g j a b N h:int.
        S - N = &2 * a /\ h - (g + N) = &2 * b /\ G - &4 * g = &8 * j /\
        p * G = &2 * X /\ X - A = &2 * p * S
        ==> ?l. A = &2 * p * l /\ ?d. l - h = &2 * d`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `g + &2 * j - S:int` THEN CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    EXISTS_TAC `j - a - N - b:int` THEN REPEAT(POP_ASSUM MP_TAC) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem, by induction on d. For n > 1 and a base vector w of norm     *)
(* n with e(w) = 1, tw d denotes T_d(n/d).                                   *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_GENUS_PARITY = prove
 (`!d. squarefree d /\ (d == 1) (mod 8)
       ==> ?l:int. tunnell_sum d =
                   &2 * &2 pow CARD {p | prime p /\ p divides d} * l /\
                   (l == &(tyz1_genus_sum genus_class_number d)) (mod &2)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [EXISTS_TAC `&1:int` THEN
    ASM_REWRITE_TAC[TPA_SUM_1; TYZ1_GENUS_SUM_1; TPA_PRIMES_1;
                    CARD_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN `1 < n` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(n = 0)`; `~(n = 1)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CPR_ODD_OF_CONG) THEN
  MP_TAC(SPEC `n:num` TPA_BASE_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int#int#int` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `tw = \d. tunnell_twisted_sum d w (n DIV d)` THEN
  SUBGOAL_THEN `!d. d divides n ==> (tw:num->int) (n DIV d) = tw d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TPA_DIVISOR; TUNNELL_TWISTED_SYMMETRY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tw:num->int) 1 = tunnell_sum n` ASSUME_TAC THENL
   [EXPAND_TAC "tw" THEN
    REWRITE_TAC[DIV_1; tunnell_twisted_sum; tunnell_sum; MULT_CLAUSES;
                TTH_CONE_CHARACTER_1; INT_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d divides n /\ ~((d == 1) (mod 8)) ==> (tw:num->int) d = &0`
  (LABEL_TAC "Z") THENL
   [ASM_SMT_TAC[TPA_DIVISOR; TUNNELL_TWISTED_ZERO; TPA_CONE_DIVISOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d divides n /\ (d == 1) (mod 8) /\ 1 < d /\ d < n DIV d
        ==> ?t. (tw:num->int) d =
                &2 * &2 pow CARD {p | prime p /\ p divides n} * t /\
                (t == &(tyz1_genus_sum genus_class_number d *
                        tyz1_genus_sum genus_class_number (n DIV d)))
                (mod &2)`
  MP_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `d < n /\ n DIV d < n` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TPA_DIVISOR];
      ALL_TAC] THEN
    REMOVE_THEN "IH" (fun th ->
      MP_TAC(SPEC `n DIV d` th) THEN MP_TAC(SPEC `d:num` th)) THEN
    ASM_SIMP_TAC[TPA_DIVISOR] THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:int` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `l2:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL TUNNELL_TWISTED_SQUARE) THEN
    ASM_SIMP_TAC[TPA_OMEGA_SPLIT; INT_POW_ADD] THEN
    EXPAND_TAC "tw" THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INT_RING
     `(x:int) pow 2 * &4 = (&2 * p1 * l1) pow 2 * (&2 * p2 * l2) pow 2
      ==> x = &2 * (p1 * p2) * (l1 * l2) \/
          x = &2 * (p1 * p2) * --(l1 * l2)`)) THEN
    ASM_SMT_TAC[INT_OF_NUM_MUL; TPA_CONG_MUL_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->int` (LABEL_TAC "T") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ABBREV_TAC `k = CARD {p | prime p /\ p divides n}` THEN
  ABBREV_TAC
   `P = {d | d divides n /\ (d == 1) (mod 8) /\ 1 < d /\
             (n DIV d == 1) (mod 8) /\ d < n DIV d}` THEN
  SUBGOAL_THEN `FINITE(P:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[GSM_FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN P
        ==> (tw:num->int) d = &2 * &2 pow k * t d /\
            (t d == &(tyz1_genus_sum genus_class_number d *
                      tyz1_genus_sum genus_class_number (n DIV d)))
            (mod &2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isum ({d | d divides n /\ d < n DIV d} DELETE 1) (tw:num->int) =
    isum P tw`
  MP_TAC THENL
   [MATCH_MP_TAC ISUM_SUPERSET THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DELETE] THEN ASM_SMT_TAC[TPA_DIVISOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum P (tw:num->int) = &2 * &2 pow k * isum P t`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ISUM_LMUL; ISUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_DELETE; GSM_FINITE_DIVISORS; IN_ELIM_THM; DIVIDES_1;
    DIV_1] THEN
  MP_TAC(SPECL [`n:num`; `tw:num->int`] TPA_PAIR_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TUNNELL_ORTHOGONALITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_GENUS_PERIOD) THEN
  ASM_REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`genus_class_number`; `n:num`] TYZ1_GENUS_SUM_RECURSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TPA_PARITY_CONG) THEN
  MP_TAC(ISPECL
   [`t:num->int`;
    `\d. tyz1_genus_sum genus_class_number d *
         tyz1_genus_sum genus_class_number (n DIV d)`;
    `&2:int`; `P:num->bool`] TPA_ISUM_CONG_NSUM) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[int_congruent; GSYM INT_OF_NUM_ADD] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  ASM_SIMP_TAC[TPA_PARITY_ARITH]);;
