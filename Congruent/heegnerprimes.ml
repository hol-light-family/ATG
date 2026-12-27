(* ========================================================================= *)
(* Ideals of prime norm in the orders of Q(sqrt(-N)), the sublattice a P of  *)
(* prime index of an invertible ideal a, and the neighbours of a Heegner     *)
(* point at a prime.                                                         *)
(*                                                                           *)
(* Let N be squarefree, n > 0, and let O_n = Z + Z t be the order of         *)
(* conductor n of Q(sqrt(-N)) (conductor_order (imq_field N) n); let p be a  *)
(* prime that does not divide n.                                             *)
(*                                                                           *)
(* - An ideal P of O_n of norm p is a prime ideal, it is invertible, and     *)
(*   for every invertible ideal a the lattice a P is a sublattice of index p *)
(*   of a (IMQ_ORDER_PRIME_SUBLATTICE).                                      *)
(* - If moreover p is prime to 2 N, an ideal P of norm p is different from   *)
(*   its complex conjugate cnj(P), P cnj(P) = (p), and P, cnj(P) are the     *)
(*   only ideals of norm p (IMQ_ORDER_PRIME_SPLIT).                          *)
(* - Let N = 7 (mod 8), n odd, p odd, P an ideal of norm p, and let z be a   *)
(*   point of (O_n, pp^k, c) in the sense of heegner_tau, c a class of the   *)
(*   Picard group of O_n. Then one of the p + 1 points p z, (z + i) / p      *)
(*   (i < p) is a point of (O_n, pp^k, c [P]): the point of the pair of      *)
(*   sublattices (a P, b P) of the pair (a, b) = (pp^k b, b) of z. For that  *)
(*   point and every ideal a of the class c the quotient of the              *)
(*   discriminants Delta(a) / Delta(a P) of the two lattices is              *)
(*   Delta(z) / Delta(p z), respectively p^12 Delta(z) / Delta((z + i) / p)  *)
(*   (HEEGNER_TAU_PRIME).                                                    *)
(*                                                                           *)
(* The proofs rest on two facts. The norm is the index and is multiplicative *)
(* on invertible ideals. With t^2 = b t - c, an ideal of norm p is a         *)
(* lattice Z p + Z (t + r) with r^2 + b r + c = 0 (mod p).                   *)
(*                                                                           *)
(* Sources: B. H. Gross, "Heegner points on X_0(N)" (the action of the       *)
(* ideals of prime norm on the points of an order); D. A. Cox, "Primes of    *)
(* the form x^2 + n y^2" (orders of imaginary quadratic fields, ideals       *)
(* prime to the conductor); S. Lang, "Elliptic Functions" (lattices with     *)
(* complex multiplication, sublattices of prime index).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 24 theorems of this file are kept.  *)

needs "Congruent/heegnertau.ml";;
needs "Congruent/imqpicard.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An ideal P of norm p, p a prime not dividing the conductor: it contains   *)
(* p, so it is invertible, and the quotient by it has p elements, so it is   *)
(* a maximal ideal. The norm of m a is m^2 times the norm of a.              *)
(* ------------------------------------------------------------------------- *)

let HPRIME_NORM_PRIME = prove
 (`!N n p P.
        squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,n) /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p
        ==> Cx(&p) IN P /\
            prime_ideal (conductor_order (imq_field N) n) P /\
            invertible_ideal (conductor_order (imq_field N) n) P`,
  ASM_SMT_TAC[IMQ_ORDER_IDEAL_NORM; MAXIMAL_IMP_PRIME_IDEAL;
    IDEAL_NORM_PRIME_IMP_MAXIMAL; IMQ_ORDER_INVERTIBLE_COPRIME]);;

let HPRIME_NORM_SCALE = prove
 (`!N n m a.
        squarefree N /\ ~(n = 0) /\ ~(m = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) a
        ==> ideal_norm (conductor_order (imq_field N) n)
              (IMAGE (\x. Cx(&m) * x) a) =
            m EXP 2 * ideal_norm (conductor_order (imq_field N) n) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INVERTIBLE_IDEAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[GSYM IMQO_PROD_SCALE; IMQO_RING] THEN
  ASM_SMT_TAC[IMQ_ORDER_IDEAL_NORM_MUL; INVERTIBLE_IDEAL_PRINCIPAL;
    IMQ_ORDER_CLAUSES; IMQO_RING; REAL_OF_NUM_EQ;
    IMQ_ORDER_IDEAL_NORM_PRINCIPAL; COMPLEX_NORM_CX; REAL_OF_NUM_POW]);;

(* ------------------------------------------------------------------------- *)
(* For an invertible ideal a the lattice a P is a sublattice of index p of   *)
(* a: it contains p a, and it is neither a nor p a, because the norms of     *)
(* a P, a, p a are N(a) p, N(a), N(a) p^2.                                   *)
(* ------------------------------------------------------------------------- *)

let IMQ_ORDER_PRIME_SUBLATTICE = prove
 (`!N n p a P.
      squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,n) /\
      invertible_ideal (conductor_order (imq_field N) n) a /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p
      ==> prime_ideal (conductor_order (imq_field N) n) P /\
          invertible_ideal (conductor_order (imq_field N) n) P /\
          cyclic_sublattice p
            (ideal_prod (conductor_order (imq_field N) n) a P) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HPRIME_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `a:complex->bool`] HTAU_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n) a P`] HTAU_IDEAL) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `a:complex->bool`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_NORM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `a:complex->bool`]
    IMQ_ORDER_IDEAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[CYCLIC_SUBLATTICE_PRIME; IDEAL_PROD_SUBSET_LEFT;
    RING_IDEAL_IMP_SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    ASM_SMT_TAC[COMPLEX_MUL_SYM; HTAU_MUL_IN_PROD];
    ASM_SMT_TAC[EQ_MULT_LCANCEL; PRIME_1];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `p:num`; `a:complex->bool`]
      HPRIME_NORM_SCALE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `a * p = p EXP 2 * a <=> a * p = a * p * p`]
      THEN
    ASM_SMT_TAC[EQ_MULT_LCANCEL; PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* The order as Z + Z t with t^2 = b t - c, b and c integers: the conjugate  *)
(* of t is b - t and the discriminant b^2 - 4 c is -n^2 N or -4 n^2 N.       *)
(* ------------------------------------------------------------------------- *)

let HPRIME_STRUCTURE = prove
 (`!N n. squarefree N /\ ~(n = 0)
         ==> ?t (b:int) (c:int).
                ring_carrier (conductor_order (imq_field N) n) =
                period_lattice (Cx(&1)) t /\
                ~(Im t = &0) /\
                t pow 2 = Cx(real_of_int b) * t - Cx(real_of_int c) /\
                cnj t = Cx(real_of_int b) - t /\
                (b pow 2 - &4 * c = --(&n pow 2 * &N) \/
                 b pow 2 - &4 * c = --(&4 * &n pow 2 * &N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_SIMP_TAC[IMQ_ORDER_CARRIER] THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `Cx(&n) * (if (N == 3) (mod 4)
               then (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)
               else ii * Cx(sqrt(&N)))`] IMQP_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `Cx(&n) * (if (N == 3) (mod 4)
              then (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)
              else ii * Cx(sqrt(&N)))` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  SUBGOAL_THEN `Cx(sqrt(&N)) pow 2 = Cx(&N)` ASSUME_TAC THENL
   [SIMP_TAC[GSYM CX_POW; SQRT_POW_2; REAL_POS];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `?m. N + 1 = 4 * m` (X_CHOOSE_TAC `m:num`) THENL
     [UNDISCH_TAC `(N == 3) (mod 4)` THEN REWRITE_TAC[CONG] THEN
      DISCH_TAC THEN EXISTS_TAC `N DIV 4 + 1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`&n:int`; `&n pow 2 * &m:int`] THEN
    REWRITE_TAC[int_of_num_th; int_mul_th; int_pow_th; CX_MUL; CX_POW; CNJ_MUL;
      CNJ_DIV; CNJ_ADD; CNJ_CX; CNJ_II] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `Cx(&N) = Cx(&4) * Cx(&m) - Cx(&1)` MP_TAC THENL
       [ASM_SMT_TAC[CX_MUL; CX_SUB];
        UNDISCH_TAC `Cx(sqrt(&N)) pow 2 = Cx(&N)` THEN
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING];
      CONV_TAC COMPLEX_FIELD;
      DISJ1_TAC THEN
      SUBGOAL_THEN `&N + &1:int = &4 * &m` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL];
        CONV_TAC INT_RING]];
    MAP_EVERY EXISTS_TAC [`&0:int`; `&n pow 2 * &N:int`] THEN
    REWRITE_TAC[int_of_num_th; int_mul_th; int_pow_th; CX_MUL; CX_POW; CNJ_MUL;
      CNJ_CX; CNJ_II] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `Cx(sqrt(&N)) pow 2 = Cx(&N)` THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING;
      DISJ2_TAC THEN CONV_TAC INT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The lattices Z p + Z (t + r), r an integer: the integers in such a        *)
(* lattice are the multiples of p; it depends on r modulo p only; its        *)
(* conjugate is Z p + Z (t - b - r).                                         *)
(* ------------------------------------------------------------------------- *)

let HPRIME_INTEGER_IN = prove
 (`!t p r m.
        ~(Im t = &0)
        ==> (Cx(real_of_int m) IN
             period_lattice (Cx(&p)) (t + Cx(real_of_int r)) <=>
             &p divides m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; lattice_point] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `Im` th)) THEN
    REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_MUL_RZERO; REAL_ADD_LID;
                REAL_ADD_RID] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[REAL_ENTIRE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; GSYM CX_MUL; CX_INJ] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_mul_th; GSYM int_eq] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC [`d:int`; `&0:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let HPRIME_LATTICE_BASIS = prove
 (`!t p r. ~(p = 0) /\ ~(Im t = &0)
           ==> lattice_basis (Cx(&1)) t /\
               lattice_basis (Cx(&p)) (t + Cx(real_of_int r))`,
  ASM_SIMP_TAC[lattice_basis; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; IM_DIV_CX;
    IM_ADD; IM_CX; REAL_ADD_RID; real_div; REAL_ENTIRE;
    REAL_INV_EQ_0]);;

let HPRIME_LATTICE_SHIFT = prove
 (`!t p r s.
        &p divides (s - r)
        ==> period_lattice (Cx(&p)) (t + Cx(real_of_int s)) =
            period_lattice (Cx(&p)) (t + Cx(real_of_int r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (MP_TAC o MATCH_MP (INT_ARITH
   `s - r:int = p * d ==> s = r + d * p`))) THEN
  ASM_SMT_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL;
    COMPLEX_ADD_ASSOC; IMQP_PERIOD_LATTICE_SHIFT]);;

let HPRIME_LATTICE_CNJ = prove
 (`!t p r (b:int).
        cnj t = Cx(real_of_int b) - t
        ==> IMAGE cnj (period_lattice (Cx(&p)) (t + Cx(real_of_int r))) =
            period_lattice (Cx(&p)) (t + Cx(real_of_int(--b - r)))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LPAIR_CNJ; CNJ_ADD; CNJ_CX] THEN
  SUBGOAL_THEN
   `Cx(real_of_int b) - t + Cx(real_of_int r) =
    --(t + Cx(real_of_int(--b - r)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_sub_th; int_neg_th; CX_SUB; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[PERIOD_LATTICE_NEG_BASIS]]);;

(* ------------------------------------------------------------------------- *)
(* An ideal P of norm p, p prime, is a lattice Z p + Z (t + r) with p        *)
(* dividing r^2 + b r + c: P has a basis a, b0 + e t with a e = p, and       *)
(* a = 1 would put 1 into P; then r^2 + b r + c is an integer of P.          *)
(* ------------------------------------------------------------------------- *)

let HPRIME_NORM_BASIS = prove
 (`!N n p P t (b:int) (c:int).
        squarefree N /\ ~(n = 0) /\ prime p /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p /\
        ring_carrier (conductor_order (imq_field N) n) =
        period_lattice (Cx(&1)) t /\
        ~(Im t = &0) /\
        t pow 2 = Cx(real_of_int b) * t - Cx(real_of_int c)
        ==> ?r. P = period_lattice (Cx(&p)) (t + Cx(real_of_int r)) /\
                &p divides (r pow 2 + b * r + c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`] HTAU_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IMQO_RING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`t:complex`; `p:num`; `&0:int`] HPRIME_LATTICE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(CONJUNCT2(SPECL [`Cx(&1)`; `t:complex`]
    PERIOD_LATTICE_BASIS)) THEN
  MP_TAC(ISPECL [`Cx(&1)`; `t:complex`; `P:complex->bool`; `p:num`]
    COMPLEX_SUBLATTICE_BASIS) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b0:num`; `e:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Cx(&1)`; `t:complex`; `a:num`; `b0:num`; `e:num`]
    IMQO_HERMITE_INDEX) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `P:complex->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `(s:(complex->bool)->bool) HAS_SIZE k`)
        o concl)) THEN
  REWRITE_TAC[HAS_SIZE; IMP_IMP] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[]
   `(f /\ k = p) /\ (f /\ k = (m:num)) ==> m = p`)) THEN
  SUBGOAL_THEN `a = 1 /\ e = p \/ a = p /\ e = 1` MP_TAC THENL
   [UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `a:num` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[divides]; ALL_TAC] THEN
    STRIP_TAC THENL
     [ASM_SMT_TAC[];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `a * e = (p:num)` THEN
      ASM_REWRITE_TAC[ARITH_RULE `p * e = p <=> p * e = p * 1`;
                      EQ_MULT_LCANCEL]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [SUBGOAL_THEN `Cx(&1) IN P` ASSUME_TAC THENL
     [ASM_SMT_TAC[PERIOD_LATTICE_BASIS];
      ALL_TAC] THEN
    SUBGOAL_THEN `P = period_lattice (Cx(&1)) t` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_SMT_TAC[IDEAL_NORM_CARRIER; PRIME_1];
    SUBGOAL_THEN `period_lattice (Cx(&p)) (t + Cx(&b0)) = P` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `P:complex->bool`)) THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    EXISTS_TAC `&b0:int` THEN ASM_REWRITE_TAC[int_of_num_th] THEN
    MP_TAC(SPECL [`t:complex`; `p:num`; `&b0:int`;
                  `&b0 pow 2 + b * &b0 + c:int`] HPRIME_INTEGER_IN) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `Cx(real_of_int(&b0 pow 2 + b * &b0 + c)) =
      Cx(real_of_int(b + &b0)) * (t + Cx(&b0)) - t * (t + Cx(&b0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
                  CX_ADD; CX_MUL; CX_POW] THEN
      UNDISCH_TAC `t pow 2 = Cx(real_of_int b) * t - Cx(real_of_int c)` THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SMT_TAC[PERIOD_LATTICE_BASIS]]);;

(* ------------------------------------------------------------------------- *)
(* For a prime p prime to 2 n N the congruence r^2 + b r + c = 0 (mod p)     *)
(* has a solution exactly if the discriminant, hence -N, is a square modulo  *)
(* p; and p does not divide the discriminant.                                *)
(* ------------------------------------------------------------------------- *)

let HPRIME_RESIDUE = prove
 (`!p n N (b:int) (c:int).
        prime p /\ coprime(p,2 * n * N) /\
        (b pow 2 - &4 * c = --(&n pow 2 * &N) \/
         b pow 2 - &4 * c = --(&4 * &n pow 2 * &N))
        ==> ((?r:int. &p divides (r pow 2 + b * r + c)) <=>
             (?y:int. (y pow 2 == -- &N) (mod &p))) /\
            ~(&p divides (b pow 2 - &4 * c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_RMUL; num_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((&p:int) divides &1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&p:int`; `&n:int`] (INTEGER_RULE
   `!p a:int. coprime(p,a) ==> ?x. (a * x == &1) (mod p)`)) THEN
  MP_TAC(SPECL [`&p:int`; `&2:int`] (INTEGER_RULE
   `!p a:int. coprime(p,a) ==> ?x. (a * x == &1) (mod p)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int` (LABEL_TAC "h")) THEN
  DISCH_THEN(X_CHOOSE_THEN `n':int` (LABEL_TAC "n'")) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (LABEL_TAC "disc")) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_TAC `r:int`) THEN
      EXISTS_TAC `(&2 * r + b) * n':int` THEN
      POP_ASSUM MP_TAC THEN USE_THEN "disc" MP_TAC THEN
      USE_THEN "n'" MP_TAC THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
      EXISTS_TAC `(&n * y - b) * h:int` THEN
      POP_ASSUM MP_TAC THEN USE_THEN "disc" MP_TAC THEN
      USE_THEN "h" MP_TAC THEN CONV_TAC INTEGER_RULE];
    MP_TAC(SPECL [`&p:int`; `&n:int`; `&N:int`] (INTEGER_RULE
     `!p n N:int. coprime(p,n) /\ coprime(p,N) /\ p divides (n pow 2 * N)
                  ==> p divides &1`)) THEN
    ASM_REWRITE_TAC[];
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_TAC `r:int`) THEN
      EXISTS_TAC `(&2 * r + b) * n' * h:int` THEN
      POP_ASSUM MP_TAC THEN USE_THEN "disc" MP_TAC THEN
      USE_THEN "n'" MP_TAC THEN USE_THEN "h" MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
      EXISTS_TAC `(&2 * &n * y - b) * h:int` THEN
      POP_ASSUM MP_TAC THEN USE_THEN "disc" MP_TAC THEN
      USE_THEN "h" MP_TAC THEN CONV_TAC INTEGER_RULE];
    MP_TAC(SPECL [`&p:int`; `&2 * &n:int`; `&N:int`] (INTEGER_RULE
     `!p n N:int. coprime(p,n) /\ coprime(p,N) /\ p divides (n pow 2 * N)
                  ==> p divides &1`)) THEN
    ASM_REWRITE_TAC[INT_ARITH
     `(&2 * n) pow 2 * N:int = &4 * n pow 2 * N`] THEN
    MATCH_MP_TAC(TAUT `a ==> ~(a /\ b) ==> ~b`) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p a b:int. coprime(p,a) /\ coprime(p,b) ==> coprime(p,a * b)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Ideals of norm p for p prime to 2 n N. Such an ideal P = Z p + Z (t + r)  *)
(* is different from its conjugate Z p + Z (t - b - r), as p does not divide *)
(* b + 2 r, whose square is the discriminant modulo p; and another ideal     *)
(* Z p + Z (t + s) of norm p has (s - r) (s + b + r) = 0 (mod p), so it is P *)
(* or cnj(P).                                                                *)
(* ------------------------------------------------------------------------- *)

let IMQ_ORDER_PRIME_SPLIT = prove
 (`!N n p P.
      squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,2 * n * N) /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p
      ==> ~(IMAGE cnj P = P) /\
          ideal_prod (conductor_order (imq_field N) n) P (IMAGE cnj P) =
          ideal_generated (conductor_order (imq_field N) n) {Cx(&p)} /\
          (!Q. ring_ideal (conductor_order (imq_field N) n) Q /\
               ~(Q = {Cx(&0)}) /\
               ideal_norm (conductor_order (imq_field N) n) Q = p
               ==> Q = P \/ Q = IMAGE cnj P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p:num,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p,2 * n * N)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HPRIME_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL HPRIME_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex` (X_CHOOSE_THEN `b:int`
   (X_CHOOSE_THEN `c:int` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL HPRIME_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL HPRIME_NORM_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  ASM_SIMP_TAC[HPRIME_LATTICE_CNJ] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((&p:int) divides b pow 2 - &4 * c)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p b c r:int.
        p divides (--b - &2 * r) /\ p divides (r pow 2 + b * r + c)
        ==> p divides (b pow 2 - &4 * c)`) THEN
    EXISTS_TAC `r:int` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`t:complex`; `p:num`; `r:int`; `--b - &2 * r:int`]
      HPRIME_INTEGER_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `Cx(real_of_int(--b - &2 * r)) =
      (t + Cx(real_of_int(--b - r))) - (t + Cx(real_of_int r))`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_sub_th; int_neg_th; int_mul_th; int_of_num_th;
                  CX_SUB; CX_NEG; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SMT_TAC[PERIOD_LATTICE_SUB; PERIOD_LATTICE_BASIS];
    X_GEN_TAC `Q:complex->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `p:num`; `Q:complex->bool`;
                  `t:complex`; `b:int`; `c:int`] HPRIME_NORM_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN `&p divides (s - r) \/ &p divides (s - (--b - r))`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM PRIME_INT_DIVPROD_EQ] THEN
      MAP_EVERY UNDISCH_TAC
       [`(&p:int) divides s pow 2 + b * s + c`;
        `(&p:int) divides r pow 2 + b * r + c`] THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[HPRIME_LATTICE_SHIFT]]]);;

(* ------------------------------------------------------------------------- *)
(* Homothetic ideals: if j and u j are ideals, u a complex number, then      *)
(* (u j) k = u (j k) (multiply by a nonzero w of j: w and u w are in the     *)
(* order). Hence Delta(a) / Delta(a P) is the same for all ideals a of one   *)
(* class, Delta being homogeneous of degree -12.                             *)
(* ------------------------------------------------------------------------- *)

let HPRIME_PROD_SCALE_ORDER = prove
 (`!N n w j k.
        w IN ring_carrier (conductor_order (imq_field N) n) /\
        ring_ideal (conductor_order (imq_field N) n) j /\
        ring_ideal (conductor_order (imq_field N) n) k
        ==> ideal_prod (conductor_order (imq_field N) n)
              (IMAGE (\x. w * x) j) k =
            IMAGE (\x. w * x)
              (ideal_prod (conductor_order (imq_field N) n) j k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `w:complex`;
    `ideal_prod (conductor_order (imq_field N) n) j k`] IMQO_PROD_SCALE) THEN
  ASM_SMT_TAC[IMQO_PROD_SCALE; RING_IDEAL_IDEAL_PROD; IDEAL_PROD_ASSOC;
    RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_SUBSET]);;

let HPRIME_PROD_SCALE = prove
 (`!N n u j k.
        ring_ideal (conductor_order (imq_field N) n) j /\ ~(j = {Cx(&0)}) /\
        ring_ideal (conductor_order (imq_field N) n) k /\
        ring_ideal (conductor_order (imq_field N) n) (IMAGE (\x. u * x) j)
        ==> ideal_prod (conductor_order (imq_field N) n)
              (IMAGE (\x. u * x) j) k =
            IMAGE (\x. u * x)
              (ideal_prod (conductor_order (imq_field N) n) j k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:complex->bool`; `Cx(&0)`] HTAU_NONZERO_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `w IN ring_carrier (conductor_order (imq_field N) n) /\
    u * w IN ring_carrier (conductor_order (imq_field N) n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `IMAGE (\x. u * x) (j:complex->bool)`]
      HTAU_IDEAL) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!f:complex->complex.
        (!x y. f x = f y ==> x = y) /\ IMAGE f s = IMAGE f t ==> s = t`) THEN
  EXISTS_TAC `\x:complex. w * x` THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN UNDISCH_TAC `~(w = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM HPRIME_PROD_SCALE_ORDER] THEN
  SUBGOAL_THEN
   `!s. IMAGE (\x. w * x) (IMAGE (\x. u * x) s) =
        IMAGE (\x:complex. (u * w) * x) s`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[GSYM HPRIME_PROD_SCALE_ORDER]]);;

let HPRIME_DELTA_CLASS = prove
 (`!N n a a' P.
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) a /\
        a' IN ideal_class (conductor_order (imq_field N) n) a /\
        invertible_ideal (conductor_order (imq_field N) n) P
        ==> lattice_delta a' /
            lattice_delta
             (ideal_prod (conductor_order (imq_field N) n) a' P) =
            lattice_delta a /
            lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IDEAL_CLASS]) THEN
  REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o CONJUNCT1)))) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `a:complex->bool`; `a':complex->bool`]
    IMQ_ORDER_IDEAL_CLASS) THEN
  ASM_SIMP_TAC[HTAU_INVERTIBLE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:complex` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INVERTIBLE_IDEAL_IMP_RING_IDEAL o
    check ((=) `P:complex->bool` o rand o concl)) THEN
  ASM_SIMP_TAC[HPRIME_PROD_SCALE; HTAU_INVERTIBLE] THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n) a P`]
    HTAU_INVERTIBLE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_PROD; HTAU_INVERTIBLE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LATTICE_DELTA_SCALE; HTAU_INVERTIBLE] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(v = Cx(&0)) /\ ~(y = Cx(&0)) ==> (v * x) / (v * y) = x / y`) THEN
  ASM_SIMP_TAC[LATTICE_DELTA_NONZERO; COMPLEX_INV_EQ_0;
               COMPLEX_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A point of the pair (pp^k b P, b P) is a point of (O_n, pp^k, [pp^k b]    *)
(* [P]).                                                                     *)
(* ------------------------------------------------------------------------- *)

let HPRIME_TAU_CLASS = prove
 (`!N n k b P w.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        invertible_ideal (conductor_order (imq_field N) n) b /\
        invertible_ideal (conductor_order (imq_field N) n) P /\
        lattice_pair_tau (2 EXP k)
          (ideal_prod (conductor_order (imq_field N) n)
            (ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k) b) P)
          (ideal_prod (conductor_order (imq_field N) n) b P) w
        ==> heegner_tau N n k
              (group_mul (picard_group(conductor_order (imq_field N) n))
                (ideal_class (conductor_order (imq_field N) n)
                  (ideal_prod (conductor_order (imq_field N) n)
                    (ideal_pow (conductor_order (imq_field N) n)
                               (heegner_pp N n) k) b))
                (ideal_class (conductor_order (imq_field N) n) P))
              w`,
  ASM_SMT_TAC[HTAU_CLASS_PROD; PICARD_GROUP_MUL;
    heegner_tau; IDEAL_PROD_ASSOC; RING_IDEAL_IDEAL_POW; HTAU_INVERTIBLE;
      INVERTIBLE_IDEAL_PROD; IMQ_ORDER_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The neighbour of a Heegner point at an ideal P of norm p. Let z be the    *)
(* point of the pair (a, b), a = pp^k b = s (Z z + Z), b = s (Z z + Z /      *)
(* 2^k). The lattices a P and b P are sublattices of index p of a and of b   *)
(* with a P contained in b P, so the pair (a P, b P) has the point p z or    *)
(* one of the points (z + i) / p, with a P = s (Z p z + Z), respectively     *)
(* a P = s (Z (z + i) + Z p), which gives Delta(a) / Delta(a P).             *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_PRIME = prove
 (`!N n k c z p P.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\ prime p /\
      coprime(p,2 * n) /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z
      ==> heegner_tau N n k
            (group_mul (picard_group(conductor_order (imq_field N) n)) c
                       (ideal_class (conductor_order (imq_field N) n) P))
            (Cx(&p) * z) /\
          (!a. a IN c
               ==> lattice_delta a /
                   lattice_delta
                    (ideal_prod (conductor_order (imq_field N) n) a P) =
                   modular_discriminant z /
                   modular_discriminant(Cx(&p) * z)) \/
          (?i. i < p /\
               heegner_tau N n k
                 (group_mul (picard_group(conductor_order (imq_field N) n)) c
                            (ideal_class (conductor_order (imq_field N) n) P))
                 ((z + Cx(&i)) / Cx(&p)) /\
               (!a. a IN c
                    ==> lattice_delta a /
                        lattice_delta
                         (ideal_prod (conductor_order (imq_field N) n) a P) =
                        Cx(&p) pow 12 * modular_discriminant z /
                        modular_discriminant((z + Cx(&i)) / Cx(&p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `coprime(p:num,n) /\ coprime(p,2 EXP k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p,2 * n)` THEN
    SIMP_TAC[COPRIME_RMUL; COPRIME_REXP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HPRIME_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL HTAU_TAU_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b:complex->bool`]
    HTAU_CLASS_PROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `c:(complex->bool)->bool`)) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `p:num`;
    `ideal_prod (conductor_order (imq_field N) n)
      (ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k) b`;
    `P:complex->bool`] IMQ_ORDER_PRIME_SUBLATTICE) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `p:num`; `b:complex->bool`;
                `P:complex->bool`] IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_prod (conductor_order (imq_field N) n)
      (ideal_prod (conductor_order (imq_field N) n)
        (ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k) b)
      P SUBSET
    ideal_prod (conductor_order (imq_field N) n) b P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_MONO; IDEAL_PROD_SUBSET_RIGHT;
     INVERTIBLE_IDEAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
     RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lattice_pair_tau]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
     (ASSUME_TAC o SYM))))) THEN
  MP_TAC(ISPECL
   [`2 EXP k`; `p:num`; `s:complex`; `z:complex`;
    `ideal_prod (conductor_order (imq_field N) n)
      (ideal_prod (conductor_order (imq_field N) n)
        (ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k) b)
      P`;
    `ideal_prod (conductor_order (imq_field N) n) b P`]
   LATTICE_PAIR_SUBLATTICE) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
   (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THENL
   [ASM_SMT_TAC[HPRIME_TAU_CLASS; lattice_pair_tau; IN_UPPER_HALFPLANE;
      IM_MUL_CX; REAL_LT_MUL; HPRIME_DELTA_CLASS;
      LATTICE_DELTA_SUBLATTICE_TAU];
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HPRIME_TAU_CLASS THEN ASM_REWRITE_TAC[lattice_pair_tau] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_CX; REAL_LT_DIV];
        EXISTS_TAC `s * Cx(&p)` THEN
        ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ] THEN
        SUBGOAL_THEN
         `(s * Cx(&p)) * (z + Cx(&i)) / Cx(&p) = s * (z + Cx(&i)) /\
          (s * Cx(&p)) / Cx(&(2 EXP k)) = s * Cx(&p) / Cx(&(2 EXP k))`
         (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
           [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
            CONV_TAC COMPLEX_FIELD];
          REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]]];
      X_GEN_TAC `a:complex->bool` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `n:num`;
        `ideal_prod (conductor_order (imq_field N) n)
          (ideal_pow (conductor_order (imq_field N) n)
                     (heegner_pp N n) k) b`;
        `a:complex->bool`; `P:complex->bool`] HPRIME_DELTA_CLASS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`p:num`; `s:complex`; `z:complex`]
        LATTICE_DELTA_SUBLATTICE_TAU) THEN
      ASM_SIMP_TAC[]]]);;
