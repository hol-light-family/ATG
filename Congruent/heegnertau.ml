(* ========================================================================= *)
(* The prime above 2 in the orders of Q(sqrt(-N)), N = 7 (mod 8), and the    *)
(* points of the upper half-plane attached to an order, a power of that      *)
(* prime and an ideal class (Heegner points of level 2^k).                   *)
(*                                                                           *)
(* Let N be squarefree with N = 7 (mod 8), let n be odd, and let             *)
(* O_n = Z + Z t, t = n (1 + sqrt(-N)) / 2, be the order of conductor n of   *)
(* Q(sqrt(-N)) (conductor_order (imq_field N) n). As t^2 = n t - 2 n^2 m     *)
(* with N + 1 = 8 m, the lattice Z 2 + Z t is an ideal of O_n: it is         *)
(*                                                                           *)
(*   heegner_pp N n        the ideal pp = (2, t) of O_n,                     *)
(*                                                                           *)
(* a prime ideal of norm 2, invertible, different from its complex           *)
(* conjugate, with pp cnj(pp) = (2) (HEEGNER_PP). Its powers are invertible  *)
(* of norm 2^k with pp^k cnj(pp^k) = (2^k) (HTAU_PP_POW), and b / pp^k b is  *)
(* cyclic of order 2^k for every invertible ideal b (HTAU_CYCLIC), because   *)
(* no power of cnj(pp) is contained in pp.                                   *)
(*                                                                           *)
(*   heegner_tau N n k c z   the point z of the upper half-plane represents  *)
(*                           (O_n, pp^k, c): there are an ideal b of O_n     *)
(*                           with pp^k b in the class c and a complex number *)
(*                           a with pp^k b = a (Z z + Z) and                 *)
(*                           b = a (Z z + Z / 2^k).                          *)
(*                                                                           *)
(* Such a z is the point of the upper half-plane of the cyclic isogeny       *)
(* C / pp^k b -> C / b of degree 2^k between two curves with complex         *)
(* multiplication by O_n. For a class c of the Picard group of O_n:          *)
(*                                                                           *)
(* - c has a point (HEEGNER_TAU_EXISTS); two points of c differ by an        *)
(*   element of Gamma_0(2^k), which maps points of c to points of c          *)
(*   (HEEGNER_TAU_UNIQUE, HEEGNER_TAU_ORBIT); a point determines its class   *)
(*   (HEEGNER_TAU_CLASS);                                                    *)
(* - a point z of (O_n, pp^(k+1), c) is a point of (O_n, pp^k, c), and 2 z   *)
(*   is a point of (O_n, pp^k, c [pp]^-1) (HEEGNER_TAU_LOWER,                *)
(*   HEEGNER_TAU_DOUBLE); for i <= k the value j(2^i z) is the invariant of  *)
(*   an ideal of the class c [pp]^-i (HEEGNER_TAU_KLEIN_J);                  *)
(* - if z is a point of (O_n, pp^k, c) then 1 / (2^k cnj z), the image of z  *)
(*   under complex conjugation z |-> -cnj z followed by the involution       *)
(*   w |-> -1 / (2^k w), is a point of (O_n, pp^k, [pp]^k c^-1)              *)
(*   (HEEGNER_TAU_CNJ).                                                      *)
(*                                                                           *)
(* For n = 1 the order is the ring of integers of Q(sqrt(-N)), its Picard    *)
(* group is the class group, and the statements are repeated in that form:   *)
(* HEEGNER_PP_PRIME_1, HEEGNER_TAU_EXISTS_1, HEEGNER_TAU_UNIQUE_1,           *)
(* HEEGNER_TAU_LOWER_1, HEEGNER_TAU_CNJ_1.                                   *)
(*                                                                           *)
(* Sources: B. H. Gross, "Heegner points on X_0(N)" (the points attached to  *)
(* an order, an ideal and a class; the action of the involutions and of      *)
(* complex conjugation); D. A. Cox, "Primes of the form x^2 + n y^2"         *)
(* (orders of imaginary quadratic fields, invertible ideals as lattices);    *)
(* S. Lang, "Elliptic Functions" (lattices with complex multiplication).     *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 48 theorems of this file are kept.  *)

needs "Congruent/imqproper.ml";;
needs "Modular/lattice_functions.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The ideal (2, n (1 + sqrt(-N)) / 2) of the order of conductor n, and the  *)
(* points z that represent (O_n, pp^k, c): there is an ideal b of O_n with   *)
(* pp^k b in the class c, pp^k b = a (Z z + Z) and b = a (Z z + Z / 2^k).    *)
(* ------------------------------------------------------------------------- *)

let heegner_pp = new_definition
 `heegner_pp (N:num) (n:num) =
        ideal_generated (conductor_order (imq_field N) n)
          {Cx(&2), Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)}`;;

let heegner_tau = new_definition
 `heegner_tau (N:num) (n:num) (k:num) (c:(complex->bool)->bool)
              (z:complex) <=>
        ?b. ring_ideal (conductor_order (imq_field N) n) b /\
            ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k) b IN c /\
            lattice_pair_tau (2 EXP k)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) k) b)
              b z`;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of N = 7 (mod 8) and of t = n (1 + sqrt(-N)) / 2: the order of *)
(* conductor n is Z + Z t, and t^2 = n t - 2 n^2 m where N + 1 = 8 m.        *)
(* ------------------------------------------------------------------------- *)

let HTAU_MOD4 = prove
 (`!N. (N == 7) (mod 8) ==> (N == 3) (mod 4)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`N:num`; `7`; `4`; `2`; `3`] (NUMBER_RULE
   `!n a b c d:num. (n == a) (mod (b * c)) /\ (a == d) (mod b)
                    ==> (n == d) (mod b)`)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HTAU_MOD8 = prove
 (`!N. (N == 7) (mod 8) ==> ?m. N + 1 = 8 * m`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN DISCH_TAC THEN
  EXISTS_TAC `N DIV 8 + 1` THEN ASM_ARITH_TAC);;

let HTAU_NONZERO = prove
 (`!N n. (N == 7) (mod 8) /\ ODD n ==> ~(N = 0) /\ ~(n = 0)`,
  ASM_SMT_TAC[CONG]);;

let HTAU_BASIS = prove
 (`!N n. (N == 7) (mod 8) /\ ODD n
        ==> lattice_basis (Cx(&1))
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) /\
            lattice_basis (Cx(&2))
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP HTAU_NONZERO) THEN
  REWRITE_TAC[lattice_basis; CX_INJ; COMPLEX_DIV_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
    REAL_ADD_LID; real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ;
    SQRT_EQ_0; ARITH_EQ]);;

let HTAU_QUADRATIC = prove
 (`!N n m.
        N + 1 = 8 * m
        ==> (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) pow 2 =
            Cx(&n) * (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) -
            Cx(&2) * Cx(&n) pow 2 * Cx(&m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(sqrt(&N)) pow 2 = Cx(&8) * Cx(&m) - Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
    ASM_SMT_TAC[SQRT_POW_2];
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING]);;

let HTAU_CARRIER = prove
 (`!N n. squarefree N /\ (N == 7) (mod 8)
         ==> ring_carrier (conductor_order (imq_field N) n) =
             period_lattice (Cx(&1))
               (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IMQ_ORDER_CARRIER; HTAU_MOD4]);;

(* ------------------------------------------------------------------------- *)
(* The lattice Z 2 + Z t is a nonzero ideal of the order.                    *)
(* ------------------------------------------------------------------------- *)

let HTAU_LATTICE_IDEAL = prove
 (`!N n. squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> ring_ideal (conductor_order (imq_field N) n)
              (period_lattice (Cx(&2))
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2))) /\
            ~(period_lattice (Cx(&2))
                (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) =
              {Cx(&0)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IMQ_ORDER_IDEAL_LATTICE; HTAU_CARRIER; HTAU_NONZERO;
    COMPLEX_LATTICE_PERIOD_LATTICE; HTAU_BASIS] THEN
  MP_TAC(SPEC `N:num` HTAU_MOD8) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP HTAU_QUADRATIC) THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_PERIOD_LATTICE; lattice_point] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`&2 * a:int`; `b:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` SUBST1_TAC))
     (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int` SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`a * c - b * d * &n pow 2 * &m:int`;
      `a * d + &2 * b * c + b * d * &n:int`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; int_add_th; int_sub_th;
                int_pow_th; CX_MUL; CX_ADD; CX_SUB; CX_POW] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The ideal pp = (2, t) is the lattice Z 2 + Z t, of index 2 in the order;  *)
(* so it is a prime ideal of norm 2, invertible since 2 is prime to the      *)
(* conductor, different from its conjugate (which contains n - t, and n is   *)
(* odd), and pp cnj(pp) = (2).                                               *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_PP = prove
 (`!N n. squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> prime_ideal (conductor_order (imq_field N) n) (heegner_pp N n) /\
            invertible_ideal (conductor_order (imq_field N) n)
              (heegner_pp N n) /\
            Cx(&2) IN (heegner_pp N n) /\
            ideal_norm (conductor_order (imq_field N) n) (heegner_pp N n) =
            2 /\
            (heegner_pp N n) =
            period_lattice (Cx(&2))
              (Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) /\
            ~(IMAGE cnj (heegner_pp N n) = (heegner_pp N n)) /\
            ideal_prod (conductor_order (imq_field N) n) (heegner_pp N n)
                       (IMAGE cnj (heegner_pp N n)) =
            ideal_generated (conductor_order (imq_field N) n) {Cx(&2)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_LATTICE_IDEAL) THEN
  MP_TAC(SPEC_ALL HTAU_BASIS) THEN
  MP_TAC(SPEC_ALL HTAU_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cnj(Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)) =
    Cx(&n) - Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)`
  MP_TAC THENL
   [REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_ADD; CNJ_CX; CNJ_II] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[heegner_pp] THEN
  ABBREV_TAC `t = Cx(&n) * (Cx(&1) + ii * Cx(sqrt(&N))) / Cx(&2)` THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `ideal_generated O {Cx(&2), t} = period_lattice (Cx(&2)) t`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; PERIOD_LATTICE_BASIS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&2) IN ideal_generated O {Cx(&2), t} /\
      t IN ideal_generated O {Cx(&2), t}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET; EMPTY_SUBSET;
                      IN_PERIOD_LATTICE; lattice_point] THEN
      (CONJ_TAC THENL
        [MAP_EVERY EXISTS_TAC [`&2:int`; `&0:int`];
         MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`]]) THEN
      REWRITE_TAC[int_of_num_th] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ideal_generated O {Cx(&2), t} = {Cx(&0)})`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[CX_INJ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `ideal_generated O {Cx(&2), t}`]
         IMQ_ORDER_IDEAL_LATTICE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; COMPLEX_LATTICE_CLOSED; SUBSET;
      IN_PERIOD_LATTICE; lattice_point; LEFT_IMP_EXISTS_THM];
    ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1(SPECL [`Cx(&2)`; `t:complex`]
    PERIOD_LATTICE_BASIS)) THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring O (period_lattice (Cx(&2)) t))) /\
    ideal_norm O (period_lattice (Cx(&2)) t) = 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `n:num`; `period_lattice (Cx(&2)) t`]
         IMQ_ORDER_IDEAL_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`Cx(&1)`; `t:complex`; `&2:int`; `&0:int`; `&0:int`;
                   `&1:int`] COMPLEX_SUBLATTICE_INDEX) THEN
    ASM_REWRITE_TAC[lattice_point; int_of_num_th] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RID; COMPLEX_MUL_LID;
                COMPLEX_ADD_RID; COMPLEX_ADD_LID; NUM_OF_INT_OF_NUM] THEN
    POP_ASSUM MP_TAC THEN MESON_TAC[HAS_SIZE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b /\ c) /\ a ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; IDEAL_NORM_PRIME_IMP_MAXIMAL;
      PRIME_2]] THEN
  SUBGOAL_THEN `invertible_ideal O (period_lattice (Cx(&2)) t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IMQ_ORDER_INVERTIBLE_COPRIME; COPRIME_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[IMQ_ORDER_IDEAL_MUL_CNJ]] THEN
  DISCH_THEN(MP_TAC o SPEC `t:complex` o MATCH_MP (SET_RULE
    `IMAGE f s = s ==> !x:complex. x IN s ==> f x IN s`)) THEN
  REWRITE_TAC[PERIOD_LATTICE_BASIS] THEN
  ASM_REWRITE_TAC[IN_PERIOD_LATTICE; lattice_point; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Cx(&1)`; `t:complex`; `(&n:int, -- &1:int)`;
                 `(&2 * a:int, b:int)`] LATTICE_POINT_INJ) THEN
  ASM_REWRITE_TAC[lattice_point; PAIR_EQ; int_of_num_th;
                  int_neg_th; int_mul_th; CX_NEG; CX_MUL; NOT_IMP] THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(&2:int) divides &n` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_2; GSYM NOT_ODD]]);;

(* ------------------------------------------------------------------------- *)
(* Ideals of the order in the vocabulary of the complex numbers: closure,    *)
(* products of elements, multiples c j = (c) j, nonzero ideals as lattices.  *)
(* ------------------------------------------------------------------------- *)

let HTAU_DOMAIN = prove
 (`!N n. integral_domain(conductor_order (imq_field N) n)`,
  REWRITE_TAC[IMQ_ORDER_CLAUSES]);;

let HTAU_IDEAL = prove
 (`!N n j.
        ring_ideal (conductor_order (imq_field N) n) j
        ==> j SUBSET ring_carrier (conductor_order (imq_field N) n) /\
            Cx(&0) IN j /\
            (!x y. x IN j /\ y IN j ==> x + y IN j /\ x - y IN j) /\
            (!x y. x IN ring_carrier (conductor_order (imq_field N) n) /\
                   y IN j
                   ==> x * y IN j)`,
  ASM_SIMP_TAC[ring_ideal; IMQ_ORDER_CLAUSES; complex_sub]);;

let HTAU_MUL_IN_PROD = prove
 (`!N n j k x y.
        ring_ideal (conductor_order (imq_field N) n) j /\
        ring_ideal (conductor_order (imq_field N) n) k /\
        x IN j /\ y IN k
        ==> x * y IN ideal_prod (conductor_order (imq_field N) n) j k`,
  ASM_SMT_TAC[RING_MUL_IN_IDEAL_PROD; IMQ_ORDER_CLAUSES;
    RING_IDEAL_IMP_SUBSET]);;

let HTAU_INVERTIBLE = prove
 (`!N n b.
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) b
        ==> ring_ideal (conductor_order (imq_field N) n) b /\
            ~(b = {Cx(&0)}) /\ complex_lattice b /\
            b SUBSET ring_carrier (conductor_order (imq_field N) n)`,
  ASM_SMT_TAC[INVERTIBLE_IDEAL_IMP_NONZERO; IMQ_ORDER_CLAUSES;
    IMQ_ORDER_IDEAL_LATTICE]);;

(* ------------------------------------------------------------------------- *)
(* Cancelling an invertible ideal b: if c b is contained in j b then c is in *)
(* j, and if j b is contained in c b then j is contained in (c).             *)
(* ------------------------------------------------------------------------- *)

let HTAU_SCALE_CANCEL = prove
 (`!N n b c j.
        invertible_ideal (conductor_order (imq_field N) n) b /\
        ring_ideal (conductor_order (imq_field N) n) j /\
        c IN ring_carrier (conductor_order (imq_field N) n) /\
        (!x. x IN b
             ==> c * x IN ideal_prod (conductor_order (imq_field N) n) j b)
        ==> c IN j`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INVERTIBLE_IDEAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ideal_generated O {c:complex} SUBSET j` MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[IDEAL_GENERATED_INC]] THEN
  MP_TAC(ISPECL [`O:complex ring`; `b:complex->bool`;
                 `ideal_generated O {c:complex}`; `j:complex->bool`]
       INVERTIBLE_IDEAL_PROD_SUBSET_CANCEL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ideal_prod O b (ideal_generated O {c:complex}) = IMAGE (\x. c * x) b /\
    ideal_prod O b j = ideal_prod O j b`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_SUBSET;
     IMQO_PROD_SCALE];
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

let HTAU_DIV_CANCEL = prove
 (`!N n b c j.
        invertible_ideal (conductor_order (imq_field N) n) b /\
        ring_ideal (conductor_order (imq_field N) n) j /\
        c IN ring_carrier (conductor_order (imq_field N) n) /\
        ~(c = Cx(&0)) /\
        (!x. x IN ideal_prod (conductor_order (imq_field N) n) j b
             ==> x / c IN b)
        ==> j SUBSET
            ideal_generated (conductor_order (imq_field N) n) {c}`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INVERTIBLE_IDEAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`O:complex ring`; `b:complex->bool`; `j:complex->bool`;
                 `ideal_generated O {c:complex}`]
       INVERTIBLE_IDEAL_PROD_SUBSET_CANCEL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ideal_prod O b (ideal_generated O {c:complex}) = IMAGE (\x. c * x) b /\
    ideal_prod O b j = ideal_prod O j b`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_SUBSET;
     IMQO_PROD_SCALE];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:complex` THEN
    DISCH_TAC THEN EXISTS_TAC `x / c:complex` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The powers of pp: pp^k is invertible of norm 2^k, contains 2^k, and       *)
(* pp^k cnj(pp^k) = (2^k). Conjugation commutes with powers of ideals.       *)
(* ------------------------------------------------------------------------- *)

let HTAU_PP_POW = prove
 (`!N n k.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> invertible_ideal (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k) /\
            ideal_norm (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k) = 2 EXP k /\
            Cx(&(2 EXP k)) IN
            ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k /\
            ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k)
              (IMAGE cnj
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) k)) =
            ideal_generated (conductor_order (imq_field N) n)
              {Cx(&(2 EXP k))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_PP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))) THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  ABBREV_TAC `pp = heegner_pp N n` THEN
  SUBGOAL_THEN `!k. ideal_norm (O:complex ring) (ideal_pow O pp k) = 2 EXP k`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[ideal_pow; IDEAL_NORM_CARRIER; EXP;
     IMQ_ORDER_IDEAL_NORM_MUL; INVERTIBLE_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[IMQ_ORDER_IDEAL_MUL_CNJ; IMQ_ORDER_IDEAL_NORM;
    HTAU_INVERTIBLE; INVERTIBLE_IDEAL_POW]);;

let HTAU_CNJ_POW = prove
 (`!N n j k.
        squarefree N /\ ~(n = 0) /\
        ring_ideal (conductor_order (imq_field N) n) j
        ==> IMAGE cnj (ideal_pow (conductor_order (imq_field N) n) j k) =
            ideal_pow (conductor_order (imq_field N) n) (IMAGE cnj j) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ideal_pow; IMQ_ORDER_LATTICE; IN_IMAGE; CNJ_CNJ;
    IMQ_ORDER_IDEAL_CNJ; RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* No power of cnj(pp) is contained in pp (pp is prime and different from    *)
(* its conjugate). Hence 2^j is not in pp^(j+1), and pp^(j+1) is not         *)
(* contained in (2) = pp cnj(pp): cancel pp^j, respectively pp.              *)
(* ------------------------------------------------------------------------- *)

let HTAU_CNJ_POW_NOT_SUBSET = prove
 (`!N n j.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> ~(ideal_pow (conductor_order (imq_field N) n)
                (IMAGE cnj (heegner_pp N n)) j SUBSET heegner_pp N n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_PP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `heegner_pp N n`; `heegner_pp N n`]
    IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_SMT_TAC[INVERTIBLE_IDEAL_IMP_RING_IDEAL; IDEAL_POW_SUBSET_PRIME_IDEAL;
    RING_IDEAL_IMP_SUBSET; IN_IMAGE;
    CNJ_CNJ]);;

let HTAU_POW_NOT_IN = prove
 (`!N n j.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> ~(Cx(&(2 EXP j)) IN
              ideal_pow (conductor_order (imq_field N) n)
                        (heegner_pp N n) (SUC j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_CNJ_POW_NOT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `j:num`] HTAU_PP_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_PP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP INVERTIBLE_IDEAL_IMP_RING_IDEAL o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM HTAU_CNJ_POW] THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
                `ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j`;
                `heegner_pp N n`] IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  ABBREV_TAC `pp = heegner_pp N n` THEN
  ASM_SIMP_TAC[GSYM INVERTIBLE_IDEAL_PROD_SUBSET_CANCEL] THEN
  ASM_SMT_TAC[ideal_pow; IDEAL_PROD_COMM; RING_IDEAL_IMP_SUBSET;
    RING_IDEAL_IDEAL_POW; IDEAL_GENERATED_MINIMAL; SING_SUBSET]);;

let HTAU_POW_NOT_SUBSET = prove
 (`!N n j.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n
        ==> ~(ideal_pow (conductor_order (imq_field N) n)
                        (heegner_pp N n) (SUC j) SUBSET
              ideal_generated (conductor_order (imq_field N) n) {Cx(&2)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_CNJ_POW_NOT_SUBSET) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
  MP_TAC(SPEC_ALL HEEGNER_PP) THEN
  ASM_SMT_TAC[INVERTIBLE_IDEAL_IMP_RING_IDEAL; HTAU_CNJ_POW;
    IMQ_ORDER_IDEAL_CNJ; HTAU_DOMAIN; ideal_pow;
    INVERTIBLE_IDEAL_PROD_SUBSET_CANCEL; RING_IDEAL_IDEAL_POW; IN_IMAGE;
    CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* For an invertible ideal b the quotient b / pp^k b is cyclic of order 2^k: *)
(* 2^k b is contained in pp^k b; if 2^(k-1) b were contained in pp^k b then  *)
(* 2^(k-1) would be in pp^k; if pp^k b were contained in 2 b then pp^k would *)
(* be contained in (2).                                                      *)
(* ------------------------------------------------------------------------- *)

let HTAU_CYCLIC = prove
 (`!N n k b.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        invertible_ideal (conductor_order (imq_field N) n) b
        ==> cyclic_sublattice (2 EXP k)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) k) b)
              b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_INVERTIBLE) THEN
  ASM_SIMP_TAC[HTAU_NONZERO] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_PP_POW) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_LATTICE) THEN
  ASM_SIMP_TAC[HTAU_NONZERO] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[CYCLIC_SUBLATTICE_EQ; EXP_EQ_0; ARITH_EQ] THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b`] HTAU_IDEAL) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IDEAL_PROD_SUBSET_RIGHT; RING_IDEAL_IMP_SUBSET;
               RING_IDEAL_IDEAL_POW; HTAU_MUL_IN_PROD] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q = 2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  UNDISCH_TAC `2 divides 2 EXP k` THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
   (SPEC `k:num` num_CASES) THENL
   [REWRITE_TAC[EXP; DIVIDES_ONE] THEN ARITH_TAC; DISCH_THEN(K ALL_TAC)] THEN
  SIMP_TAC[EXP; DIV_MULT; ARITH_EQ] THEN
  ASM_SMT_TAC[HTAU_POW_NOT_IN; HTAU_SCALE_CANCEL; RING_IDEAL_IDEAL_POW;
    HTAU_POW_NOT_SUBSET; HTAU_DIV_CANCEL; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The points: they lie in the upper half-plane, and the set of points of    *)
(* (O_n, pp^k, c) is stable under Gamma_0(2^k).                              *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_IN_UPPER_HALFPLANE = prove
 (`!N n k c z. heegner_tau N n k c z ==> z IN upper_halfplane`,
  REWRITE_TAC[heegner_tau; lattice_pair_tau] THEN MESON_TAC[]);;

let HEEGNER_TAU_ORBIT = prove
 (`!N n k c z g.
      heegner_tau N n k c z /\ g IN congruence_subgroup_0 (2 EXP k)
      ==> heegner_tau N n k c (fractional_linear g z)`,
  ASM_SMT_TAC[heegner_tau; LATTICE_PAIR_TAU_ORBIT; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Classes. In an abelian group x (y x^-1) = y and (x y) x^-1 = y. The class *)
(* of pp^i a is [pp]^i [a] for an invertible ideal a. If c is a class of the *)
(* Picard group, the ideal b of a point of (O_n, pp^k, c) is invertible and  *)
(* c is the class of pp^k b.                                                 *)
(* ------------------------------------------------------------------------- *)

let HTAU_GROUP_CANCEL = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G x (group_mul G y (group_inv G x)) = y /\
            group_mul G (group_mul G x y) (group_inv G x) = y`,
  ASM_SMT_TAC[abelian_group; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
    GROUP_MUL_RID]);;

let HTAU_CLASS_PROD = prove
 (`!N n i a.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        invertible_ideal (conductor_order (imq_field N) n) a
        ==> invertible_ideal (conductor_order (imq_field N) n)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) i) a) /\
            ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) i) a IN
            ideal_class (conductor_order (imq_field N) n)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) i) a) /\
            ideal_class (conductor_order (imq_field N) n)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) i) a) =
            group_mul (picard_group(conductor_order (imq_field N) n))
              (group_pow (picard_group(conductor_order (imq_field N) n))
                (ideal_class (conductor_order (imq_field N) n)
                   (heegner_pp N n)) i)
              (ideal_class (conductor_order (imq_field N) n) a)`,
  ASM_SMT_TAC[HEEGNER_PP; HTAU_PP_POW; INVERTIBLE_IDEAL_PROD; PICARD_GROUP_POW;
    PICARD_GROUP_MUL; IDEAL_CLASS_REFL; HTAU_INVERTIBLE; IMQ_ORDER_CLAUSES]);;

let HTAU_TAU_IDEAL = prove
 (`!N n k c z.
        c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
        heegner_tau N n k c z
        ==> ?b. invertible_ideal (conductor_order (imq_field N) n) b /\
                ideal_class (conductor_order (imq_field N) n)
                  (ideal_prod (conductor_order (imq_field N) n)
                    (ideal_pow (conductor_order (imq_field N) n)
                               (heegner_pp N n) k) b) = c /\
                lattice_pair_tau (2 EXP k)
                  (ideal_prod (conductor_order (imq_field N) n)
                    (ideal_pow (conductor_order (imq_field N) n)
                               (heegner_pp N n) k) b)
                  b z`,
  ASM_SMT_TAC[heegner_tau; PICARD_CLASS_MEMBER; HTAU_DOMAIN;
    INVERTIBLE_IDEAL_PROD; RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* Existence: take an ideal b of the class c [pp]^-k; then pp^k b is in c,   *)
(* and the pair (pp^k b, b) has a point since its quotient is cyclic of      *)
(* order 2^k.                                                                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_EXISTS = prove
 (`!N n k c.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n))
      ==> ?z. heegner_tau N n k c z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_PP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABELIAN_PICARD_GROUP) THEN
  MP_TAC(SPEC_ALL HEEGNER_PP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  ABBREV_TAC `pp = heegner_pp N n` THEN
  ABBREV_TAC `G = picard_group (O:complex ring)` THEN
  SUBGOAL_THEN
   `group_pow G (ideal_class (O:complex ring) pp) k IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_POW; IDEAL_CLASS_IN_PICARD_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G c
      (group_inv G (group_pow G (ideal_class (O:complex ring) pp) k))
    IN group_carrier G`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  EXPAND_TAC "G" THEN
  ASM_SIMP_TAC[PICARD_CLASS_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HTAU_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`2 EXP k`;
                 `ideal_prod (O:complex ring) (ideal_pow O pp k) b`;
                 `b:complex->bool`] LATTICE_PAIR_TAU_EXISTS) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[heegner_tau;
    INVERTIBLE_IDEAL_IMP_RING_IDEAL; HTAU_CLASS_PROD; HTAU_GROUP_CANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness. If j b' = c (j b) for ideals b, b', an invertible ideal j and *)
(* a complex number c, then b' = c b: for u in j b the numbers u and c u are *)
(* in the order, (u) j b' = (c u) j b, and j can be cancelled.               *)
(* ------------------------------------------------------------------------- *)

let HTAU_NONZERO_ELEMENT = prove
 (`!s a:A. a IN s /\ ~(s = {a}) ==> ?u. u IN s /\ ~(u = a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN MESON_TAC[]);;

let HTAU_SCALE_FACTOR = prove
 (`!N n j b b' c.
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) j /\
        invertible_ideal (conductor_order (imq_field N) n) b /\
        ring_ideal (conductor_order (imq_field N) n) b' /\
        ~(c = Cx(&0)) /\
        ideal_prod (conductor_order (imq_field N) n) j b' =
        IMAGE (\x. c * x) (ideal_prod (conductor_order (imq_field N) n) j b)
        ==> b' = IMAGE (\x. c * x) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL HTAU_DOMAIN) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `j:complex->bool`] HTAU_INVERTIBLE) THEN
  MP_TAC(SPEC_ALL HTAU_INVERTIBLE) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n) j b`]
    HTAU_INVERTIBLE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_PROD; INVERTIBLE_IDEAL_IMP_RING_IDEAL] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n) j b`] HTAU_IDEAL) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC `O = conductor_order (imq_field N) n` THEN
  SUBGOAL_THEN
   `?u. u IN ideal_prod O j b /\ ~(u = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC HTAU_NONZERO_ELEMENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:complex) IN ring_carrier O /\ c * u IN ring_carrier O`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_prod O (ideal_generated O {u:complex}) b' =
    ideal_prod O (ideal_generated O {c * u}) b`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`O:complex ring`; `j:complex->bool`;
      `ideal_prod O (ideal_generated O {u:complex}) b'`;
      `ideal_prod O (ideal_generated O {c * u:complex}) b`]
     INVERTIBLE_IDEAL_PROD_LCANCEL) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!e s. ring_ideal O s
            ==> ideal_prod O j
                  (ideal_prod O (ideal_generated O {e:complex}) s) =
                ideal_prod O (ideal_generated O {e}) (ideal_prod O j s)`
     (fun th -> ASM_SIMP_TAC[th; INVERTIBLE_IDEAL_IMP_RING_IDEAL])
    THENL
     [ASM_SMT_TAC[IDEAL_PROD_AC; IDEAL_GENERATED_SUBSET;
       RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `u:complex`;
                  `ideal_prod (conductor_order (imq_field N) n) j b'`]
      IMQO_PROD_SCALE) THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `c * u:complex`;
                  `ideal_prod (conductor_order (imq_field N) n) j b`]
      IMQO_PROD_SCALE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_PROD] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `u:complex`; `b':complex->bool`]
    IMQO_PROD_SCALE) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `c * u:complex`; `b:complex->bool`]
    IMQO_PROD_SCALE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_IMP_RING_IDEAL] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `x:complex` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u * x:complex`) THEN
  SUBGOAL_THEN
   `(!y:complex. u * x = u * y <=> x = y) /\
    (!y:complex. u * x = (c * u) * y <=> x = c * y)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [UNDISCH_TAC `~(u = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two points of (O_n, pp^k, c) differ by an element of Gamma_0(2^k): the    *)
(* ideals pp^k b, pp^k b' of one class are homothetic, hence so are b, b',   *)
(* with the same factor. A point determines its class: the two lattices      *)
(* pp^k b of one point z are both homothetic to Z z + Z.                     *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_UNIQUE = prove
 (`!N n k c z w.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ heegner_tau N n k c w
      ==> ?g. g IN congruence_subgroup_0 (2 EXP k) /\
              w = fractional_linear g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `c:(complex->bool)->bool`;
                `w:complex`] HTAU_TAU_IDEAL) THEN
  MP_TAC(SPEC_ALL HTAU_TAU_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b':complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL HTAU_PP_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b:complex->bool`]
    HTAU_CLASS_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b':complex->bool`]
    HTAU_CLASS_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_THEN
   `ideal_class (conductor_order (imq_field N) n)
     (ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b) = c`
   (SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b`] HTAU_INVERTIBLE) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b'`] HTAU_INVERTIBLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b'`] IMQ_ORDER_IDEAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k`;
    `b:complex->bool`; `b':complex->bool`; `c0:complex`]
    HTAU_SCALE_FACTOR) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `lattice_pair_tau (2 EXP k)
     (ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b') b' w` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC LATTICE_PAIR_TAU_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\x. c0 * x)
      (ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b)`;
    `IMAGE (\x. c0 * x) (b:complex->bool)`] THEN
  ASM_SIMP_TAC[EXP_EQ_0; ARITH_EQ; LATTICE_PAIR_TAU_SCALE]);;

let HEEGNER_TAU_CLASS = prove
 (`!N n k c c' z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      c' IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ heegner_tau N n k c' z
      ==> c' = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `c':(complex->bool)->bool`;
                `z:complex`] HTAU_TAU_IDEAL) THEN
  MP_TAC(SPEC_ALL HTAU_TAU_IDEAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b':complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b:complex->bool`]
    HTAU_CLASS_PROD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b':complex->bool`]
    HTAU_CLASS_PROD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b`] HTAU_INVERTIBLE) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
       (ideal_pow (conductor_order (imq_field N) n)
                  (heegner_pp N n) k) b'`] HTAU_INVERTIBLE) THEN
  ASM_SIMP_TAC[HTAU_NONZERO] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ; IMQ_ORDER_CLAUSES; HTAU_NONZERO;
    IMQ_ORDER_IDEAL_CLASS] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lattice_pair_tau])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `x1:complex` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `x2:complex` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[] THEN
  EXISTS_TAC `x2 / x1:complex` THEN
  REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE] THEN
  SUBGOAL_THEN
   `~(x2 / x1 = Cx(&0)) /\ x2 / x1 * x1 * z = x2 * z /\ x2 / x1 * x1 = x2`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(x1 = Cx(&0))` THEN UNDISCH_TAC `~(x2 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The lattices between pp^(i+j) b and b: with L1 = pp^j b the pair          *)
(* (pp^(i+j) b, L1) has the point z and level 2^i, the pair (L1, b) has the  *)
(* point 2^i z and level 2^j; the class of L1 is [pp^(i+j) b] [pp]^-i.       *)
(* ------------------------------------------------------------------------- *)

let HTAU_POW_ADD = prove
 (`!N n i j b.
        ring_ideal (conductor_order (imq_field N) n) b
        ==> ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) (i + j)) b =
            ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) i)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j) b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `heegner_pp N n SUBSET ring_carrier (conductor_order (imq_field N) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[heegner_pp; IDEAL_GENERATED_SUBSET]; ALL_TAC] THEN
  ASM_SMT_TAC[IDEAL_POW_ADD; IDEAL_PROD_ASSOC; RING_IDEAL_IMP_SUBSET;
    RING_IDEAL_IDEAL_POW]);;

let HTAU_SPLIT = prove
 (`!N n i j b z.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        ring_ideal (conductor_order (imq_field N) n) b /\
        lattice_pair_tau (2 EXP (i + j))
          (ideal_prod (conductor_order (imq_field N) n)
            (ideal_pow (conductor_order (imq_field N) n)
                       (heegner_pp N n) (i + j)) b)
          b z
        ==> lattice_pair_tau (2 EXP i)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) (i + j)) b)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j) b)
              z /\
            lattice_pair_tau (2 EXP j)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j) b)
              b (Cx(&(2 EXP i)) * z)`,
  ASM_SMT_TAC[HTAU_PP_POW; LATTICE_PAIR_TAU_SPLIT; EXP_EQ_0; EXP_ADD;
    HTAU_IDEAL; RING_IDEAL_IDEAL_PROD; HTAU_POW_ADD; HTAU_MUL_IN_PROD;
    RING_IDEAL_IDEAL_POW; IDEAL_PROD_SUBSET_RIGHT]);;

let HTAU_CLASS_SPLIT = prove
 (`!N n i j b.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        invertible_ideal (conductor_order (imq_field N) n) b
        ==> invertible_ideal (conductor_order (imq_field N) n)
              (ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j) b) /\
            ideal_prod (conductor_order (imq_field N) n)
                (ideal_pow (conductor_order (imq_field N) n)
                           (heegner_pp N n) j) b IN
            group_mul (picard_group(conductor_order (imq_field N) n))
              (ideal_class (conductor_order (imq_field N) n)
                (ideal_prod (conductor_order (imq_field N) n)
                  (ideal_pow (conductor_order (imq_field N) n)
                             (heegner_pp N n) (i + j)) b))
              (group_inv (picard_group(conductor_order (imq_field N) n))
                (group_pow (picard_group(conductor_order (imq_field N) n))
                  (ideal_class (conductor_order (imq_field N) n)
                     (heegner_pp N n)) i))`,
  ASM_SMT_TAC[HTAU_CLASS_PROD; HTAU_POW_ADD; INVERTIBLE_IDEAL_IMP_RING_IDEAL;
    HTAU_DOMAIN; ABELIAN_PICARD_GROUP; HEEGNER_PP; HTAU_GROUP_CANCEL;
    GROUP_POW; IDEAL_CLASS_IN_PICARD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Lowering the level: a point of (O_n, pp^(k+1), c) is a point of           *)
(* (O_n, pp^k, c), with the ideal pp b in the place of b, and 2 z is a point *)
(* of (O_n, pp^k, c [pp]^-1). For i <= k the number j(2^i z) is the          *)
(* invariant of an ideal of the class c [pp]^-i.                             *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_LOWER = prove
 (`!N n k c z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n (SUC k) c z
      ==> heegner_tau N n k c z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heegner_tau] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ideal_prod (conductor_order (imq_field N) n)
      (ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) 1) b` THEN
  ASM_SMT_TAC[RING_IDEAL_IDEAL_PROD; HTAU_POW_ADD; HTAU_SPLIT]);;

let HEEGNER_TAU_DOUBLE = prove
 (`!N n k c z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n (SUC k) c z
      ==> heegner_tau N n k
            (group_mul (picard_group(conductor_order (imq_field N) n)) c
              (group_inv (picard_group(conductor_order (imq_field N) n))
                (ideal_class (conductor_order (imq_field N) n)
                   (heegner_pp N n))))
            (Cx(&2) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `SUC k`; `c:(complex->bool)->bool`;
                `z:complex`] HTAU_TAU_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[heegner_tau] THEN EXISTS_TAC `b:complex->bool` THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_IMP_RING_IDEAL] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `1`; `k:num`; `b:complex->bool`;
                `z:complex`] HTAU_SPLIT) THEN
  ASM_SMT_TAC[HTAU_CLASS_SPLIT; INVERTIBLE_IDEAL_IMP_RING_IDEAL; GROUP_POW_1;
    IDEAL_CLASS_IN_PICARD_GROUP; HTAU_DOMAIN; HEEGNER_PP]);;

let HEEGNER_TAU_KLEIN_J = prove
 (`!N n k c z i.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ i <= k
      ==> ?a. invertible_ideal (conductor_order (imq_field N) n) a /\
              a IN group_mul (picard_group(conductor_order (imq_field N) n)) c
                    (group_inv (picard_group(conductor_order (imq_field N) n))
                      (group_pow
                         (picard_group(conductor_order (imq_field N) n))
                        (ideal_class (conductor_order (imq_field N) n)
                           (heegner_pp N n))
                        i)) /\
              lattice_j a = klein_j(Cx(&2 pow i) * z)`,
  ASM_SMT_TAC[HTAU_TAU_IDEAL; LE_EXISTS; HTAU_SPLIT; HTAU_CLASS_SPLIT;
    INVERTIBLE_IDEAL_IMP_RING_IDEAL; lattice_pair_tau; REAL_OF_NUM_POW;
    LATTICE_J_TAU]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation. If z is a point of (O_n, pp^k, c) with the pair      *)
(* (a, b), a = pp^k b, then -cnj z is a point of the pair (cnj a, cnj b) and *)
(* 1 / (2^k cnj z) one of (2^k cnj b, cnj a) = (pp^k cnj a, cnj a), since    *)
(* pp^k cnj(pp^k) = (2^k); the class of pp^k cnj a is [pp]^k c^-1.           *)
(* ------------------------------------------------------------------------- *)

let HTAU_CNJ_PROD = prove
 (`!N n k b.
        squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
        ring_ideal (conductor_order (imq_field N) n) b
        ==> ideal_prod (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n)
                         (heegner_pp N n) k)
              (IMAGE cnj
                (ideal_prod (conductor_order (imq_field N) n)
                  (ideal_pow (conductor_order (imq_field N) n)
                             (heegner_pp N n) k) b)) =
            IMAGE (\x. Cx(&(2 EXP k)) * x) (IMAGE cnj b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_PP_POW) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k`;
    `b:complex->bool`] IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT2)) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `b:complex->bool`; `b:complex->bool`]
    IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_SMT_TAC[IMQ_ORDER_LATTICE; IDEAL_PROD_ASSOC; RING_IDEAL_IMP_SUBSET;
    RING_IDEAL_IDEAL_POW; IMQO_PROD_SCALE; HTAU_NONZERO]);;

let HEEGNER_TAU_CNJ = prove
 (`!N n k c z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z
      ==> heegner_tau N n k
            (group_mul (picard_group(conductor_order (imq_field N) n))
              (group_pow (picard_group(conductor_order (imq_field N) n))
                (ideal_class (conductor_order (imq_field N) n)
                   (heegner_pp N n)) k)
              (group_inv (picard_group(conductor_order (imq_field N) n)) c))
            (inv(Cx(&2 pow k) * cnj z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HTAU_TAU_IDEAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `b:complex->bool`]
    HTAU_CLASS_PROD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`;
    `ideal_prod (conductor_order (imq_field N) n)
      (ideal_pow (conductor_order (imq_field N) n) (heegner_pp N n) k) b`]
    IMQ_ORDER_IDEAL_MUL_CNJ) THEN
  ASM_SMT_TAC[IMQ_ORDER_PICARD_INV; heegner_tau;
    INVERTIBLE_IDEAL_IMP_RING_IDEAL; HTAU_CLASS_PROD; HTAU_CNJ_PROD;
    LATTICE_PAIR_TAU_FRICKE; EXP_EQ_0; REAL_OF_NUM_POW; COMPLEX_MUL_RNEG;
    COMPLEX_INV_NEG; COMPLEX_NEG_NEG; LATTICE_PAIR_TAU_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* Conductor 1: the order is the ring of integers of Q(sqrt(-N)) and its     *)
(* Picard group is the class group.                                          *)
(* ------------------------------------------------------------------------- *)

let HTAU_PICARD_1 = prove
 (`!N. squarefree N
       ==> picard_group(ring_of_integers(imq_field N)) =
           class_group(ring_of_integers(imq_field N))`,
  ASM_SMT_TAC[IMQ_FIELD; PICARD_GROUP_RING_OF_INTEGERS; CONDUCTOR_ORDER_1]);;

let HEEGNER_PP_PRIME_1 = prove
 (`!N. squarefree N /\ (N == 7) (mod 8)
       ==> prime_ideal (ring_of_integers(imq_field N)) (heegner_pp N 1) /\
           Cx(&2) IN heegner_pp N 1 /\ ~(heegner_pp N 1 = {Cx(&0)}) /\
           ideal_norm (ring_of_integers(imq_field N)) (heegner_pp N 1) = 2`,
  ASM_SMT_TAC[HEEGNER_PP; CONDUCTOR_ORDER_1; CX_INJ]);;

let HEEGNER_TAU_EXISTS_1 = prove
 (`!N k c.
      squarefree N /\ (N == 7) (mod 8) /\
      c IN group_carrier(class_group (ring_of_integers(imq_field N)))
      ==> ?z. heegner_tau N 1 k c z`,
  ASM_SIMP_TAC[HEEGNER_TAU_EXISTS; CONDUCTOR_ORDER_1; HTAU_PICARD_1; ARITH]);;

let HEEGNER_TAU_UNIQUE_1 = prove
 (`!N k c z w.
      squarefree N /\ (N == 7) (mod 8) /\
      c IN group_carrier(class_group (ring_of_integers(imq_field N))) /\
      heegner_tau N 1 k c z /\ heegner_tau N 1 k c w
      ==> ?g. g IN congruence_subgroup_0 (2 EXP k) /\
              w = fractional_linear g z`,
  ASM_SMT_TAC[HEEGNER_TAU_UNIQUE; CONDUCTOR_ORDER_1; HTAU_PICARD_1]);;

let HEEGNER_TAU_LOWER_1 = prove
 (`!N k c z.
      squarefree N /\ (N == 7) (mod 8) /\
      c IN group_carrier(class_group (ring_of_integers(imq_field N))) /\
      heegner_tau N 1 (SUC k) c z
      ==> heegner_tau N 1 k c z /\
          heegner_tau N 1 k
            (group_mul (class_group (ring_of_integers(imq_field N))) c
              (group_inv (class_group (ring_of_integers(imq_field N)))
                (ideal_class (ring_of_integers(imq_field N))
                   (heegner_pp N 1))))
            (Cx(&2) * z)`,
  ASM_SMT_TAC[HEEGNER_TAU_DOUBLE; HEEGNER_TAU_LOWER; CONDUCTOR_ORDER_1;
    HTAU_PICARD_1]);;

let HEEGNER_TAU_CNJ_1 = prove
 (`!N k c z.
      squarefree N /\ (N == 7) (mod 8) /\
      c IN group_carrier(class_group (ring_of_integers(imq_field N))) /\
      heegner_tau N 1 k c z
      ==> heegner_tau N 1 k
            (group_mul (class_group (ring_of_integers(imq_field N)))
              (group_pow (class_group (ring_of_integers(imq_field N)))
                (ideal_class (ring_of_integers(imq_field N)) (heegner_pp N 1))
                   k)
              (group_inv (class_group (ring_of_integers(imq_field N))) c))
            (inv(Cx(&2 pow k) * cnj z))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[HEEGNER_TAU_CNJ; CONDUCTOR_ORDER_1;
    HTAU_PICARD_1; ARITH]);;
