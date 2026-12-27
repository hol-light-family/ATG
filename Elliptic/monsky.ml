(* ========================================================================= *)
(* Legendre bits and Monsky rows, with the valuations and local squares at   *)
(* the primes of Q and the translation of 2-coverings by 2-torsion.          *)
(*                                                                           *)
(* - The Legendre bit legbit q a says that the Legendre symbol (a/q) is -1;  *)
(*   it is additive modulo 2 on products of integers prime to the prime q    *)
(*   (SJM_LEGBIT_MUL, SJM_LEGBIT_NPRODUCT). monsky_row Q U i is the entry    *)
(*   at i of the Monsky matrix of a set Q of primes applied to the           *)
(*   indicator of U; it is the Legendre bit at i of the product of           *)
(*   U - {i}, times the product of Q - {i} if i is in U (SJM_ROW_BIT).       *)
(* - An integer a prime to p is a square at the prime pZ (nf_psquare) iff    *)
(*   a = 1 (mod 8) for p = 2, and iff a is a square modulo p for odd p       *)
(*   (RAT_PSQUARE_INT). A nonzero rational is a squarefree integer times a   *)
(*   rational square (SJQ_SQUAREFREE_REP).                                   *)
(* - Over a number field k, the 2-coverings of                               *)
(*   y^2 = (x - e1)(x - e2)(x - e3) that are solvable at a prime P           *)
(*   (nf_full2_locsolv) are stable under translation by the 2-torsion        *)
(*   points (e1,0) and (e2,0) (NF_FULL2_LOCSOLV_TORSION).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 169 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nflocal.ml";;
needs "Elliptic/genocchi2.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_monsky_iface = !the_interface;;
let ellport_monsky_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: Legendre bits and Monsky rows. The primes pZ (rat_prime)     *)
(* are defined in nfreduce.ml.                                               *)
(* ------------------------------------------------------------------------- *)

(* The Legendre bit [a/q]: the Legendre symbol (a/q) of Library/jacobi.ml   *)
(* is -1. For a prime q it says that a is not a square modulo q             *)
(* (LEGBIT_PRIME).                                                          *)

let legbit = new_definition
 `legbit q (a:int) <=> int_jacobi(a,&q) = --(&1)`;;

(* The entry at i of K u, for u the indicator of U in F_2^Q:                *)
(* the sum of [q_j/q_i] (u_j + u_i) over j in Q, j <> i.                    *)

let monsky_row = new_definition
 `monsky_row Q U i <=>
        ODD(CARD {j | j IN Q /\ ~(j = i) /\ legbit i (&j) /\
                      ~(j IN U <=> i IN U)})`;;

(* ------------------------------------------------------------------------- *)
(* Q for the 2-descent: valuations, local squares, squarefree                *)
(* representatives.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The valuations at the prime ideals pZ of O_Q = Z.                         *)
(* ------------------------------------------------------------------------- *)

let RAT_VAL_INT = prove
 (`!p a. prime p /\ ~(a = &0)
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I (rat_prime p)
              (real_of_int a) =
            &(index p (num_of_int(abs a)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_prime] THEN
  MP_TAC(SPECL [`p:num`; `real_of_int a`; `num_of_int(abs a)`; `1`]
    SEX_RAT_VAL_RAT) THEN
  REWRITE_TAC[INDEX_1; INT_SUB_RZERO; ARITH_EQ; REAL_DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local squares of integers: 1 mod 8 at 2, quadratic residues at odd p.     *)
(* ------------------------------------------------------------------------- *)

let LEGBIT_PRIME = prove
 (`!q a:int. prime q ==> (legbit q a <=> ~(?x:int. (x pow 2 == a) (mod &q)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[legbit; SQR_INT_JACOBI_PRIME] THEN
  COND_CASES_TAC THENL
   [CONV_TAC INT_REDUCE_CONV THEN EXISTS_TAC `&0:int` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV]);;

let SJQ_PSQUARE_APPROX = prove
 (`!p N a. prime p /\
           nf_psquare rational_field (rat_prime p) (real_of_int a)
           ==> ?n t:int. ~(&p divides n) /\
                         (&p pow N) divides (n pow 2 * a - t pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_psquare; rat_prime] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SEX_RAT_PRIME_IDEAL) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  SUBGOAL_THEN
   `nf_pint rational_field
      (ideal_generated (ring_of_integers rational_field) {&p}) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_PINT_SQUARE THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; GSYM NF_PMULT_0] THEN
    SUBGOAL_THEN `ring_pow rational_field z 2 =
                  ring_sub rational_field (real_of_int a)
                    (ring_sub rational_field (real_of_int a)
                       (ring_pow rational_field z 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_OPS] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[NF_PMULT_SUB; NUMBER_FIELD_RATIONAL_FIELD; NF_PMULT_0;
      NF_PINT_INTEGER; RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_REAL_OF_INT;
      NF_PMULT_MONO; LE_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `z:real`] SEX_PINT_DENOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`&n:int`; `int_of_real(&n * z)`] THEN
  ASM_SIMP_TAC[GSYM num_divides; GSYM SEX_PMULT_INT] THEN
  SUBGOAL_THEN `real_of_int(&n pow 2 * a - int_of_real(&n * z) pow 2) =
                &(n EXP 2) * (real_of_int a - z pow 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th;
                 REAL_OF_INT_OF_REAL; GSYM REAL_OF_NUM_POW] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[SEX_PMULT_UNIT_MUL; PRIME_DIVEXP; IN_RATIONAL_FIELD;
    RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS]);;

let SJQ_PSQUARE_TWO = prove
 (`!n:int t:int a:int.
        ~(&2 divides n) /\ ~(&2 divides a) /\
        (&2 pow 3) divides (n pow 2 * a - t pow 2)
        ==> (a == &1) (mod &8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&2 divides (t:int))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) divides (n * n * a)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(&2:int) pow 3 divides (n pow 2 * a - t pow 2)`;
        `(&2:int) divides t`] THEN
      SPEC_TAC(`&2:int`,`w:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ; PRIME_2]];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:int` INT_ODD_SQUARE_MOD8) THEN
  MP_TAC(SPEC `t:int` INT_ODD_SQUARE_MOD8) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&2:int) pow 3 divides (n pow 2 * a - t pow 2)` THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  SPEC_TAC(`&8:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let SJQ_PSQUARE_ODD = prove
 (`!p:num n:int t:int a:int.
        prime p /\ ~(&p divides n) /\
        (&p pow 1) divides (n pow 2 * a - t pow 2)
        ==> ?x. (x pow 2 == a) (mod &p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_POW_1] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `u:int`)] THEN
  EXISTS_TAC `t * u:int` THEN
  MAP_EVERY UNDISCH_TAC
   [`(&p:int) divides (n pow 2 * a - t pow 2)`;
    `(n * u:int == &1) (mod &p)`] THEN
  SPEC_TAC(`&p:int`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

let SJQ_PSQUARE_TWO_REV = prove
 (`!a:int. (a == &1) (mod &8)
           ==> nf_psquare rational_field (rat_prime 2) (real_of_int a)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rat_prime] THEN
  MATCH_MP_TAC NF_PSQUARE_ONE THEN
  SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; SEX_RAT_PRIME_IDEAL; PRIME_2;
    IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS;
    RATIONAL_FIELD_CLAUSES; SEX_RAT_VAL_NUM; ARITH_EQ; INDEX_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `real_of_int a - &1 = real_of_int(a - &1)` SUBST1_TAC THENL
   [REWRITE_TAC[int_sub_th; int_of_num_th]; ALL_TAC] THEN
  SIMP_TAC[SEX_PMULT_INT; PRIME_2] THEN
  UNDISCH_TAC `(a:int == &1) (mod &8)` THEN CONV_TAC INT_REDUCE_CONV THEN
  SPEC_TAC(`&8:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let SJQ_PSQUARE_ODD_REV = prove
 (`!p:num a:int x:int.
        prime p /\ ~(p = 2) /\ ~(&p divides a) /\ (x pow 2 == a) (mod &p)
        ==> nf_psquare rational_field (rat_prime p) (real_of_int a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `real_of_int a`]
    NF_PSQUARE_ODD) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_REAL_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides x)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((&p:int) divides a)` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x pow 2 == a:int) (mod &p)`; `(&p:int) divides x`] THEN
    SPEC_TAC(`&p:int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:int`; `&1:int`; `&p:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `u:int`)] THEN
  EXISTS_TAC `real_of_int u` THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
     [UNDISCH_TAC `(x * &0:int == &1) (mod &p)` THEN
      SPEC_TAC(`&p:int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int a * real_of_int u pow 2 - &1 =
                real_of_int(a * u pow 2 - &1)` SUBST1_TAC THENL
   [REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rat_prime; SEX_PMULT_INT; INT_POW_1] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x pow 2 == a:int) (mod &p)`; `(x * u:int == &1) (mod &p)`] THEN
  SPEC_TAC(`&p:int`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

let RAT_PSQUARE_INT = prove
 (`!p a. prime p /\ ~(&p divides a)
        ==> (nf_psquare rational_field (rat_prime p) (real_of_int a) <=>
             if p = 2 then (a == &1) (mod &8) else ~legbit p a)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN EQ_TAC THENL
     [ASM_SIMP_TAC[SJQ_PSQUARE_APPROX; SJQ_PSQUARE_TWO];
      REWRITE_TAC[SJQ_PSQUARE_TWO_REV]];
    ASM_SMT_TAC[LEGBIT_PRIME; SJQ_PSQUARE_APPROX; SJQ_PSQUARE_ODD;
      SJQ_PSQUARE_ODD_REV]]);;

(* ------------------------------------------------------------------------- *)
(* Squarefree representatives of the nonzero rationals modulo squares.       *)
(* ------------------------------------------------------------------------- *)

let SJQ_SQUAREFREE_REP = prove
 (`!x. rational x /\ ~(x = &0)
       ==> ?d y. ~(d = &0) /\ squarefree(num_of_int(abs d)) /\
                 rational y /\ ~(y = &0) /\ x = real_of_int d * y pow 2`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_ALT]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `q:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `m * q:num` SQUAREFREE_DECOMPOSITION) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `r:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  SUBGOAL_THEN `&m / &q = &s * (&r / &q) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!m q e L. ~(q = &0) /\ m * q = e * L pow 2
                ==> m / q = e * (L / q) pow 2`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ; REAL_OF_NUM_MUL; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
   `abs x = c ==> x = c \/ x = --c`)) THENL
   [EXISTS_TAC `&s:int`; EXISTS_TAC `--(&s):int`] THEN
  ASM_SMT_TAC[REAL_DIV_EQ_0; RATIONAL_CLOSED]);;

let SJQ_VAL_SQUAREFREE_ODD = prove
 (`!p d y. prime p /\ ~(d = &0) /\ squarefree(num_of_int(abs d)) /\
           rational y /\ ~(y = &0) /\ p divides num_of_int(abs d)
           ==> ~(&2 divides
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p)
                   (real_of_int d * y pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `real_of_int d`;
                 `y pow 2`] NUMBER_FIELD_VALUATION_MUL) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `y:real`; `2`]
    NUMBER_FIELD_VALUATION_POW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_REAL_OF_INT; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS; REAL_POW_EQ_0; RATIONAL_CLOSED] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RAT_VAL_INT] THEN
  SUBGOAL_THEN `index p (num_of_int(abs d)) = 1` SUBST1_TAC THENL
   [ASM_SMT_TAC[PRIME_1; INDEX_EQ_0; SQUAREFREE_PRIME_INDEX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!w x:int. w divides (&1 + w * x) ==> w divides &1`)) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Translating 2-coverings by 2-torsion.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Exchanging the roles of (e1,d1) and (e2,d2).                              *)
(* ------------------------------------------------------------------------- *)

let SJT_SWAP_ID = prove
 (`!r:A ring e1 e2 e3 d1 d2 z1 z2 z3 w.
        e1 IN ring_carrier r /\ e2 IN ring_carrier r /\ e3 IN ring_carrier r /\
        d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        z3 IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r
              (ring_sub r (ring_mul r d2 (ring_pow r z2 2))
                          (ring_mul r d1 (ring_pow r z1 2)))
              (ring_mul r (ring_sub r e1 e2) (ring_pow r w 2)) =
            ring_neg r
             (ring_sub r
               (ring_sub r (ring_mul r d1 (ring_pow r z1 2))
                           (ring_mul r d2 (ring_pow r z2 2)))
               (ring_mul r (ring_sub r e2 e1) (ring_pow r w 2))) /\
            ring_sub r
              (ring_sub r (ring_mul r d2 (ring_pow r z2 2))
                          (ring_mul r (ring_mul r d2 d1) (ring_pow r z3 2)))
              (ring_mul r (ring_sub r e3 e2) (ring_pow r w 2)) =
            ring_sub r
             (ring_sub r
               (ring_sub r (ring_mul r d1 (ring_pow r z1 2))
                           (ring_mul r (ring_mul r d1 d2) (ring_pow r z3 2)))
               (ring_mul r (ring_sub r e3 e1) (ring_pow r w 2)))
             (ring_sub r
               (ring_sub r (ring_mul r d1 (ring_pow r z1 2))
                           (ring_mul r d2 (ring_pow r z2 2)))
               (ring_mul r (ring_sub r e2 e1) (ring_pow r w 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SJT_SWAP = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_full2_locsolv k P (e2,e1,e3) (d2,d1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_full2_locsolv] THEN STRIP_TAC THEN
  X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`z2:A`; `z1:A`; `z3:A`; `w:A`] THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` SJT_SWAP_ID)) THEN
  ASM_SMT_TAC[NF_PMULT_NEG; NF_PMULT_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Translation by the 2-torsion points (e1,0) and (e2,0).                    *)
(* ------------------------------------------------------------------------- *)

let SJT_TRANS_ID = prove
 (`!r:A ring e1 e2 e3 d1 d2 i z1 z2 z3 w.
        e1 IN ring_carrier r /\ e2 IN ring_carrier r /\ e3 IN ring_carrier r /\
        d1 IN ring_carrier r /\ d2 IN ring_carrier r /\ i IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        z3 IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r (ring_sub r e1 e2) i = ring_1 r
        ==> ring_sub r
              (ring_sub r
                (ring_mul r
                  (ring_mul r d1
                    (ring_mul r (ring_sub r e1 e2) (ring_sub r e1 e3)))
                  (ring_pow r w 2))
                (ring_mul r (ring_mul r d2 (ring_sub r e1 e2))
                  (ring_pow r (ring_mul r d1 z3) 2)))
              (ring_mul r (ring_sub r e2 e1)
                (ring_pow r (ring_mul r d1 z1) 2)) =
            ring_mul r (ring_mul r d1 (ring_sub r e1 e2))
             (ring_sub r
               (ring_sub r (ring_mul r d1 (ring_pow r z1 2))
                           (ring_mul r (ring_mul r d1 d2) (ring_pow r z3 2)))
               (ring_mul r (ring_sub r e3 e1) (ring_pow r w 2))) /\
            ring_sub r
              (ring_sub r
                (ring_mul r
                  (ring_mul r d1
                    (ring_mul r (ring_sub r e1 e2) (ring_sub r e1 e3)))
                  (ring_pow r w 2))
                (ring_mul r
                  (ring_mul r
                    (ring_mul r d1
                      (ring_mul r (ring_sub r e1 e2) (ring_sub r e1 e3)))
                    (ring_mul r d2 (ring_sub r e1 e2)))
                  (ring_pow r (ring_mul r i z2) 2)))
              (ring_mul r (ring_sub r e3 e1)
                (ring_pow r (ring_mul r d1 z1) 2)) =
            ring_mul r (ring_mul r d1 (ring_sub r e1 e3))
             (ring_sub r
               (ring_sub r (ring_mul r d1 (ring_pow r z1 2))
                           (ring_mul r d2 (ring_pow r z2 2)))
               (ring_mul r (ring_sub r e2 e1) (ring_pow r w 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Translation by (e1,0): (d1,d2) |-> (d1 (e1 - e2)(e1 - e3), d2 (e1 - e2)). *)
let SJT_TORSION1 = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\
        d1 IN ring_carrier k /\ ~(d1 = ring_0 k) /\ d2 IN ring_carrier k /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ring_mul k d1
                 (ring_mul k (ring_sub k e1 e2) (ring_sub k e1 e3)),
               ring_mul k d2 (ring_sub k e1 e2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_sub k e1 e2 IN ring_carrier k /\ ~(ring_sub k e1 e2 = ring_0 k) /\
    ring_sub k e1 e3 IN ring_carrier k /\
    ~(ring_sub k e1 e3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_sub k e1 e2) IN ring_carrier k /\
    ~(ring_inv k (ring_sub k e1 e2) = ring_0 k) /\
    ring_mul k (ring_sub k e1 e2) (ring_inv k (ring_sub k e1 e2)) =
    ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?C. abs(dedekind_valuation (ring_of_integers k,k) I P (d1:A)) +
        abs(dedekind_valuation (ring_of_integers k,k) I P
            (ring_sub k e1 e2:A)) = &C`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SLS_LOCSOLV_WEAK THEN EXISTS_TAC `C:num` THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k d1 (ring_sub k e1 e2):A`; `N + 2 * C`]
    SHS_PMULT_SCALE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k d1 (ring_sub k e1 e3):A`; `N + 2 * C`]
    SHS_PMULT_SCALE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(X_CHOOSE_TAC `M2:num`) THEN
  UNDISCH_TAC `nf_full2_locsolv k P (e1,e2,e3) (d1:A,d2)` THEN
  REWRITE_TAC[nf_full2_locsolv] THEN
  DISCH_THEN(MP_TAC o SPEC `M1 + M2:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `?u:A. (u = w \/ u = ring_mul k d1 z3 \/
           u = ring_mul k (ring_inv k (ring_sub k e1 e2)) z2 \/
           u = ring_mul k d1 z1) /\
          ~(u = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P u <= &C`
  (X_CHOOSE_THEN `u:A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   [UNDISCH_TAC
     `~(nf_pmult k P 1 z1 /\ nf_pmult k P 1 z2 /\ nf_pmult k P 1 z3 /\
        nf_pmult k P 1 (w:A))` THEN
    UNDISCH_TAC
     `abs(dedekind_valuation (ring_of_integers k,k) I P (d1:A)) +
      abs(dedekind_valuation (ring_of_integers k,k) I P (ring_sub k e1 e2:A))
        = &C` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_mul k d1 z1:A` THEN
      ASM_SMT_TAC[SLS_UNIT_SCALE];
      EXISTS_TAC `ring_mul k (ring_inv k (ring_sub k e1 e2)) z2:A` THEN
      ASM_SMT_TAC[SLS_UNIT_SCALE; NUMBER_FIELD_VALUATION_INV];
      EXISTS_TAC `ring_mul k d1 z3:A` THEN
      ASM_SMT_TAC[SLS_UNIT_SCALE];
      EXISTS_TAC `w:A` THEN
      ASM_SMT_TAC[NF_PINT_UNIT]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w:A`; `ring_mul k d1 z3:A`;
    `ring_mul k (ring_inv k (ring_sub k e1 e2)) z2:A`;
    `ring_mul k d1 z1:A`; `u:A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e2:A`; `e3:A`; `d1:A`; `d2:A`;
                 `ring_inv k (ring_sub k e1 e2):A`;
                 `z1:A`; `z2:A`; `z3:A`; `w:A`] SJT_TRANS_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[]);;

let NF_FULL2_LOCSOLV_TORSION = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        d1 IN ring_carrier k /\ ~(d1 = ring_0 k) /\
        d2 IN ring_carrier k /\ ~(d2 = ring_0 k) /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_full2_locsolv k P (e1,e2,e3)
              (ring_mul k d1
                 (ring_mul k (ring_sub k e1 e2) (ring_sub k e1 e3)),
               ring_mul k d2 (ring_sub k e1 e2)) /\
            nf_full2_locsolv k P (e1,e2,e3)
              (ring_mul k d1 (ring_sub k e2 e1),
               ring_mul k d2
                 (ring_mul k (ring_sub k e2 e1) (ring_sub k e2 e3)))`,
  ASM_SMT_TAC[SJT_TORSION1; SJT_SWAP; RING_MUL; RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Facts about the prime qZ, and valuations at it in real form.              *)
(* ------------------------------------------------------------------------- *)

let SJL_PRIME = prove
 (`!q. prime q
       ==> number_field rational_field /\
           prime_ideal (ring_of_integers rational_field) (rat_prime q) /\
           ~(rat_prime q = {ring_0 rational_field}) /\
           ~(rat_prime q = {&0}) /\
           ring_char(nf_residue_field rational_field (rat_prime q)) = q`,
  ASM_SMT_TAC[RAT_PRIME_FACTS; NUMBER_FIELD_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES]);;

let SJL_VAL = prove
 (`!q. prime q
       ==> (!x. rational x
                ==> dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I
                      (rat_prime q)
                      (--x) =
                    dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I
                      (rat_prime q) x) /\
           (!x y. rational x /\ rational y /\ ~(x = &0) /\ ~(y = &0)
                  ==> dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime q)
                        (x * y) =
                      dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime q) x +
                      dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime q) y) /\
           (!x n. rational x /\ ~(x = &0)
                  ==> dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime q)
                        (x pow n) =
                      &n *
                      dedekind_valuation
                        (ring_of_integers rational_field,rational_field) I
                        (rat_prime q) x) /\
           (!x. rational x /\ ~(x = &0)
                ==> dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I
                      (rat_prime q)
                      (inv x) =
                    --(dedekind_valuation
                       (ring_of_integers rational_field,rational_field) I
                       (rat_prime q)
                         x)) /\
           (!n. ~(n = 0)
                ==> dedekind_valuation
                      (ring_of_integers rational_field,rational_field) I
                      (rat_prime q)
                      (&n) = &(index q n))`,
  ASM_SMT_TAC[SJL_PRIME; NUMBER_FIELD_VALUATION_NEG;
    NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
    NUMBER_FIELD_VALUATION_INV; rat_prime; SEX_RAT_VAL_NUM; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS]);;

let SJL_PINT_PMULT = prove
 (`!P x n. rational x /\ ~(x = &0)
           ==> (nf_pint rational_field P x <=>
                &0 <= dedekind_valuation
                  (ring_of_integers rational_field,rational_field) I P x) /\
               (nf_pmult rational_field P n x <=>
                &n <= dedekind_valuation
                  (ring_of_integers rational_field,rational_field) I P x)`,
  SIMP_TAC[nf_pint; nf_pmult; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]);;

let SJL_TWO_ODD = prove
 (`~((&2:int) divides &1)`,
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Even valuations: divide out squares of powers of q.                       *)
(* ------------------------------------------------------------------------- *)

let SJL_EVEN_SCALE = prove
 (`!q x. prime q /\ rational x /\ ~(x = &0) /\
         &2 divides dedekind_valuation
           (ring_of_integers rational_field,rational_field) I (rat_prime q) x
         ==> ?t. rational t /\ ~(t = &0) /\
                 dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime q)
                   (x * t pow 2) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `k:int` THEN DISCH_TAC THEN
  MP_TAC(SPEC `q:num` SJL_VAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `dedekind_valuation (ring_of_integers rational_field,rational_field) I
     (rat_prime q) (&q) = &1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_SIMP_TAC[INDEX_REFL; ARITH_RULE `2 <= q ==> ~(q = 0) /\ ~(q <= 1)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&q = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_OF_NUM_EQ; PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. rational t /\ ~(t = &0) /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) t = --k`
  MP_TAC THENL
   [DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
      (SPEC `k:int` INT_IMAGE) THENL
     [EXISTS_TAC `inv(&q pow n)`; EXISTS_TAC `&q pow n`] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_INV_EQ_0; REAL_POW_EQ_0] THEN
    INT_ARITH_TAC;
    ASM_SMT_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* Legendre bits and Monsky rows.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Legendre bits: multiplicativity and products over sets of primes.         *)
(* ------------------------------------------------------------------------- *)

let SJM_LEGBIT_JACOBI = prove
 (`!q a:int. prime q /\ ~(&q divides a)
             ==> int_jacobi(a,&q) = if legbit q a then --(&1) else &1`,
  ASM_SMT_TAC[legbit; SQR_INT_JACOBI_PRIME]);;

let SJM_LEGBIT_MUL = prove
 (`!q a b:int. prime q /\ ~(&q divides a) /\ ~(&q divides b)
               ==> (legbit q (a * b) <=> ~(legbit q a <=> legbit q b))`,
  ASM_SMT_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME; INT_JACOBI_LMUL;
    SJM_LEGBIT_JACOBI]);;

let SJM_LEGBIT_1 = prove
 (`!q. ~legbit q (&1)`,
  ASM_SMT_TAC[legbit; INT_JACOBI_1]);;

let SJM_LEGBIT_NPRODUCT = prove
 (`!q s. prime q /\ FINITE s /\ (!p. p IN s ==> ~(q divides p))
         ==> ~(q divides nproduct s (\p. p)) /\
             (legbit q (&(nproduct s (\p. p))) <=>
              ODD(CARD {p | p IN s /\ legbit q (&p)}))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES;
                ODD; DIVIDES_ONE; SJM_LEGBIT_1] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; PRIME_DIVPROD_EQ; GSYM INT_OF_NUM_MUL;
    SJM_LEGBIT_MUL; GSYM num_divides] THEN
  ASM_CASES_TAC `legbit q (&x)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `{p | p IN x INSERT s /\ legbit q (&p)} =
      x INSERT {p | p IN s /\ legbit q (&p)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_RESTRICT; IN_ELIM_THM; ODD]];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

let SJM_ODD_CARD_DIFF = prove
 (`!s t:A->bool.
        FINITE s /\ t SUBSET s
        ==> (ODD(CARD(s DIFF t)) <=> ~(ODD(CARD s) <=> ODD(CARD t)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_DIFF] THEN
  ASM_SMT_TAC[CARD_SUBSET; ODD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The bit at q of the unit part of prod U * (prod Q)^[q in U] is            *)
(* monsky_row.                                                               *)
(* ------------------------------------------------------------------------- *)

let SJM_ROW_BIT = prove
 (`!Q U q.
        FINITE Q /\ (!p. p IN Q ==> prime p) /\ U SUBSET Q /\ q IN Q
        ==> ~(q divides nproduct (U DELETE q) (\p. p) *
                        (if q IN U then nproduct (Q DELETE q) (\p. p)
                         else 1)) /\
            (legbit q (&(nproduct (U DELETE q) (\p. p) *
                         (if q IN U then nproduct (Q DELETE q) (\p. p)
                          else 1))) <=>
             monsky_row Q U q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN Q DELETE q ==> ~(q divides p)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:num->bool) DELETE q SUBSET Q DELETE q` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `Q DELETE (q:num)`] SJM_LEGBIT_NPRODUCT) THEN
  MP_TAC(SPECL [`q:num`; `U DELETE (q:num)`] SJM_LEGBIT_NPRODUCT) THEN
  ASM_SIMP_TAC[FINITE_DELETE; FINITE_SUBSET] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; STRIP_TAC] THEN STRIP_TAC THEN
  REWRITE_TAC[monsky_row] THEN
  ASM_CASES_TAC `(q:num) IN U` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THENL
   [ASM_SIMP_TAC[PRIME_DIVPROD_EQ; GSYM INT_OF_NUM_MUL; SJM_LEGBIT_MUL;
                 GSYM num_divides] THEN
    SUBGOAL_THEN
     `{j | j IN Q /\ ~(j = q) /\ legbit q (&j) /\ ~(j IN U)} =
      {p | p IN Q DELETE q /\ legbit q (&p)} DIFF
      {p | p IN U DELETE q /\ legbit q (&p)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_DELETE] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SJM_ODD_CARD_DIFF o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local square condition at an odd prime for a unit times a square.     *)
(* ------------------------------------------------------------------------- *)

let SJM_NPRODUCT_SPLIT = prove
 (`!s q. FINITE s
         ==> nproduct s (\p. p) =
             (if q IN s then q else 1) * nproduct (s DELETE q) (\p. p)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[NPRODUCT_DELETE];
    ASM_SIMP_TAC[SET_RULE `~((a:num) IN s) ==> s DELETE a = s`;
                 MULT_CLAUSES]]);;

let SJM_PSQUARE_UNIT_SQ = prove
 (`!q x a:int.
        prime q /\ ~(q = 2) /\ ~(&q divides x) /\ ~(a = &0)
        ==> (nf_psquare rational_field (rat_prime q)
               (real_of_int x * real_of_int a pow 2) <=>
             ~legbit q x)`,
  ASM_SMT_TAC[RAT_PRIME_FACTS; NF_PSQUARE_SQUARES; NUMBER_FIELD_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
    RATIONAL_REAL_OF_INT; RAT_PSQUARE_INT]);;

(* ------------------------------------------------------------------------- *)
(* Squarefree numbers and products of sets of primes.                        *)
(* ------------------------------------------------------------------------- *)

let SJS_EVEN_INDEX_SQF = prove
 (`!n q. squarefree n /\ prime q ==> (EVEN(index q n) <=> ~(q divides n))`,
  ASM_SMT_TAC[SQUAREFREE_PRIME_INDEX; INDEX_EQ_0; PRIME_1]);;

let SJS_PRIME_DIVIDES_PROD = prove
 (`!q U. prime q /\ FINITE U /\ (!p. p IN U ==> prime p)
         ==> (q divides nproduct U (\p. p) <=> q IN U)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[COPRIME_NPRODUCT_EQ; DISTINCT_PRIME_COPRIME;
     PRIME_COPRIME_EQ];
    DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
    CONV_TAC NUMBER_RULE]);;

let SJS_PROD_NZ = prove
 (`!U. FINITE U /\ (!p. p IN U ==> prime p) ==> ~(nproduct U (\p. p) = 0)`,
  SIMP_TAC[NPRODUCT_EQ_0] THEN MESON_TAC[PRIME_0]);;

(* ------------------------------------------------------------------------- *)
(* Valuations at pZ in real form.                                            *)
(* ------------------------------------------------------------------------- *)

let SJF_VAL = prove
 (`!q v. prime q /\
   dedekind_valuation (ring_of_integers rational_field,rational_field) I
   (rat_prime q) = v
         ==> (!x y. rational x /\ rational y /\ ~(x = &0) /\ ~(y = &0)
                    ==> v(x * y) = v x + v y) /\
             (!x n. rational x /\ ~(x = &0) ==> v(x pow n) = &n * v x) /\
             (!x. rational x /\ ~(x = &0) ==> v(inv x) = --(v x)) /\
             (!x. rational x ==> v(--x) = v x) /\
             (!x y. rational x /\ rational y /\ ~(x = &0) /\ v x < v y
                    ==> v(x + y) = v x) /\
             v(&1) = &0 /\
             (~(q = 3) ==> v(&3) = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[SJL_VAL; ARITH_EQ; INDEX_1; INT_OF_NUM_EQ; INDEX_EQ_0;
               DIVIDES_PRIME_PRIME; PRIME_CONV `prime 3`] THEN
  ASM_SMT_TAC[SEX_RAT_PRIME_IDEAL; rat_prime; RATIONAL_FIELD_CLAUSES;
    NUMBER_FIELD_VALUATION_ADD_STRICT; NUMBER_FIELD_RATIONAL_FIELD;
    IN_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A parity lemma: if 2a = b + 2c then b is even.                            *)
(* ------------------------------------------------------------------------- *)

let SJF_PARITY = prove
 (`!a b c:int. &2 * a = b + c + c ==> &2 divides b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `a - c:int` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_monsky_iface;;
type_invention_error := ellport_monsky_tie;;
