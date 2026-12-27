(* ========================================================================= *)
(* Legendre bits and parities of counts: lemmas on the Legendre bits of      *)
(* monsky.ml and on the cardinalities of restricted sets.                    *)
(*                                                                           *)
(* - The bit of u at q is the bit of an inverse of u modulo q                *)
(*   (SNR_LEGBIT_INV), and both bits occur on the classes prime to an odd    *)
(*   prime q (SNR_LEGBIT_EXISTS).                                            *)
(* - Quadratic reciprocity in bits (LEGBIT_RECIPROCITY).                     *)
(* - Products of odd numbers modulo 4, and the parities of the               *)
(*   cardinalities of sets cut out of a finite set by a condition: over a    *)
(*   disjoint union, for a symmetric difference, with an element inserted    *)
(*   or deleted.                                                             *)
(* - The product of a finite set of primes is squarefree, and its prime      *)
(*   divisors are the primes of the set (SNC_PRIME_SUPPORT).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 101 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/quaternary.ml";;
needs "Elliptic/monsky.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_monskycon_iface = !the_interface;;
let ellport_monskycon_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Legendre bits of inverses, and of the classes prime to an odd prime.      *)
(* ------------------------------------------------------------------------- *)

(* The bit of u is the bit of an inverse of u.                               *)

let SNR_LEGBIT_INV = prove
 (`!q a u:int. (a * u == &1) (mod &q) ==> (legbit q u <=> legbit q a)`,
  ASM_SMT_TAC[legbit; INT_JACOBI_CONG; INT_JACOBI_LMUL;
    INT_JACOBI_CASES]);;

(* Both bits occur on the classes prime to an odd prime q.                   *)

let SNR_LEGBIT_EXISTS = prove
 (`!q b. prime q /\ ~(q = 2)
         ==> ?r:int. coprime(r,&q) /\ (legbit q r <=> b)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `3 <= (q:num)` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM QUADRATIC_NONRESIDUE_EXISTS] THEN
    ASM_SMT_TAC[LEGBIT_PRIME; INT_OF_NUM_POWER_RESIDUE; num_coprime;
      COPRIME_SYM];
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[INT_COPRIME_1; SJM_LEGBIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Legendre bits: reciprocity, [-1/p], and parities of counts.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Quadratic reciprocity, with [-1/p] from QUADRATIC_RESIDUE_MINUS1.         *)
(* ------------------------------------------------------------------------- *)

let LEGBIT_RECIPROCITY = prove
 (`!p q. prime p /\ prime q /\ ~(p = q) /\ ~(p = 2) /\ ~(q = 2)
        ==> (legbit p (&q) <=>
             ~(legbit q (&p) <=> legbit p (-- &1) /\ legbit q (-- &1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD p /\ ODD q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL QUADRATIC_RECIPROCITY) THEN
  MP_TAC(SPEC `p:num` QUADRATIC_RESIDUE_MINUS1) THEN
  MP_TAC(SPEC `q:num` QUADRATIC_RESIDUE_MINUS1) THEN
  ASM_SIMP_TAC[LEGBIT_PRIME; SLG_ODD_MOD4; INTEGER_RULE
   `!x n:int. (x == --(&1)) (mod n) <=> (x + &1 == &0) (mod n)`] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Counting: products of odd numbers modulo 4, and the parity of a count of  *)
(* a symmetric difference.                                                   *)
(* ------------------------------------------------------------------------- *)

let SNQ_MOD4_RES = prove
 (`!a b. a < 4 /\ b < 4 /\ a MOD 2 = 1 /\ b MOD 2 = 1
         ==> ((a * b) MOD 4 = 3 <=> ~(a = 3 <=> b = 3))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let SNQ_MOD4_MUL = prove
 (`!x y. ODD x /\ ODD y
         ==> ((x * y == 3) (mod 4) <=>
              ~((x == 3) (mod 4) <=> (y == 3) (mod 4)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  MP_TAC(SPECL [`x:num`; `2`; `2`] MOD_MOD) THEN
  MP_TAC(SPECL [`y:num`; `2`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[SNQ_MOD4_RES]);;

let SNQ_ODD_CARD_INSERT = prove
 (`!(P:A->bool) x s.
        FINITE s /\ ~(x IN s)
        ==> (ODD(CARD {y | y IN x INSERT s /\ P y}) <=>
             ~(P x <=> ODD(CARD {y | y IN s /\ P y})))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(P:A->bool) x` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{y | y IN x INSERT s /\ (P:A->bool) y} =
                  x INSERT {y | y IN s /\ P y}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_RESTRICT; IN_ELIM_THM; ODD]];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let SNQ_NPRODUCT_MOD4 = prove
 (`!s. FINITE s /\ (!p. p IN s ==> ODD p)
       ==> ODD(nproduct s (\p. p)) /\
           ((nproduct s (\p. p) == 3) (mod 4) <=>
            ODD(CARD {p | p IN s /\ (p == 3) (mod 4)}))`,
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES;
                ODD; CONG] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_IN_INSERT; NPRODUCT_CLAUSES; ODD_MULT; SNQ_MOD4_MUL;
    SNQ_ODD_CARD_INSERT]);;

let SNQ_ODD_CARD_XOR = prove
 (`!(P:A->bool) Q s.
        FINITE s
        ==> (ODD(CARD {x | x IN s /\ ~(P x <=> Q x)}) <=>
             ~(ODD(CARD {x | x IN s /\ P x}) <=>
               ODD(CARD {x | x IN s /\ Q x})))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES; ODD];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SNQ_ODD_CARD_INSERT] THEN
    CONV_TAC TAUT]);;

let SNQ_COUNT_MINUS1 = prove
 (`!s. FINITE s /\ (!q. q IN s ==> prime q /\ ~(q = 2))
       ==> (ODD(CARD {q | q IN s /\ legbit q (-- &1)}) <=>
            (nproduct s (\q. q) == 3) (mod 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SNQ_NPRODUCT_MOD4) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
  ASM_CASES_TAC `(q:num) IN s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `prime q /\ ~(q = 2) /\ ODD q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUADRATIC_RESIDUE_MINUS1; LEGBIT_PRIME; SLG_ODD_MOD4;
    INTEGER_RULE
     `!x n:int. (x == --(&1)) (mod n) <=> (x + &1 == &0) (mod n)`]);;

let SNQ_PRIME_NDIV = prove
 (`!B J q j. DISJOINT B J /\ q IN B /\ j IN J /\ prime q /\ prime j
             ==> ~(q divides j) /\ ~(j divides q)`,
  REWRITE_TAC[IN_DISJOINT] THEN MESON_TAC[DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Counts over a disjoint union, a singleton and an injective image.         *)
(* ------------------------------------------------------------------------- *)

let SNW_CARD_UNION_RESTRICT = prove
 (`!s t P:A->bool.
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> CARD {x | x IN s UNION t /\ P x} =
            CARD {x | x IN s /\ P x} + CARD {x | x IN t /\ P x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN s UNION t /\ (P:A->bool) x} =
    {x | x IN s /\ P x} UNION {x | x IN t /\ P x}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_UNION THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ASM SET_TAC[]);;

let SNW_CARD_SING_RESTRICT = prove
 (`!a P:A->bool. CARD {x | x IN {a} /\ P x} = if P a then 1 else 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SING] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `{x | x = a /\ (P:A->bool) x} = {a}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_SING]];
    SUBGOAL_THEN `{x | x = a /\ (P:A->bool) x} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES]]]);;

let SNW_CARD_IMAGE_RESTRICT = prove
 (`!f:A->B s P.
        FINITE s /\ (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> CARD {y | y IN IMAGE f s /\ P y} = CARD {x | x IN s /\ P(f x)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | y IN IMAGE (f:A->B) s /\ P y} = IMAGE f {x | x IN s /\ P(f x)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[IN_ELIM_THM;
    FINITE_RESTRICT] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Counting lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let SNW_RESTRICT_EQ = prove
 (`!s P Q:A->bool.
        (!x. x IN s ==> (P x <=> Q x))
        ==> {x | x IN s /\ P x} = {x | x IN s /\ Q x}`,
  SET_TAC[]);;

let SNW_RESTRICT_EMPTY = prove
 (`!s P:A->bool. (!x. x IN s ==> ~P x) ==> CARD {x | x IN s /\ P x} = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN s /\ (P:A->bool) x} = {}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES]]);;

let SNW_ODD_CARD_PAIR = prove
 (`!s a c R:A->bool.
        a IN s /\ c IN s /\ ~(a = c)
        ==> (ODD(CARD {q | q IN s /\ (q = a \/ q = c) /\ R q}) <=>
             ~(R a <=> R c))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(R:A->bool) a` THEN ASM_CASES_TAC `(R:A->bool) c` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{q | q IN s /\ (q = a \/ q = c) /\ (R:A->bool) q} = {a,c}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY];
    SUBGOAL_THEN `{q | q IN s /\ (q = a \/ q = c) /\ (R:A->bool) q} = {a}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `{q | q IN s /\ (q = a \/ q = c) /\ (R:A->bool) q} = {c}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `{q | q IN s /\ (q = a \/ q = c) /\ (R:A->bool) q} = {}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CARD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* Parities of cardinalities of restricted sets.                             *)
(* ------------------------------------------------------------------------- *)

let SNV_ODD_COND = prove
 (`!b. ODD(if b then 1 else 0) <=> b`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ARITH]);;

let SNV_ODD_CARD_CONST2 = prove
 (`!s P b. ODD(CARD {x:A | x IN s /\ P x /\ b}) <=>
           b /\ ODD(CARD {x | x IN s /\ P x})`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; CARD_CLAUSES; ODD]);;

let SNV_ODD_CARD_EQ = prove
 (`!s a P. ODD(CARD {x:A | x IN s /\ a = x /\ P x}) <=> a IN s /\ P a`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(a:A) IN s /\ P a` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{x:A | x IN s /\ a = x /\ P x} = {a}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_SING; ARITH]];
    SUBGOAL_THEN `{x:A | x IN s /\ a = x /\ P x} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES; ARITH]]]);;

let SNV_ODD_CARD_DELETE = prove
 (`!s a P:A->bool.
        FINITE s /\ a IN s
        ==> (ODD(CARD {x | x IN s /\ P x}) <=>
             ~(P a <=> ODD(CARD {x | x IN s DELETE a /\ P x})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:A->bool`; `a:A`; `s DELETE (a:A)`]
    SNQ_ODD_CARD_INSERT) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INSERT_DELETE]);;

(* ------------------------------------------------------------------------- *)
(* Products of finite sets of primes, and of numbers that are 1 modulo n.    *)
(* ------------------------------------------------------------------------- *)

let SNC_PRIME_SUPPORT = prove
 (`!U. FINITE U /\ (!q. q IN U ==> prime q)
       ==> squarefree(nproduct U (\q. q)) /\
           {q | prime q /\ q divides nproduct U (\q. q)} = U`,
  ASM_SMT_TAC[SQUAREFREE_NPRODUCT; PRIME_IMP_SQUAREFREE; pairwise;
    DISTINCT_PRIME_COPRIME; SJS_PRIME_DIVIDES_PROD]);;

let SNC_NPRODUCT_CONG1 = prove
 (`!n s. FINITE s /\ (!q. q IN s ==> (q == 1) (mod n))
         ==> (nproduct s (\q. q) == 1) (mod n)`,
  ASM_SMT_TAC[CONG_NPRODUCT; NPRODUCT_ONE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_monskycon_iface;;
type_invention_error := ellport_monskycon_tie;;
