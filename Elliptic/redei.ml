(* ========================================================================= *)
(* Redei's theorem on the parity of the genus class number: for an odd       *)
(* squarefree d > 1 the number of squares in the ideal class group of        *)
(* Q(sqrt(-d)) is odd iff the Redei matrix of d has only the trivial kernel  *)
(* vectors (REDEI_GENUS_PARITY). After L. Redei,                             *)
(* "Arithmetischer Beweis des Satzes ueber die Anzahl der durch vier         *)
(* teilbaren Invarianten der absoluten Klassengruppe im quadratischen        *)
(* Zahlkoerper", J. reine angew. Math. 171 (1934), in the form of A. Smith,  *)
(* "The congruent numbers have positive natural density" (the paragraph      *)
(* before Table 1), and of Y. Tian, X. Yuan and S. Zhang, "Genus periods,    *)
(* genus points and congruent number problem", Asian J. Math. 21 (2017).     *)
(*                                                                           *)
(* For a squarefree d > 1 the number of squares in the class group of        *)
(* K = Q(sqrt(-d)) is odd iff 1 and d are the only squarefree divisors m of  *)
(* the discriminant of K that are norms from K, i.e. for which               *)
(* u^2 + d v^2 = m w^2 has an integer solution with w <> 0                   *)
(* (IMAGINARY_QUADRATIC_GENUS_ODD of ANT/quadratic_ambiguous.ml; for         *)
(* genus_class_number d, which is defined with the field                     *)
(* quadratic_ring rational_field (&0,-- &d), QUADRATIC_RATIONAL_GENUS_ODD).  *)
(* This file turns the norm condition into linear equations over the field   *)
(* of two elements.                                                          *)
(*                                                                           *)
(* - Legendre's theorem for a x^2 + b y^2 = c z^2 with a, b, c positive,     *)
(*   squarefree and pairwise coprime, the conditions at the primes of a and  *)
(*   b written with Legendre bits (RDI_LEGENDRE_BITS).                       *)
(* - For a finite set Q of odd primes with product d, a subset U and a bit   *)
(*   e, the number 2^e prod(U) is a norm from Q(sqrt(-d)) iff the indicator  *)
(*   vector of U satisfies the rows of the Redei matrix of Q with right-hand *)
(*   side e [2/p] (RDI_ROWS_CONIC_SET, REDEI_ROWS_CONIC): u^2 + d v^2 =      *)
(*   2^e a w^2 with a = prod(U), b = prod(Q - U) is a x^2 + b y^2 = 2^e z^2  *)
(*   (RDI_CONIC_SHAPE), and the row of p is the bit of b at p in U and the   *)
(*   bit of a at p outside U (RDI_ROW_BIT). There is no condition at the     *)
(*   prime 2.                                                                *)
(* - The squarefree divisors m of 2 d, d odd and squarefree, are the numbers *)
(*   2^e prod(U), and m = 1, m = d are the two trivial vectors               *)
(*   (RDI_DIVISOR_VECTOR, RDI_VECTOR_DIVISOR); so redei_odd d says that 1    *)
(*   and d are the only norms among the squarefree divisors of 2 d, even     *)
(*   ones allowed only for d = 1 (mod 4) (REDEI_ODD_NORMS). These are the    *)
(*   squarefree divisors of the discriminant (RDI_DISC_DIVIDES).             *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 19 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/legendre.ml";;
needs "Elliptic/h10examples.ml";;
needs "Elliptic/tyzgenus.ml";;
needs "ANT/quadratic_ambiguous.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_redei_iface = !the_interface;;
let ellport_redei_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A row of the Redei matrix is the Legendre bit of a product of primes: at  *)
(* p in U the product of the primes outside U, at p outside U the product    *)
(* of the primes of U.                                                       *)
(* ------------------------------------------------------------------------- *)

let RDI_ROW_BIT = prove
 (`!Q U p.
        FINITE Q /\ (!q. q IN Q ==> prime q) /\ U SUBSET Q /\ p IN Q
        ==> (monsky_row Q U p <=>
             legbit p (&(nproduct (if p IN U then Q DIFF U else U)
                                  (\q. q)):int))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `if p IN U then Q DIFF U else U:num->bool`]
    SJM_LEGBIT_NPRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; DIVIDES_PRIME_PRIME];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[monsky_row] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[]);;

(* The bit of n or of 2 n at an odd prime.                                   *)

let RDI_LEGBIT_TWO_MUL = prove
 (`!p e n. prime p /\ ~(p = 2) /\ ~(p divides n)
           ==> (legbit p (&((if e then 2 else 1) * n):int) <=>
                ~(e /\ legbit p (&2:int) <=> legbit p (&n:int)))`,
  ASM_SMT_TAC[MULT_CLAUSES; INT_OF_NUM_MUL; SJM_LEGBIT_MUL; num_divides;
    DIVIDES_PRIME_PRIME; PRIME_2]);;

(* ------------------------------------------------------------------------- *)
(* The norm equation as a diagonal ternary form: for a squarefree a, a       *)
(* solution of u^2 + a b v^2 = c a w^2 has a | u.                            *)
(* ------------------------------------------------------------------------- *)

let RDI_SQUAREFREE_DIVIDES_SQUARE = prove
 (`!a (u:int). squarefree a /\ (&a:int) divides u pow 2
               ==> (&a:int) divides u`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
  REWRITE_TAC[INT_ABS_POW] THEN
  ASM_SMT_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_OF_NUM_POW; num_divides;
    SQUAREFREE_DIVIDES; PRIME_DIVEXP]);;

let RDI_CONIC_SHAPE = prove
 (`!a b c.
        0 < a /\ 0 < b /\ 0 < c /\ squarefree a
        ==> ((?u v w:int.
                 ~(w = &0) /\
                 u pow 2 + &(a * b) * v pow 2 = &(c * a) * w pow 2) <=>
             (?x y z:int.
                 ~(x = &0 /\ y = &0 /\ z = &0) /\
                 &a * x pow 2 + &b * y pow 2 + -- &c * z pow 2 = &0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RDI_SQUAREFREE_DIVIDES_SQUARE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&c * (w:int) pow 2 - &b * (v:int) pow 2` THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
      REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM]] THEN
    X_GEN_TAC `x:int` THEN DISCH_THEN SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `v:int`; `w:int`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_RING
     `!a:int. ~(a = &0) /\ a * p = &0 ==> p = &0`) THEN
    EXISTS_TAC `&a:int` THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`&a * x:int`; `y:int`; `z:int`] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`&a:int`; `&b:int`; `&1:int`; `x:int`; `y:int`;
                    `&0:int`] SLG_POS_ZERO) THEN
      ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      CONV_TAC INT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Legendre's theorem for a x^2 + b y^2 = c z^2 with positive coefficients:  *)
(* b c is a square modulo a, c a is a square modulo b and -a b is a square   *)
(* modulo c; the first two conditions prime by prime.                        *)
(* ------------------------------------------------------------------------- *)

let RDI_LEGENDRE_BITS = prove
 (`!a b c.
        squarefree a /\ squarefree b /\ squarefree c /\
        coprime(a,b) /\ coprime(b,c) /\ coprime(c,a)
        ==> ((?x y z:int.
                 ~(x = &0 /\ y = &0 /\ z = &0) /\
                 &a * x pow 2 + &b * y pow 2 + -- &c * z pow 2 = &0) <=>
             (!p. prime p /\ p divides a ==> ~legbit p (&(b * c):int)) /\
             (!p. prime p /\ p divides b ==> ~legbit p (&(c * a):int)) /\
             (?r:int. (r pow 2 == -- &(a * b)) (mod &c)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LEGENDRE; INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
    INT_COPRIME_LNEG; INT_COPRIME_RNEG; GSYM num_coprime;
    INT_ARITH `~(&0:int < -- &c)`; INT_ARITH `~(&a:int < &0)`;
    INTEGER_RULE `!x y n:int. (x == y) (mod --n) <=> (x == y) (mod n)`;
    INT_ARITH `--(&b * -- &c):int = &b * &c`;
    INT_ARITH `--(-- &c * &a):int = &c * &a`; INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[SQUARE_MOD_SQUAREFREE; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
    num_divides; LEGBIT_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Norms and the rows of the Redei matrix. Q is a finite set of odd primes   *)
(* with product d, U a subset, a = prod(U), b = prod(Q - U), c = 2^e. Then   *)
(* u^2 + d v^2 = c a w^2 is soluble with w <> 0 iff a x^2 + b y^2 = c z^2    *)
(* is, nontrivially; -a b is a square modulo c, and the conditions at the    *)
(* primes p of a and of b are [c b/p] = 0 and [c a/p] = 0, which is          *)
(* row_p(U) = e [2/p].                                                       *)
(* ------------------------------------------------------------------------- *)

let RDI_ROWS_CONIC_SET = prove
 (`!Q U e.
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q = 2)) /\ U SUBSET Q
        ==> ((?u v w:int.
                 ~(w = &0) /\
                 u pow 2 + &(nproduct Q (\q. q)) * v pow 2 =
                 &((if e then 2 else 1) * nproduct U (\q. q)) * w pow 2) <=>
             (!p. p IN Q
                  ==> (monsky_row Q U p <=> e /\ legbit p (&2:int))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(U:num->bool) /\ FINITE(Q DIFF U:num->bool) /\
    (!q:num. q IN U ==> prime q) /\ (!q:num. q IN Q DIFF U ==> prime q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC `Q:num->bool` SNC_PRIME_SUPPORT) THEN
  MP_TAC(SPEC `Q DIFF U:num->bool` SNC_PRIME_SUPPORT) THEN
  MP_TAC(SPEC_ALL SNC_PRIME_SUPPORT) THEN
  MP_TAC(SPEC `Q DIFF U:num->bool` SJS_PROD_NZ) THEN
  MP_TAC(SPEC_ALL SJS_PROD_NZ) THEN
  MP_TAC(ISPECL [`\q:num. q`; `Q DIFF U:num->bool`] TZG_ODD_NPRODUCT) THEN
  MP_TAC(ISPECL [`\q:num. q`; `U:num->bool`] TZG_ODD_NPRODUCT) THEN
  SUBGOAL_THEN
   `nproduct Q (\q:num. q) =
    nproduct U (\q. q) * nproduct (Q DIFF U) (\q. q)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) NPRODUCT_UNION o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = nproduct U (\q:num. q)` THEN
  ABBREV_TAC `b = nproduct (Q DIFF U) (\q:num. q)` THEN
  ABBREV_TAC `c = if e then 2 else 1` THEN
  DISCH_THEN(fun th -> SUBGOAL_THEN `ODD a` ASSUME_TAC THENL
   [REWRITE_TAC[th] THEN ASM_MESON_TAC[PRIME_ODD; SUBSET]; ALL_TAC]) THEN
  DISCH_THEN(fun th -> SUBGOAL_THEN `ODD b` ASSUME_TAC THENL
   [REWRITE_TAC[th; IN_DIFF] THEN ASM_MESON_TAC[PRIME_ODD]; ALL_TAC]) THEN
  REWRITE_TAC[SQUAREFREE_MUL; EXTENSION; IN_ELIM_THM; IN_DIFF] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < c /\ squarefree c /\ coprime(b,c) /\ coprime(c,a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_2; COPRIME_1; SQUAREFREE_1; PRIME_IMP_SQUAREFREE;
     PRIME_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RDI_CONIC_SHAPE; LT_NZ; RDI_LEGENDRE_BITS] THEN
  SUBGOAL_THEN `?r:int. (r pow 2 == -- &(a * b)) (mod &c)`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "c" THEN COND_CASES_TAC THEN REWRITE_TAC[INT_CONG_MOD_1] THEN
    EXISTS_TAC `&1:int` THEN
    SUBGOAL_THEN `ODD(a * b)` MP_TAC THENL
     [ASM_REWRITE_TAC[ODD_MULT]; ALL_TAC] THEN
    REWRITE_TAC[ODD_EXISTS; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `k:num` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_congruent; GSYM INT_OF_NUM_SUC; GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `&k + &1:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN Q
        ==> ((monsky_row Q U p <=> e /\ legbit p (&2:int)) <=>
             (if p IN U then ~legbit p (&(b * c):int)
              else ~legbit p (&(c * a):int)))`
   (fun th -> SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[RDI_ROW_BIT; RDI_LEGBIT_TWO_MUL];
    ASM_MESON_TAC[SUBSET]]);;

let REDEI_ROWS_CONIC = prove
 (`!d U e.
        squarefree d /\ ODD d /\ U SUBSET {q | prime q /\ q divides d}
        ==> ((?u v w:int.
                 ~(w = &0) /\
                 u pow 2 + &d * v pow 2 =
                 &((if e then 2 else 1) * nproduct U (\q. q)) * w pow 2) <=>
             (!p. prime p /\ p divides d
                  ==> (monsky_row {q | prime q /\ q divides d} U p <=>
                       e /\ legbit p (&2:int))))`,
  ASM_SMT_TAC[TZG_ODD_PRIMES; RDI_ROWS_CONIC_SET; SQUAREFREE_EXPAND]);;

(* ------------------------------------------------------------------------- *)
(* The squarefree divisors of 2 d, for an odd squarefree d, are the numbers  *)
(* 2^e prod(U), U a set of primes of d; 1 and d belong to e = 0 and U empty  *)
(* or full.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RDI_DIVISOR_VECTOR = prove
 (`!d m. squarefree m /\ m divides 2 * d
         ==> ?U e. U SUBSET {q | prime q /\ q divides d} /\
                   m = (if e then 2 else 1) * nproduct U (\q. q)`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(SPEC `m:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    ASM_SMT_TAC[SQUAREFREE_MUL; SQUAREFREE_EXPAND; DIVIDES_LMUL2_EQ;
      DIVIDES_TRANS];
    ASM_SMT_TAC[SQUAREFREE_EXPAND; COPRIME_DIVPROD; COPRIME_2;
      DIVIDES_TRANS]]);;

let RDI_VECTOR_DIVISOR = prove
 (`!d U e.
        squarefree d /\ ODD d /\ U SUBSET {q | prime q /\ q divides d}
        ==> squarefree((if e then 2 else 1) * nproduct U (\q. q)) /\
            ((if e then 2 else 1) * nproduct U (\q. q)) divides 2 * d /\
            (EVEN((if e then 2 else 1) * nproduct U (\q. q)) <=> e) /\
            ((if e then 2 else 1) * nproduct U (\q. q) = 1 <=>
             ~e /\ U = {}) /\
            ((if e then 2 else 1) * nproduct U (\q. q) = d <=>
             ~e /\ U = {q | prime q /\ q divides d})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(U:num->bool) /\ (!q. q IN U ==> prime q /\ ~(q = 2))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; SUBSET; TZG_ODD_PRIMES]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SNC_PRIME_SUPPORT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\q:num. q`; `U:num->bool`] TZG_ODD_NPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `d:num` SQUAREFREE_EXPAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC `a = nproduct U (\q:num. q)` THEN
  DISCH_THEN(fun th -> SUBGOAL_THEN `ODD a` ASSUME_TAC THENL
   [REWRITE_TAC[th] THEN ASM_MESON_TAC[PRIME_ODD]; ALL_TAC]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `a divides d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SQUAREFREE_MUL; COPRIME_2; PRIME_IMP_SQUAREFREE;
    PRIME_2; DIVIDES_MUL_L; EVEN_MULT; DIVIDES_LMUL; DIVIDES_ONE; PRIME_1;
    NPRODUCT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* redei_odd d: among the squarefree divisors of 2 d, the even ones only     *)
(* for d = 1 (mod 4), the norms from Q(sqrt(-d)) are 1 and d alone.          *)
(* ------------------------------------------------------------------------- *)

let REDEI_ODD_NORMS = prove
 (`!d. squarefree d /\ ODD d
       ==> (redei_odd d <=>
            !m. squarefree m /\ m divides 2 * d /\
                (EVEN m ==> (d == 1) (mod 4)) /\
                (?u v w:int. ~(w = &0) /\
                             u pow 2 + &d * v pow 2 = &m * w pow 2)
                ==> m = 1 \/ m = d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `redei_odd d <=>
    !U e. U SUBSET {q | prime q /\ q divides d} /\
          (e ==> (d == 1) (mod 4)) /\
          (?u v w:int.
              ~(w = &0) /\
              u pow 2 + &d * v pow 2 =
              &((if e then 2 else 1) * nproduct U (\q. q)) * w pow 2)
          ==> ~e /\ (U = {} \/ U = {q | prime q /\ q divides d})`
  SUBST1_TAC THENL
   [REWRITE_TAC[redei_odd] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `U:num->bool` THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `e:bool` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(a ==> (c' <=> c))
      ==> (a /\ b /\ c ==> d <=> a /\ b /\ c' ==> d)`) THEN
    DISCH_TAC THEN MATCH_MP_TAC REDEI_ROWS_CONIC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RDI_DIVISOR_VECTOR; RDI_VECTOR_DIVISOR]);;

(* ------------------------------------------------------------------------- *)
(* The squarefree divisors of the discriminant of Q(sqrt(-d)), d odd and     *)
(* squarefree: -d if -d = 1 (mod 4), and -4 d otherwise.                     *)
(* ------------------------------------------------------------------------- *)

let RDI_NEG_CONG_4 = prove
 (`!d:int. (--d == &1) (mod &4) <=> (d == &3) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN EXISTS_TAC `--k - &1:int` THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let RDI_DISC_DIVIDES = prove
 (`!d m. squarefree d /\ ODD d /\ squarefree m
         ==> ((&m:int) divides
              (if (-- &d:int == &1) (mod &4) then -- &d
               else &4 * -- &d) <=>
              m divides 2 * d /\ (EVEN m ==> (d == 1) (mod 4)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RDI_NEG_CONG_4; GSYM num_congruent; SLG_ODD_MOD4] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG; INT_MUL_RNEG; INT_OF_NUM_MUL;
                  GSYM num_divides; NOT_EVEN] THENL
   [ASM_SMT_TAC[DIVIDES_LMUL; divides; ODD_MULT; COPRIME_DIVPROD; COPRIME_2];
    ASM_SMT_TAC[SQUAREFREE_DIVIDES; PRIME_DIVPROD_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The field Q(sqrt(-d)) as quadratic_ring rational_field (&0,-- &d): a      *)
(* number field of degree 2 in which (0,1) is a square root of -d.           *)
(* ------------------------------------------------------------------------- *)

let RDI_MODEL_FIELD = prove
 (`!d. squarefree d
       ==> number_field
             (quadratic_ring rational_field (&0:real,--(&d:real))) /\
           extension_degree
             (subfield_generated
                (quadratic_ring rational_field (&0:real,--(&d:real))) {},
              quadratic_ring rational_field (&0:real,--(&d:real))) I =
           2 /\
           (&0:real,&1:real) IN
           ring_carrier
             (quadratic_ring rational_field (&0:real,--(&d:real))) /\
           ring_pow (quadratic_ring rational_field (&0:real,--(&d:real)))
                    (&0:real,&1:real) 2 =
           ring_of_int
             (quadratic_ring rational_field (&0:real,--(&d:real)))
             (-- &d)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `-- &d:int` QUADRATIC_RATIONAL_NUMBER_FIELD) THEN
  MP_TAC(SPEC `-- &d:int` QUADRATIC_RATIONAL_NONSQUARE) THEN
  ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
                  INT_ARITH `~(-- &d:int = &1)`;
                  int_neg_th; int_of_num_th] THEN
  ASM_SMT_TAC[RATIONAL_NEG; RATIONAL_NUM; SQO_EXTENSION_DEGREE; SQO_CLAUSES;
    RING_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The genus class number of a squarefree d > 1 is odd iff 1 and d are the   *)
(* only norms from Q(sqrt(-d)) among the squarefree divisors of the          *)
(* discriminant; for odd d this is redei_odd d (Redei's theorem).            *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RATIONAL_GENUS_ODD = prove
 (`!d. squarefree d /\ 1 < d
       ==> (ODD(genus_class_number d) <=>
            !m. squarefree m /\
                (&m:int) divides
                number_field_discriminant
                  (quadratic_ring rational_field (&0:real,--(&d:real))) /\
                (?u v w:int. ~(w = &0) /\
                             u pow 2 + &d * v pow 2 = &m * w pow 2)
                ==> m = 1 \/ m = d)`,
  ASM_SMT_TAC[genus_class_number; IMAGINARY_QUADRATIC_GENUS_ODD;
    RDI_MODEL_FIELD]);;

let REDEI_GENUS_PARITY = prove
 (`!d. squarefree d /\ ODD d /\ 1 < d
       ==> (ODD(genus_class_number d) <=> redei_odd d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[QUADRATIC_RATIONAL_GENUS_ODD; REDEI_ODD_NORMS] THEN
  ASM_SMT_TAC[QUADRATIC_FIELD_DISCRIMINANT; RDI_MODEL_FIELD;
    RDI_DISC_DIVIDES]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_redei_iface;;
type_invention_error := ellport_redei_tie;;
