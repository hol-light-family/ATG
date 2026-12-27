(* ========================================================================= *)
(* Lemmas on the norm forms of quaternion algebras over Q and on diophantine *)
(* sets of rationals, used in zpdioph.ml.                                    *)
(*                                                                           *)
(* For integers a, b let H_{a,b} be the quaternion algebra over Q with norm  *)
(* N(x) = x1^2 - a x2^2 - b x3^2 + ab x4^2.                                  *)
(* - Hilbert symbols: (l,-q)_q is the Jacobi symbol (l/q) for an odd prime   *)
(*   q not dividing l (SYQ_AT_PRIME), and (-l,-q)_2 = 1 for odd l and q of   *)
(*   which one is 3 (mod 4) (SYQ_TWO).                                       *)
(* - The form <a, b, -ab, -c> is locally isotropic at a prime p where        *)
(*   (a,b)_p = 1 (SYL_HILBERT_ONE_LOCAL) and where c is not a p-adic square  *)
(*   (QUAT_NONSQUARE_LOCAL).                                                 *)
(* - By the Hasse-Minkowski theorem, if a > 0, b > 0 or d < 0, and d is not  *)
(*   a p-adic square at any prime p with (a,b)_p = -1, then                  *)
(*   d = a X^2 + b Y^2 - ab Z^2 for some rationals X, Y, Z                   *)
(*   (TERNARY_NORM_REPRESENT).                                               *)
(* - In the framework of diophantine.ml: a set of rationals cut out by one   *)
(*   polynomial equation in countably many rational unknowns is diophantine  *)
(*   over Q (SYD_DIOPHANTINE_ZERO, with the tactic SYD_POLYFUN_TAC for the   *)
(*   polynomial functions over rational_field).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 56 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/poonenq.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_koenigsmann_iface = !the_interface;;
let ellport_koenigsmann_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hilbert symbols for definite quaternion algebras: (l,-q)_q is the Jacobi  *)
(* symbol (l/q) for an odd prime q not dividing l, and (-l,-q)_2 = 1 for     *)
(* odd l and q of which one is 3 (mod 4).                                    *)
(* ------------------------------------------------------------------------- *)

let SYQ_AT_PRIME = prove
 (`!q l. prime q /\ ~(q = 2) /\ ~(&q divides l)
         ==> hilbert_symbol q l (--(&q)) = int_jacobi(l,&q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `l:int`; `--(&q):int`; `0`; `1`; `l:int`;
                `--(&1):int`] HILBERT_SYMBOL_ODD) THEN
  ASM_REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RNEG;
                  INT_MUL_RID; INT_DIVIDES_RNEG; GSYM num_divides;
                  DIVIDES_ONE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_1]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES; INT_POW; INT_MUL_LID]);;

let SYQ_NEG_MOD4 = prove
 (`!x:int. (x == &3) (mod &4) ==> (--x == &1) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN EXISTS_TAC `--d - &1:int` THEN
  ASM_INT_ARITH_TAC);;

let SYQ_TWO = prove
 (`!l q. ODD l /\ ODD q /\ ((l == 3) (mod 4) \/ (q == 3) (mod 4))
         ==> hilbert_symbol 2 (--(&l)) (--(&q)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`--(&l):int`; `--(&q):int`; `0`; `0`; `--(&l):int`;
                `--(&q):int`] HILBERT_SYMBOL_TWO) THEN
  ASM_SMT_TAC[INT_POW; INT_DIVIDES_RNEG; num_divides;
    DIVIDES_2; num_congruent; SYQ_NEG_MOD4]);;

(* ------------------------------------------------------------------------- *)
(* Local isotropy, and representation by a x^2 + b y^2 - ab z^2.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Where (a,b)_p = 1, the ternary form <a, b, -ab> is locally isotropic,     *)
(* so <a, b, -ab, -c> is too (with w = 0).                                   *)
(* ------------------------------------------------------------------------- *)

let SYL_HILBERT_ONE_LOCAL = prove
 (`!p a b c.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ hilbert_symbol p a b = &1
        ==> !k. ?x y z w. ~(&p divides x /\ &p divides y /\
                            &p divides z /\ &p divides w) /\
                          &p pow k divides
                          (a * x pow 2 + b * y pow 2 + --(a * b) * z pow 2 +
                           --c * w pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `--(a * b):int`]
    TERNARY_LOCAL_HILBERT) THEN
  ASM_SIMP_TAC[INT_NEG_EQ_0; INT_ENTIRE; SZL_HILBERT_SPLIT_AB] THEN
  DISCH_TAC THEN X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)) o SPEC `k:num`) THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `z:int`; `&0:int`] THEN
  ASM_REWRITE_TAC[INT_DIVIDES_0; INT_POW_ZERO; ARITH_EQ; INT_MUL_RZERO;
                  INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* If c is not a p-adic square then <a, b, -ab, -c> is locally isotropic at  *)
(* p.                                                                        *)
(* ------------------------------------------------------------------------- *)

let QUAT_NONSQUARE_LOCAL = prove
 (`!p a b c.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~padic_square p c
        ==> !k. ?x y z w. ~(&p divides x /\ &p divides y /\
                            &p divides z /\ &p divides w) /\
                          &p pow k divides
                          (a * x pow 2 + b * y pow 2 + --(a * b) * z pow 2 +
                           --c * w pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(SPEC_ALL SZH_HILBERT_CASES) THENL
   [MATCH_MP_TAC SYL_HILBERT_ONE_LOCAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. ~(t = &0) /\ hilbert_symbol p t (--(a * b)) = --(&1) /\
        hilbert_symbol p t (--((a * b) * c)) = hilbert_symbol p (a * b) c`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~padic_square p (--(a * b))` ASSUME_TAC THENL
     [MATCH_MP_TAC HILBERT_RAMIFIED_NONSQUARE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `padic_square p (--((a * b) * c))` THENL
     [ASM_SMT_TAC[HILBERT_ONE_CHARACTER; INT_ENTIRE; HILBERT_SYMBOL_SYM;
       PADIC_SQUARE_HILBERT; SZL_HILBERT_SQUARE_ONE];
      MATCH_MP_TAC HILBERT_TWO_CHARACTERS THEN
      ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE; SZH_HILBERT_CASES] THEN
      SUBGOAL_THEN `--(a * b) * --((a * b) * c) = (a * b) pow 2 * c:int`
      SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[PADIC_SQUARE_MUL_SQUARE; INT_ENTIRE]];
    ALL_TAC] THEN
  MATCH_MP_TAC QUATERNARY_LOCAL_COMBINE THEN EXISTS_TAC `t:int` THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TERNARY_LOCAL_HILBERT; INT_NEG_EQ_0] THEN
    ASM_SMT_TAC[SZL_HILBERT_MUL_T];
    ASM_SIMP_TAC[TERNARY_LOCAL_HILBERT; INT_NEG_EQ_0; INT_ENTIRE] THEN
    ASM_SMT_TAC[SZL_HILBERT_MUL_T; INT_ENTIRE;
      SZH_HILBERT_CASES]]);;

(* ------------------------------------------------------------------------- *)
(* Representation of d by a x^2 + b y^2 - ab z^2 (Hasse-Minkowski for       *)
(* <a, b, -ab, -d>): the form is indefinite since a > 0, b > 0 or d < 0;     *)
(* where (a,b)_p = 1 pad a zero of <a, b, -ab>, and where (a,b)_p = -1 use   *)
(* QUAT_NONSQUARE_LOCAL. A zero with w = 0 makes <a, b, -ab> isotropic,      *)
(* hence universal.                                                          *)
(* ------------------------------------------------------------------------- *)

let TERNARY_NORM_REPRESENT = prove
 (`!a b d:int.
        ~(a = &0) /\ ~(b = &0) /\ ~(d = &0) /\
        (&0 < a \/ &0 < b \/ d < &0) /\
        (!p. prime p /\ hilbert_symbol p a b = --(&1) ==> ~padic_square p d)
        ==> ?x y z. rational x /\ rational y /\ rational z /\
                    real_of_int a * x pow 2 + real_of_int b * y pow 2 -
                    real_of_int a * real_of_int b * z pow 2 = real_of_int d`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `--(a * b):int`; `--d:int`]
    HASSE_MINKOWSKI_QUATERNARY) THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[INT_LT_MUL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISJ_CASES_TAC(SPEC_ALL SZH_HILBERT_CASES) THENL
     [MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `d:int`]
        SYL_HILBERT_ONE_LOCAL);
      MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `d:int`]
        QUAT_NONSQUARE_LOCAL)] THEN
    (ANTS_TAC THENL
      [ASM_SMT_TAC[];
       DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `k:num`)]);
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`; `Z:int`; `W:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_neg_th; int_pow_th;
              int_of_num_th] THEN
  DISCH_TAC THEN ASM_CASES_TAC `W:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`real_of_int a`; `real_of_int b`;
                  `--(real_of_int a * real_of_int b)`;
                  `real_of_int X`; `real_of_int Y`; `real_of_int Z`;
                  `real_of_int d`]
       TERNARY_ISOTROPIC_UNIVERSAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(RATIONAL_TAC THEN REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
          NO_TAC) THEN
      TRY(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
          REWRITE_TAC[int_of_num_th] THEN CONV_TAC REAL_RING THEN
          NO_TAC) THEN
      UNDISCH_TAC
       `~(X:int = &0 /\ Y:int = &0 /\ Z:int = &0 /\ &0:int = &0)` THEN
      ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES; INT_NEG_EQ_0; INT_ENTIRE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
      (X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`x:real`; `y:real`; `z:real`] THEN
    ASM_SMT_TAC[];
    MAP_EVERY EXISTS_TAC
     [`real_of_int X / real_of_int W`;
      `real_of_int Y / real_of_int W`;
      `real_of_int Z / real_of_int W`] THEN
    REPEAT CONJ_TAC THEN
    TRY(RATIONAL_TAC THEN REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN NO_TAC) THEN
    SUBGOAL_THEN `~(real_of_int W = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets of rationals.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Polynomial functions over rational_field, with the real operations.       *)
(* ------------------------------------------------------------------------- *)

let SYD_RATIONAL_POLYFUN = prove
 (`(!c. rational c ==> ring_polyfun rational_field (\x:V->real. c)) /\
   (!v. ring_polyfun rational_field (\x:V->real. x v)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x + g x)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x - g x)) /\
   (!f g. ring_polyfun rational_field f /\ ring_polyfun rational_field g
          ==> ring_polyfun rational_field (\x:V->real. f x * g x)) /\
   (!f. ring_polyfun rational_field f
        ==> ring_polyfun rational_field (\x:V->real. --(f x))) /\
   (!f n. ring_polyfun rational_field f
          ==> ring_polyfun rational_field (\x:V->real. f x pow n))`,
  MP_TAC(end_itlist CONJ (map (ISPEC `rational_field`)
   [RING_POLYFUN_CONST; RING_POLYFUN_VAR; RING_POLYFUN_ADD;
    RING_POLYFUN_SUB; RING_POLYFUN_MUL; RING_POLYFUN_NEG;
    RING_POLYFUN_POW])) THEN
  REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS]);;

(* Proves ring_polyfun rational_field (\z. e) for e built from the           *)
(* coordinates z v and constants by +, -, *, -- and pow. The rationality of  *)
(* the constant subterms is left to RATIONAL_TAC.                            *)

let SYD_POLYFUN_TAC =
  let tac th =
    if is_imp(snd(strip_forall(concl th))) then MATCH_MP_TAC th
    else MATCH_ACCEPT_TAC th in
  let tacs = map tac (CONJUNCTS SYD_RATIONAL_POLYFUN) in
  REPEAT(FIRST tacs THEN TRY CONJ_TAC) THEN RATIONAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* A set of rationals cut out by one polynomial equation in countably many   *)
(* rational unknowns is diophantine.                                         *)
(* ------------------------------------------------------------------------- *)

let SYD_DIOPHANTINE_ZERO = prove
 (`!P:real->(num->real)->real.
        ring_polyfun rational_field
          (\z:(1+num)->real. P (z (INL one)) (\j. z (INR j)))
        ==> diophantine rational_field
             {a:1->real | rational(a one) /\
                          ?x. (!w. rational(x w)) /\ P (a one) x = &0}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`; `:num`,`:W`] DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{0:num}`;
    `\(i:num) (z:(1+num)->real).
       (P:real->(num->real)->real) (z (INL one)) (\j. z (INR j))`;
    `\j:num. j`] THEN
  ASM_REWRITE_TAC[FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM;
                  dio_join; ETA_AX; IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  FORALL_ONE_THM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_koenigsmann_iface;;
type_invention_error := ellport_koenigsmann_tie;;
