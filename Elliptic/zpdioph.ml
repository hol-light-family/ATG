(* ========================================================================= *)
(* The local ring Z_(3) is a diophantine subset of Q.                        *)
(*                                                                           *)
(* For integers a, b let H_{a,b} be the quaternion algebra over Q with norm  *)
(* N(x) = x1^2 - a x2^2 - b x3^2 + ab x4^2. Let p be an odd prime such that  *)
(* H_{a,b} ramifies at p and at no other prime (so H_{a,b} is definite),     *)
(* and let e be an integer with abs e <= 1 for which e^2 - 4 is not a        *)
(* square modulo p. Then a rational x has a denominator prime to p iff       *)
(*                                                                           *)
(*      t = e - p x^2 / (1 + p^2 x^2)                                        *)
(*                                                                           *)
(* is the trace 2 x1 of a rational quaternion of norm 1                      *)
(* (RAT_PINT_QUATERNION).                                                    *)
(* - Soundness (RAT_PINT_QUATERNION_SOUND): the trace of an element of norm  *)
(*   1 is p-integral (QUATERNION_TRACE_INTEGRAL). If x is not p-integral     *)
(*   then w = 1 / (p x) is, and (e - t) (1 + w^2) = 1 / p, so t is not.      *)
(* - Completeness (RAT_PINT_QUATERNION_COMPLETE): for x = m / n with n       *)
(*   prime to p write t = M / N with N = n^2 + p^2 m^2. Then abs t < 2, so   *)
(*   d = M^2 - 4 N^2 is negative, and d = (e^2 - 4) N^2 modulo p, so d is    *)
(*   not a p-adic square. By the Hasse-Minkowski theorem                     *)
(*   (TERNARY_NORM_REPRESENT) d = a X^2 + b Y^2 - ab Z^2 with rational X,    *)
(*   Y, Z, and (M, X, Y, Z) / (2 N) has norm 1 and trace t.                  *)
(*                                                                           *)
(* For p = 3 take (a,b) = (-1,-3) and e = 0 (HILBERT_SYMBOL_NEG1_NEG3): x    *)
(* is in Z_(3) iff x1^2 + x2^2 + 3 x3^2 + 3 x4^2 = 1 and                     *)
(* 2 x1 (1 + 9 x^2) = 3 x^2 for some rationals x1, ..., x4                   *)
(* (RAT_PINT_3_QUATERNION). In the framework of diophantine.ml: Z_(3) is     *)
(* diophantine over Q (RAT_PINT_3_DIOPHANTINE).                              *)
(*                                                                           *)
(* The sets of traces of the elements of norm 1 are those of B. Poonen,      *)
(* Characterizing integers among rational numbers with a                     *)
(* universal-existential formula, Amer. J. Math. 131 (2009), and of          *)
(* J. Koenigsmann, Defining Z in Q, Ann. of Math. 183 (2016). In a definite  *)
(* algebra the traces lie in [-2,2]; the function t of x above takes its     *)
(* values in that interval, so one trace suffices.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 14 theorems of this file are kept.   *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/koenigsmann.ml";;
needs "Elliptic/nfreduce.ml";;

(* The body runs under prioritize_num() followed by prioritize_real() and    *)
(* with type_invention_error := true, as in the other files of Elliptic/;    *)
(* the interface and the flag of the caller are restored at the end.         *)
let ellport_zpdioph_iface = !the_interface;;
let ellport_zpdioph_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The quaternion algebra (-1,-3) ramifies at 3 and at no other prime.       *)
(* ------------------------------------------------------------------------- *)

let HILBERT_SYMBOL_NEG1_NEG3 = prove
 (`hilbert_symbol 3 (-- &1) (-- &3) = -- &1 /\
   (!q. prime q /\ ~(q = 3) ==> hilbert_symbol q (-- &1) (-- &3) = &1)`,
  CONJ_TAC THENL
   [MP_TAC(SPECL [`3`; `-- &1:int`] SYQ_AT_PRIME) THEN
    MP_TAC(SPEC `&3:int` INT_JACOBI_MINUS1) THEN
    REWRITE_TAC[INT_DIVIDES_RNEG; INT_ABS_NUM; GSYM INT_REM_EQ;
                GSYM INT_REM_EQ_0] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN ASM_CASES_TAC `q = 2` THENL
     [ASM_SMT_TAC[SYQ_TWO; CONG_REFL];
      MATCH_MP_TAC HILBERT_SYMBOL_UNIT THEN
      ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides; DIVIDES_ONE] THEN
      ASM_MESON_TAC[PRIME_1; DIVIDES_PRIME_PRIME; PRIME_CONV `prime 3`]]]);;

(* ------------------------------------------------------------------------- *)
(* A non-residue modulo an odd prime p times the square of a p-unit is not a *)
(* p-adic square.                                                            *)
(* ------------------------------------------------------------------------- *)

let ZPQ_NONSQUARE = prove
 (`!p (c:int) (d:int) (N:int).
        prime p /\ ~(p = 2) /\ ~(&p divides N) /\
        ~(?y. (y pow 2 == c) (mod &p)) /\ (d == c * N pow 2) (mod &p)
        ==> ~padic_square p d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i:int. (N * i == &1) (mod &p)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(&p:int,N)` MP_TAC THENL
     [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `0`; `d:int`] SZG_NONSQ_CORE) THEN
  REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[ODD] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(?y:int. (y pow 2 == c) (mod &p))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `&0:int` THEN
    MAP_EVERY UNDISCH_TAC
     [`(&p:int) divides d`; `(d:int == c * N pow 2) (mod &p)`;
      `(N * i:int == &1) (mod &p)`] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
    UNDISCH_TAC `~(?y:int. (y pow 2 == c) (mod &p))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `x * i:int` THEN
    MAP_EVERY UNDISCH_TAC
     [`(d:int == x pow 2) (mod &p)`; `(d:int == c * N pow 2) (mod &p)`;
      `(N * i:int == &1) (mod &p)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Soundness: if H_{a,b} ramifies at p and e - p x^2 / (1 + p^2 x^2) is the  *)
(* trace 2 x1 of an element of norm 1, then x is p-integral. Otherwise       *)
(* w = 1 / (p x) is p-integral and (e - 2 x1) (w^2 + 1) = 1 / p.             *)
(* ------------------------------------------------------------------------- *)

let RAT_PINT_QUATERNION_SOUND = prove
 (`!p a b (e:int) x x1 x2 x3 x4.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\
        hilbert_symbol p a b = -- &1 /\
        rational x /\ rational x1 /\ rational x2 /\ rational x3 /\
        rational x4 /\
        x1 pow 2 - real_of_int a * x2 pow 2 - real_of_int b * x3 pow 2 +
        real_of_int a * real_of_int b * x4 pow 2 = &1 /\
        (real_of_int e - &2 * x1) * (&1 + &p pow 2 * x pow 2) = &p * x pow 2
        ==> rat_pint p x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUATERNION_TRACE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1; PRIME_0]; ALL_TAC] THEN
  ASM_CASES_TAC `rat_pint p x` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(x = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RAT_PINT_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p (real_of_int(&1) / real_of_int(&p))` MP_TAC THENL
   [SUBGOAL_THEN
     `real_of_int(&1) / real_of_int(&p) =
      (real_of_int e - &2 * x1) * ((inv x / &p) pow 2 + &1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_of_num_th] THEN
      SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
      UNDISCH_TAC `~(x = &0)` THEN
      UNDISCH_TAC
       `(real_of_int e - &2 * x1) * (&1 + &p pow 2 * x pow 2) =
        &p * x pow 2` THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC RAT_PINT_MUL THEN ASM_SMT_TAC[RAT_PINT_SUB; RAT_PINT_INT;
        RAT_PINT_ADD; RAT_PINT_POW; RAT_PINT_NUM]];
    ASM_SIMP_TAC[RAT_PINT_LOWEST; INT_COPRIME_1; INT_OF_NUM_EQ;
                 INT_DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Completeness: if H_{a,b} ramifies at no prime other than p, e^2 - 4 is    *)
(* not a square modulo p and x = m / n with n prime to p, then               *)
(* e - p x^2 / (1 + p^2 x^2) = M / N, where N = n^2 + p^2 m^2 and            *)
(* M = e N - p m^2, is the trace of an element of norm 1: d = M^2 - 4 N^2    *)
(* is negative, since abs e <= 1 and 0 <= p m^2 < N (ZPQ_NEGATIVE), and not  *)
(* a p-adic square, hence of the form a X^2 + b Y^2 - ab Z^2.                *)
(* ------------------------------------------------------------------------- *)

let ZPQ_NEGATIVE = prove
 (`!e N u:int.
        abs e <= &1 /\ &0 <= u /\ u < N
        ==> (e * N - u) pow 2 - &4 * N pow 2 < &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `x - &4 * N pow 2 < &0 <=> x < (&2 * N:int) pow 2`;
    GSYM INT_LT_SQUARE_ABS] THEN
  SUBGOAL_THEN `e:int = -- &1 \/ e = &0 \/ e = &1` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let RAT_PINT_QUATERNION_COMPLETE = prove
 (`!p a b (e:int) x.
        prime p /\ ~(p = 2) /\ ~(a = &0) /\ ~(b = &0) /\
        (!q. prime q /\ ~(q = p) ==> hilbert_symbol q a b = &1) /\
        abs e <= &1 /\ ~(?y:int. (y pow 2 == e pow 2 - &4) (mod &p)) /\
        rat_pint p x
        ==> ?x1 x2 x3 x4.
              rational x1 /\ rational x2 /\ rational x3 /\ rational x4 /\
              x1 pow 2 - real_of_int a * x2 pow 2 -
              real_of_int b * x3 pow 2 +
              real_of_int a * real_of_int b * x4 pow 2 = &1 /\
              (real_of_int e - &2 * x1) * (&1 + &p pow 2 * x pow 2) =
              &p * x pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rat_pint] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  ABBREV_TAC `N:int = n pow 2 + &p pow 2 * m pow 2` THEN
  ABBREV_TAC `M:int = e * N - &p * m pow 2` THEN
  ABBREV_TAC `d:int = M pow 2 - &4 * N pow 2` THEN
  SUBGOAL_THEN `&0:int <= &p * m pow 2 /\ &p * m pow 2 < N`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS; INT_LE_POW_2];
      DISCH_TAC] THEN
    MP_TAC(SPECL [`&p - &1:int`; `&p * (m:int) pow 2`] INT_LE_MUL) THEN
    ASM_SMT_TAC[PRIME_GE_2; INT_LT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `d:int < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[ZPQ_NEGATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~padic_square p d` ASSUME_TAC THENL
   [MATCH_MP_TAC ZPQ_NONSQUARE THEN
    MAP_EVERY EXISTS_TAC [`e pow 2 - &4:int`; `N:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "N" THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&p:int) divides n pow 2` MP_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
        ASM_SIMP_TAC[PRIME_INT_DIVIDES_POW_EQ; ARITH_EQ]];
      MAP_EVERY EXPAND_TAC ["d"; "M"] THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TERNARY_NORM_REPRESENT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:real` (X_CHOOSE_THEN `Y:real`
    (X_CHOOSE_THEN `Z:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int M / (&2 * real_of_int N)`; `X / (&2 * real_of_int N)`;
    `Y / (&2 * real_of_int N)`; `Z / (&2 * real_of_int N)`] THEN
  SUBGOAL_THEN `~(real_of_int N = &0) /\ ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(RATIONAL_TAC THEN REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN NO_TAC) THENL
   [MAP_EVERY UNDISCH_TAC
     [`(M:int) pow 2 - &4 * N pow 2 = d`;
      `real_of_int a * X pow 2 + real_of_int b * Y pow 2 -
       real_of_int a * real_of_int b * Z pow 2 = real_of_int d`;
      `~(real_of_int N = &0)`];
    MAP_EVERY UNDISCH_TAC
     [`(e:int) * N - &p * m pow 2 = M`;
      `(n:int) pow 2 + &p pow 2 * m pow 2 = N`;
      `~(real_of_int N = &0)`; `~(real_of_int n = &0)`]] THEN
  REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_mul_th; int_pow_th;
              int_of_num_th] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The local ring Z_(p) in terms of the traces of H_{a,b}.                   *)
(* ------------------------------------------------------------------------- *)

let RAT_PINT_QUATERNION = prove
 (`!p a b (e:int).
        prime p /\ ~(p = 2) /\ ~(a = &0) /\ ~(b = &0) /\
        hilbert_symbol p a b = -- &1 /\
        (!q. prime q /\ ~(q = p) ==> hilbert_symbol q a b = &1) /\
        abs e <= &1 /\ ~(?y:int. (y pow 2 == e pow 2 - &4) (mod &p))
        ==> !x. rat_pint p x <=>
                rational x /\
                ?x1 x2 x3 x4.
                   rational x1 /\ rational x2 /\ rational x3 /\
                   rational x4 /\
                   x1 pow 2 - real_of_int a * x2 pow 2 -
                   real_of_int b * x3 pow 2 +
                   real_of_int a * real_of_int b * x4 pow 2 = &1 /\
                   (real_of_int e - &2 * x1) * (&1 + &p pow 2 * x pow 2) =
                   &p * x pow 2`,
  ASM_SMT_TAC[RAT_PINT_RATIONAL; RAT_PINT_QUATERNION_COMPLETE;
    RAT_PINT_QUATERNION_SOUND]);;

(* ------------------------------------------------------------------------- *)
(* The prime 3: (a,b,e) = (-1,-3,0). Here e^2 - 4 is -4, which is 2 modulo   *)
(* 3 (ZPQ_NONRESIDUES, which also says that 1^2 - 4 = -3 is no square        *)
(* modulo 5).                                                                *)
(* ------------------------------------------------------------------------- *)

let ZPQ_NONRESIDUES = prove
 (`~(?y:int. (y pow 2 == &0 pow 2 - &4) (mod &3)) /\
   ~(?y:int. (y pow 2 == &1 pow 2 - &4) (mod &5))`,
  REWRITE_TAC[NOT_EXISTS_THM; GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN CONJ_TAC THEN X_GEN_TAC `y:int` THENL
   [MP_TAC(SPECL [`y:int`; `&3:int`] INT_REM_POS) THEN
    MP_TAC(SPECL [`y:int`; `&3:int`] INT_LT_REM) THEN
    SPEC_TAC(`y rem &3`,`r:int`);
    MP_TAC(SPECL [`y:int`; `&5:int`] INT_REM_POS) THEN
    MP_TAC(SPECL [`y:int`; `&5:int`] INT_LT_REM) THEN
    SPEC_TAC(`y rem &5`,`r:int`)] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let RAT_PINT_3_QUATERNION = prove
 (`!x. rat_pint 3 x <=>
       rational x /\
       ?x1 x2 x3 x4.
          rational x1 /\ rational x2 /\ rational x3 /\ rational x4 /\
          x1 pow 2 + x2 pow 2 + &3 * x3 pow 2 + &3 * x4 pow 2 = &1 /\
          &2 * x1 * (&1 + &9 * x pow 2) = &3 * x pow 2`,
  GEN_TAC THEN
  MP_TAC(SPECL [`3`; `-- &1:int`; `-- &3:int`; `&0:int`]
    RAT_PINT_QUATERNION) THEN
  REWRITE_TAC[HILBERT_SYMBOL_NEG1_NEG3; ZPQ_NONRESIDUES] THEN
  ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[int_neg_th; int_of_num_th] THEN AP_TERM_TAC THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`--x1:real`; `x2:real`; `x3:real`; `x4:real`] THEN
  ASM_SMT_TAC[RATIONAL_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Z_(3) is diophantine over Q. The polynomial is the sum of the squares of  *)
(* the two equations, with x 0, ..., x 3 for x1, ..., x4.                    *)
(* ------------------------------------------------------------------------- *)

let ZPQ_DIOPHANTINE_TAC p th =
  MP_TAC(SPEC p SYD_DIOPHANTINE_ZERO) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL [SYD_POLYFUN_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; th; REAL_SOS_EQ_0; REAL_SUB_0] THEN
  X_GEN_TAC `y:1->real` THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:num->real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`(x:num->real) 0`; `(x:num->real) 1`; `(x:num->real) 2`;
      `(x:num->real) 3`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x1:real`; `x2:real`; `x3:real`; `x4:real`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `\j:num. if j = 0 then x1:real else if j = 1 then x2
              else if j = 2 then x3 else if j = 3 then x4 else &0` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RATIONAL_NUM];
      ASM_REWRITE_TAC[ARITH_EQ]]];;

let RAT_PINT_3_DIOPHANTINE = prove
 (`diophantine rational_field {a:1->real | rat_pint 3 (a one)}`,
  ZPQ_DIOPHANTINE_TAC
   `\(t:real) (x:num->real).
        ((x 0 pow 2 + x 1 pow 2 + &3 * x 2 pow 2 + &3 * x 3 pow 2) -
         &1) pow 2 +
        (&2 * x 0 * (&1 + &9 * t pow 2) - &3 * t pow 2) pow 2`
   RAT_PINT_3_QUATERNION);;

(* The interface and type_invention_error of the caller again.               *)
the_interface := ellport_zpdioph_iface;;
type_invention_error := ellport_zpdioph_tie;;
