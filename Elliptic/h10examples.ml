(* ========================================================================= *)
(* Hilbert's tenth problem: Z is diophantine over the rings of integers of   *)
(* eight quadratic fields, from Shlapentokh's theorem (shlapentokh.ml) and   *)
(* the rank formula for quadratic twists (nftwist.ml).                       *)
(*                                                                           *)
(* E: y^2 = x^3 - 25x has rank 1 over Q (EC_RANK_CONGRUENT_5), and its twist *)
(* by d is y^2 = x^3 - (20d)^2 x (EC_TWIST_CONGRUENT), the congruent-number  *)
(* curve of 5d up to squares. For 5d = 1, 2, 3 (EC_RANK_0_EXAMPLES) and 10   *)
(* it has rank 0; the last case is a new 2-isogeny descent: y^2 = x^3 - 100x *)
(* has only finitely many rational points (CONG10_FINITE,                    *)
(* EC_RANK_CONGRUENT_10). Hence rank E(K) = rank E(Q) for                    *)
(* K = Q(sqrt d), d = +-2, +-5, +-10, +-15, and Z is diophantine over O_K    *)
(* (QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES; in general                      *)
(* QUADRATIC_TWIST_INTEGERS_DIOPHANTINE). The fields are                     *)
(* quadratic_ring rational_field (&0,&d); the ring of integers is            *)
(* Z + Z sqrt d when d is not 1 modulo 4 (QUADRATIC_RATIONAL_INTEGERS_SQRT), *)
(* e.g. Z[sqrt 2] (INTEGERS_DIOPHANTINE_ZSQRT2). The biquadratic fields      *)
(* Q(sqrt d1, sqrt d2), as quadratic_ring over Q(sqrt d1), are number fields *)
(* (SBQ_NUMBER_FIELD).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 48 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/congruent.ml";;
needs "Elliptic/shlapentokh.ml";;
needs "Elliptic/poonen.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10examples_iface = !the_interface;;
let ellport_h10examples_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* y^2 = x^3 - 100x has rank 0.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* k^2 = d m^4 + e n^4 has no coprime solutions for the (d,e) with           *)
(* d e = -100, d in the classes 2, -2, 5, -5 mod squares, and for those      *)
(* with d e = 400, d in the classes 2, 5, 10: mod 5, except for (10,40)      *)
(* and (40,10), where m, k and then n are even.                              *)
(* ------------------------------------------------------------------------- *)

let CONG10_INT_NONRES = prove
 (`!x:int. ~((x pow 2 == &2) (mod &5)) /\
           ~((x pow 2 == --(&2)) (mod &5)) /\
           ~((x pow 2 == &8) (mod &5))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG10_INT_NONRES_CASE = prove
 (`!c e m n k:int.
        coprime(m,n) /\ k pow 2 = c * m pow 4 + &25 * e * n pow 4 /\
        (!x. ~((x pow 2 == c) (mod &5))) /\
        (!x. ~((x pow 2 == e) (mod &5)))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "e")))) THEN
  ASM_CASES_TAC `&5 divides (m:int)` THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `k:int`) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `c * d + &5 * e * (n:int) pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING] THEN
  SUBGOAL_THEN `~(&5 divides (n:int))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&5:int` o
      GEN_REWRITE_RULE I [INT_COPRIME]) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    UNDISCH_TAC `&5 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&125 * c * (b:int) pow 4 + &5 * e * n pow 4` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
  REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  REMOVE_THEN "e" (MP_TAC o SPEC `a:int`) THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `&5 * c * (b:int) pow 4 + e * d` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let CONG10_INT_FIVE_CASE = prove
 (`!c e u v m n k:int.
        coprime(m,n) /\ k pow 2 = &5 * (c * m pow 4 + e * n pow 4) /\
        (c == u) (mod &5) /\ (e == u) (mod &5) /\ (u * v == &1) (mod &5)
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c1:int`) (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `e1:int`) (X_CHOOSE_TAC `w:int`))))) THEN
  SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
    ASM_REWRITE_TAC[int_divides] THEN MESON_TAC[];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
  MP_TAC(SPEC_ALL CONG5_INT_SUM4) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `v * ((a:int) pow 2 - c1 * m pow 4 - e1 * n pow 4) -
              w * (m pow 4 + n pow 4)` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let CONG10_INT_DIVIDES_2 = prove
 (`!x:int. (&2 divides x pow 2 <=> &2 divides x) /\
           (&2 divides x pow 4 <=> &2 divides x)`,
  ASM_SMT_TAC[INT_REM_EQ_0; INT_POW_REM; INT_REM_2_CASES]);;

let CONG10_INT_TWO_CASE = prove
 (`!m n k:int. coprime(m,n) ==> ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4)`,
  let even th x w c =
    SUBGOAL_THEN (mk_comb(`(divides) (&2:int)`,x)) MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(th(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
      REWRITE_TAC[int_divides] THEN EXISTS_TAC w THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN c SUBST_ALL_TAC)] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  even CONJUNCT1 `k:int` `&5 * (m:int) pow 4 + &20 * n pow 4` `c:int` THEN
  even CONJUNCT2 `m:int` `(c:int) pow 2 - &2 * m pow 4 - &10 * n pow 4`
    `b:int` THEN
  even CONJUNCT1 `c:int` `&20 * (b:int) pow 4 + &5 * n pow 4` `e:int` THEN
  SUBGOAL_THEN `&2 divides (n:int)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL CONG10_INT_DIVIDES_2))] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(e:int) pow 2 - &10 * b pow 4 - &2 * n pow 4` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_COPRIME; INT_DIVIDES_RMUL; INT_REM_EQ_0]);;

let CONG10_INT_CASES = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + --(&50) * n pow 4) /\
            ~(k pow 2 = --(&2) * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + --(&20) * n pow 4) /\
            ~(k pow 2 = --(&5) * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &2 * m pow 4 + &200 * n pow 4) /\
            ~(k pow 2 = &8 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + &80 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`&2:int`; `--(&2):int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`--(&2):int`; `&2:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&1:int`; `--(&4):int`; `&1:int`; `&1:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`--(&1):int`; `&4:int`; `--(&1):int`; `--(&1):int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`&2:int`; `&8:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&8:int`; `&2:int`; `m:int`; `n:int`; `k:int`]
      CONG10_INT_NONRES_CASE);
    MP_TAC(SPECL [`&1:int`; `&16:int`; `&1:int`; `&1:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPECL [`&4:int`; `&4:int`; `&4:int`; `&4:int`;
                  `m:int`; `n:int`; `k:int`] CONG10_INT_FIVE_CASE);
    MP_TAC(SPEC_ALL CONG10_INT_TWO_CASE)] THEN
  ASM_SMT_TAC[CONG10_INT_NONRES; INT_REM_EQ]);;

let CONG10_INT_NO_SOLUTIONS = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + --(&50) * n pow 4) /\
            ~(k pow 2 = --(&2) * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + --(&20) * n pow 4) /\
            ~(k pow 2 = --(&5) * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + --(&5) * n pow 4) /\
            ~(k pow 2 = --(&20) * m pow 4 + &5 * n pow 4) /\
            ~(k pow 2 = &50 * m pow 4 + --(&2) * n pow 4) /\
            ~(k pow 2 = --(&50) * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &2 * m pow 4 + &200 * n pow 4) /\
            ~(k pow 2 = &200 * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &8 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &50 * m pow 4 + &8 * n pow 4) /\
            ~(k pow 2 = &5 * m pow 4 + &80 * n pow 4) /\
            ~(k pow 2 = &80 * m pow 4 + &5 * n pow 4) /\
            ~(k pow 2 = &20 * m pow 4 + &20 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &40 * n pow 4) /\
            ~(k pow 2 = &40 * m pow 4 + &10 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[INT_COPRIME_SYM]) THEN
  ASM_SMT_TAC[CONG10_INT_CASES; INT_ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The descent: x = d u^2 on y^2 = x^3 + d e x gives coprime m, n and an     *)
(* integer k with k^2 = d m^4 + e n^4. Instances for y^2 = x^3 - 100x and    *)
(* for y^2 = x^3 + 400x.                                                     *)
(* ------------------------------------------------------------------------- *)

let CONG10_DESCENT = prove
 (`!d e:int x y u.
        ~(d = &0) /\ rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 + real_of_int(d * e) * x /\
        x = real_of_int d * u pow 2
        ==> ?m n k. coprime(m,n) /\ k pow 2 = d * m pow 4 + e * n pow 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `x:real`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC o
    check ((=) `rational u` o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `u:real`)) THEN
  SUBGOAL_THEN
   `~(real_of_int d = &0) /\ ~(real_of_int m = &0) /\
    ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[int_eq];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = y * real_of_int n pow 3 / (real_of_int d * real_of_int m)` THEN
  SUBGOAL_THEN
   `z pow 2 = real_of_int d * real_of_int m pow 4 +
              real_of_int e * real_of_int n pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(y:real) pow 2`)) THEN
    REWRITE_TAC[int_mul_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(real_of_int d = &0)`; `~(real_of_int m = &0)`;
      `~(real_of_int n = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer z` MP_TAC THENL
   [ASM_SMT_TAC[RATIONAL_SQUARE_INTEGER; INTEGER_ADD; INTEGER_MUL; INTEGER_POW;
     INTEGER_REAL_OF_INT; RATIONAL_MUL; RATIONAL_DIV; RATIONAL_POW;
       RATIONAL_REAL_OF_INT];
    DISCH_THEN(ASSUME_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `n:int`; `int_of_real z`] THEN
  ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th]);;

let CONG10_CURVE_DESCENT = prove
 (`!x y u d:int.
        rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 - &100 * x /\
        (d = &2 \/ d = --(&2) \/ d = &5 \/ d = --(&5) \/
         d = &20 \/ d = --(&20) \/ d = &50 \/ d = --(&50))
        ==> ~(x = real_of_int d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPECL [`d:int`; `--(&100) div d`; `x:real`; `y:real`; `u:real`]
    CONG10_DESCENT) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:int`)) THEN
  ASM_SMT_TAC[CONG10_INT_NO_SOLUTIONS]);;

let CONG10_BAR_DESCENT = prove
 (`!x y u d:int.
        rational y /\ rational u /\ ~(x = &0) /\
        y pow 2 = x pow 3 + &400 * x /\
        (d = &2 \/ d = &5 \/ d = &8 \/ d = &10 \/ d = &20 \/
         d = &40 \/ d = &50 \/ d = &80 \/ d = &200)
        ==> ~(x = real_of_int d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPECL [`d:int`; `&400 div d`; `x:real`; `y:real`; `u:real`]
    CONG10_DESCENT) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `d:int`)) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_neg_th; int_of_num_th]) THEN
  ASM_REWRITE_TAC[int_of_num_th; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CONG10_INT_NO_SOLUTIONS) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E(Q) is finite: t0 = E[2] = {O, (0,0), (10,0), (-10,0)} covers the        *)
(* classes 1, -1, 10, -10 of the descent map on E, and s0 = {O} the          *)
(* class 1 on y^2 = x^3 + 400x.                                              *)
(* ------------------------------------------------------------------------- *)

let CONG10_INT_DIVIDES_NEG100 = prove
 (`!d:int. d divides --(&100) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4) \/ d = &5 \/ d = --(&5) \/
               d = &10 \/ d = --(&10) \/ d = &20 \/ d = --(&20) \/
               d = &25 \/ d = --(&25) \/ d = &50 \/ d = --(&50) \/
               d = &100 \/ d = --(&100)`,
  ASM_SMT_TAC[INT_DIVIDES_RNEG; CONG5_INT_DIVIDES_100; INT_DIVIDES_LABS]);;

let CONG10_INT_DIVIDES_400 = prove
 (`!d:int. d divides &400 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &4 \/ d = &5 \/ d = &8 \/ d = &10 \/
               d = &16 \/ d = &20 \/ d = &25 \/ d = &40 \/ d = &50 \/
               d = &80 \/ d = &100 \/ d = &200 \/ d = &400`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `400`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `n divides 400` THEN UNDISCH_TAC `n <= 400` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 400 <=> n < 401`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CONG10_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&100),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &100 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&400,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &400 * x)`,
  ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]);;

let CONG10_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&100),&0)))`,
  let head =
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
                RATIONAL_FIELD_CLAUSES] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    COND_CASES_TAC
  and classes b =
    MP_TAC(ISPECL [`&0:int`; b; `SOME(x:real,y:real)`]
      RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; ec_isog2_alpha;
                    RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CONG10_CURVE_CLAUSES]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))
  and ex s w = MAP_EVERY EXISTS_TAC [s; w]
  and desc th u d = MP_TAC(SPECL [`x:real`; `y:real`; u; d] th)
  and close =
    ASM_SIMP_TAC[int_of_num_th; int_neg_th; RATIONAL_CLOSED; ec_isog2_alpha;
      RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
    FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
    CONV_TAC REAL_FIELD in
  let inf = `NONE:(real#real)option` and zero = `SOME(&0:real,&0:real)` in
  MP_TAC(SPECL [`&0:int`; `--(&100):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(&10,&0),
                  SOME(--(&10),&0)}`;
                `{NONE:(real#real)option}`] EC_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&100) = &400`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONG10_CURVE_CLAUSES;
      CONJUNCT1 ec_curve; CONJUNCT1 ec_add; EC_ADD_EQ_NONE;
      RATIONAL_FIELD_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    head THENL [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha]; ALL_TAC] THEN
    classes `--(&100):int` THEN
    MP_TAC(SPEC `d:int` CONG10_INT_DIVIDES_NEG100) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; int_neg_th]) THENL
     [ex inf `w:real`;
      ex zero `&10 * w`;
      desc CONG10_CURVE_DESCENT `w / &2` `&2:int`;
      desc CONG10_CURVE_DESCENT `w / &2` `--(&2):int`;
      ex inf `w / &2`;
      ex zero `&5 * w`;
      desc CONG10_CURVE_DESCENT `w / &5` `&5:int`;
      desc CONG10_CURVE_DESCENT `w / &5` `--(&5):int`;
      ex `SOME(&10:real,&0:real)` `w:real`;
      ex `SOME(--(&10):real,&0:real)` `w:real`;
      desc CONG10_CURVE_DESCENT `w / &20` `&20:int`;
      desc CONG10_CURVE_DESCENT `w / &20` `--(&20):int`;
      ex inf `w / &5`;
      ex zero `&2 * w`;
      desc CONG10_CURVE_DESCENT `w / &50` `&50:int`;
      desc CONG10_CURVE_DESCENT `w / &50` `--(&50):int`;
      ex inf `w / &10`;
      ex zero `w:real`] THEN
    close;
    ASM_SIMP_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point;
      ec_add];
    ALL_TAC] THEN
  head THENL
   [ex inf `&20` THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  classes `&400:int` THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &400`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG10_INT_DIVIDES_400) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [ex inf `w:real`;
    desc CONG10_BAR_DESCENT `w / &2` `&2:int`;
    ex inf `w / &2`;
    desc CONG10_BAR_DESCENT `w / &5` `&5:int`;
    desc CONG10_BAR_DESCENT `w / &8` `&8:int`;
    desc CONG10_BAR_DESCENT `w / &10` `&10:int`;
    ex inf `w / &4`;
    desc CONG10_BAR_DESCENT `w / &20` `&20:int`;
    ex inf `w / &5`;
    desc CONG10_BAR_DESCENT `w / &40` `&40:int`;
    desc CONG10_BAR_DESCENT `w / &50` `&50:int`;
    desc CONG10_BAR_DESCENT `w / &80` `&80:int`;
    ex inf `w / &10`;
    desc CONG10_BAR_DESCENT `w / &200` `&200:int`;
    ex inf `w / &20`] THEN
  close);;

(* ------------------------------------------------------------------------- *)
(* The rank of y^2 = x^3 - 100x is 0.                                        *)
(* ------------------------------------------------------------------------- *)

let EC_RANK_CONGRUENT_10 = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&100),&0)) = 0`,
  MATCH_MP_TAC GROUP_RANK_FINITE THEN REWRITE_TAC[CONG10_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The fields Q(sqrt d) and their rings of integers.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A squarefree d <> 1 is not a rational square, and Q(sqrt d) is a number  *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RATIONAL_NONSQUARE = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1)
      ==> !x. rational x ==> ~(x pow 2 = real_of_int d)`,
  ASM_SMT_TAC[SQRT_SQUAREFREE_NOT_IN_PRIME_SUBFIELD; FIELD_RATIONAL_FIELD;
    RING_CHAR_RATIONAL_FIELD; RATIONAL_FIELD_PRIME_SUBFIELD;
    RATIONAL_FIELD_OPS; RATIONAL_FIELD_OF_INT; IN_RATIONAL_FIELD]);;

let QUADRATIC_RATIONAL_NUMBER_FIELD = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1)
      ==> number_field(quadratic_ring rational_field (&0,real_of_int d))`,
  ASM_SMT_TAC[NF_QUADRATIC_NUMBER_FIELD; NUMBER_FIELD_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT;
    RATIONAL_FIELD_OPS; QUADRATIC_RATIONAL_NONSQUARE]);;

(* ------------------------------------------------------------------------- *)
(* The operations of Q(sqrt D), its prime subfield {(x,0) | x rational}, and *)
(* its degree 2 over the prime subfield (basis 1, sqrt D).                   *)
(* ------------------------------------------------------------------------- *)

let SQO_CLAUSES = prove
 (`!D. rational D
       ==> (!x y. (x,y) IN
                  ring_carrier(quadratic_ring rational_field (&0,D)) <=>
                  rational x /\ rational y) /\
           ring_0(quadratic_ring rational_field (&0,D)) = (&0,&0) /\
           ring_1(quadratic_ring rational_field (&0,D)) = (&1,&0) /\
           (!x1 y1 x2 y2.
              ring_add(quadratic_ring rational_field (&0,D)) (x1,y1) (x2,y2) =
              (x1 + x2,y1 + y2)) /\
           (!x1 y1 x2 y2.
              ring_mul(quadratic_ring rational_field (&0,D)) (x1,y1) (x2,y2) =
              (x1 * x2 + D * y1 * y2,x1 * y2 + x2 * y1)) /\
           (!n. ring_of_num(quadratic_ring rational_field (&0,D)) n =
                (&n,&0)) /\
           (!n. ring_of_int(quadratic_ring rational_field (&0,D)) n =
                (real_of_int n,&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_OF_NUM_QUADRATIC_RING; QUADRATIC_RING_CLAUSES;
    RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM;
    RATIONAL_FIELD_OPS; REAL_MUL_LZERO; REAL_SUB_RZERO; FORALL_INT_CASES;
    RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th;
      REAL_NEG_0]);;

let SQO_FIELD = prove
 (`!D. rational D /\ (!x. rational x ==> ~(x pow 2 = D))
       ==> field(quadratic_ring rational_field (&0,D))`,
  ASM_SMT_TAC[QPM_FIELD; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
    IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS]);;

let SQO_PRIME_SUBFIELD = prove
 (`!D x y.
        rational D
        ==> ((x,y) IN
             ring_carrier(subfield_generated
                           (quadratic_ring rational_field (&0,D)) {}) <=>
             rational x /\ y = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `quadratic_ring rational_field (&0,D)`;
                 `\x:real. x,&0`; `{}:real->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `&0`; `D:real`]
      RING_MONOMORPHISM_QUADRATIC_RING) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_RATIONAL_FIELD; EMPTY_SUBSET;
                 RATIONAL_FIELD_CLAUSES; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ASM_SIMP_TAC[IMAGE_CLAUSES]] THEN
  ASM_SMT_TAC[RATIONAL_FIELD_PRIME_SUBFIELD; IN_IMAGE; IN_RATIONAL_FIELD]);;

let SQO_EXTENSION_DEGREE = prove
 (`!D. rational D /\ (!x. rational x ==> ~(x pow 2 = D))
       ==> extension_degree
             (subfield_generated (quadratic_ring rational_field (&0,D)) {},
              quadratic_ring rational_field (&0,D)) I = 2`,
  REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
  EXISTS_TAC `\i. if i = 0 then ring_1(quadratic_ring rational_field (&0,D))
                  else (&0,&1)` THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION; SQO_FIELD] THEN
  MATCH_MP_TAC FREE_BASIS_SUBFIELD_GENERATED_2 THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; SQO_PRIME_SUBFIELD; SQO_FIELD;
    SQO_CLAUSES; RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `&0`; `v:real`; `&0`] THEN
  ASM_SIMP_TAC[PAIR_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The carrier of O_k from an integral basis 1, w.                           *)
(* ------------------------------------------------------------------------- *)

let SQO_INTEGERS_BASIS = prove
 (`!k:A ring w.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) 2
                   (\i. if i = 0 then ring_1 k else w)
        ==> !z. z IN ring_carrier(ring_of_integers k) <=>
                ?a b. z = ring_add k (ring_of_int k a)
                                     (ring_mul k (ring_of_int k b) w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[free_basis; FORALL_LT_2; ARITH_EQ] THEN
  ASM_SMT_TAC[RING_SUM_LT_2; RING_OF_INTEGERS; RING_MUL_RID; RING_OF_INT;
    RING_OF_INTEGERS_SUBRING; IN_SUBRING_ADD; IN_SUBRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The ring of integers of Q(sqrt d) for d not 1 modulo 4.                   *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_RATIONAL_INTEGERS_SQRT = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1) /\ ~((d == &1) (mod &4))
      ==> ring_carrier(ring_of_integers
                        (quadratic_ring rational_field (&0,real_of_int d))) =
          {(a,b) | integer a /\ integer b}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NONSQUARE) THEN
  MP_TAC(SPEC `d:int` QUADRATIC_RATIONAL_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `(&0,&1):real#real`; `d:int`]
    QUADRATIC_FIELD_INTEGRAL_BASIS_SQRT) THEN
  ASM_SIMP_TAC[SQO_EXTENSION_DEGREE; RATIONAL_REAL_OF_INT] THEN
  MP_TAC(SPEC `real_of_int d` SQO_CLAUSES) THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2; RATIONAL_NUM; PAIR_EQ] THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP SQO_INTEGERS_BASIS)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; th]) THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM; PAIR_EQ; INTEGER_AS_REAL_OF_INT;
    REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; REAL_ADD_LID] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Some squarefree numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

let SQUAREFREE_EXAMPLES = prove
 (`squarefree 2 /\ squarefree 5 /\ squarefree 10 /\ squarefree 15`,
  SUBGOAL_THEN `prime 2 /\ prime 3 /\ prime 5` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC PRIME_CONV; ALL_TAC] THEN
  ASM_SMT_TAC[SQUAREFREE_MUL; PRIME_IMP_SQUAREFREE; COPRIME_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Z is diophantine over O_K for eight quadratic fields K.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integers in quadratic_ring, and rescaling a curve with a1 = a3 = 0.       *)
(* ------------------------------------------------------------------------- *)

let SQZ_RING_OF_INT_QUADRATIC_RING = prove
 (`!(r:A ring) p q n.
        p IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_of_int (quadratic_ring r (p,q)) n =
            (ring_of_int r n,ring_0 r)`,
  ASM_SIMP_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG;
    RING_OF_NUM_QUADRATIC_RING; QUADRATIC_RING_CLAUSES; RING_NEG_0]);;

let SQZ_RANK_SCALE = prove
 (`!a b c u.
        rational a /\ rational b /\ rational c /\ rational u /\ ~(u = &0)
        ==> group_rank(ec_group(rational_field,&0,a * u pow 2,&0,
                                b * u pow 4,c * u pow 6)) =
            group_rank(ec_group(rational_field,&0,a,&0,b,c))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `(a:real) * u pow 2`;
                 `&0:real`; `(b:real) * u pow 4`; `(c:real) * u pow 6`;
                 `u:real`; `&0:real`; `&0:real`; `&0:real`]
    EC_COV_ISOMORPHIC_GROUP) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_CLOSED;
               RATIONAL_FIELD_CLAUSES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ec_cov; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
               IN_RATIONAL_FIELD; RATIONAL_CLOSED; PAIR_EQ] THEN
  UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The twist of y^2 = x^3 - n^2 x by d is y^2 = x^3 - (4 d n)^2 x.           *)
(* ------------------------------------------------------------------------- *)

let EC_TWIST_CONGRUENT = prove
 (`!d n. ec_twist rational_field d (&0,&0,&0,--(n pow 2),&0) =
        (&0,&0,&0,--((&4 * d * n) pow 2),&0)`,
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* By the rank formula rank E(Q(sqrt d)) = rank E(Q) + rank E^d(Q) and       *)
(* Shlapentokh's theorem for k = Q.                                          *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_TWIST_INTEGERS_DIOPHANTINE = prove
 (`!a b c d.
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        (!x. rational x ==> ~(x pow 2 = real_of_int d)) /\
        0 < group_rank(ec_group(rational_field,&0,real_of_int a,&0,
                                real_of_int b,real_of_int c)) /\
        group_rank(ec_group(rational_field,
                            ec_twist rational_field (real_of_int d)
                              (&0,real_of_int a,&0,real_of_int b,
                               real_of_int c))) = 0
        ==> diophantine
             (ring_of_integers
               (quadratic_ring rational_field (&0,real_of_int d)))
             {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int d`]
    NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
               RATIONAL_REAL_OF_INT; RATIONAL_FIELD_OPS;
               RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`quadratic_ring rational_field (&0,real_of_int d)`;
                 `a:int`; `b:int`; `c:int`]
    SHLAPENTOKH_INTEGERS_DIOPHANTINE) THEN
  ASM_SIMP_TAC[SQO_CLAUSES; RATIONAL_REAL_OF_INT] THEN
  ASM_SMT_TAC[NF_EC_QUADRATIC_TWIST_RANK;
    NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT;
    RATIONAL_NUM; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The twists y^2 = x^3 - (20 d)^2 x of y^2 = x^3 - 25x by d = 2, 5, 10, 15  *)
(* have rank 0: they are y^2 = x^3 - m^2 x for m = 10, 1, 2, 3 rescaled by   *)
(* u = 2, 10, 10, 10.                                                        *)
(* ------------------------------------------------------------------------- *)

let SQZ_TWIST_RANK_0 = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&1600),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&10000),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&40000),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&90000),&0)) = 0`,
  MAP_EVERY (fun (b,u) ->
     MP_TAC(SPECL [`&0:real`; b; `&0:real`; u] SQZ_RANK_SCALE))
   [`--(&100):real`,`&2:real`; `--(&1):real`,`&10:real`;
    `--(&4):real`,`&10:real`; `--(&9):real`,`&10:real`] THEN
  ASM_SMT_TAC[EC_RANK_CONGRUENT_10; EC_RANK_0_EXAMPLES; RATIONAL_NUM;
    RATIONAL_NEG_EQ]);;

let QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES = prove
 (`!d. d IN {&2, --(&2), &5, --(&5), &10, --(&10), &15, --(&15)}
      ==> diophantine
           (ring_of_integers
             (quadratic_ring rational_field (&0,real_of_int d)))
           {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC QUADRATIC_TWIST_INTEGERS_DIOPHANTINE THEN
  MAP_EVERY EXISTS_TAC [`&0:int`; `--(&25):int`; `&0:int`] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; EC_RANK_CONGRUENT_5; ARITH;
              EC_DISC_ISOG2_FORM] THEN
  CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(&25) = --(&5 pow 2)`; EC_TWIST_CONGRUENT] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SMT_TAC[QUADRATIC_RATIONAL_NONSQUARE; SQUAREFREE_EXAMPLES;
    SQZ_TWIST_RANK_0]);;

(* ------------------------------------------------------------------------- *)
(* Z is diophantine over Z[sqrt 2].                                          *)
(* ------------------------------------------------------------------------- *)

let INTEGERS_DIOPHANTINE_ZSQRT2 = prove
 (`ring_carrier(ring_of_integers(quadratic_ring rational_field (&0,&2))) =
   {(a,b) | integer a /\ integer b} /\
   diophantine (ring_of_integers(quadratic_ring rational_field (&0,&2)))
               {x:1->real#real | ?n. x one = (real_of_int n,&0)}`,
  MP_TAC(SPEC `&2:int` QUADRATIC_RATIONAL_INTEGERS_SQRT) THEN
  ASM_SMT_TAC[QUADRATIC_INTEGERS_DIOPHANTINE_EXAMPLES; SQUAREFREE_EXAMPLES;
    INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Biquadratic fields.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Q(sqrt d) as quadratic_ring rational_field (&0,d) for rational d.         *)
(* ------------------------------------------------------------------------- *)

let SBQ_QR_CLAUSES = prove
 (`!d. rational d
       ==> (!x y. (x,y) IN ring_carrier(quadratic_ring rational_field (&0,d))
                  <=> rational x /\ rational y) /\
           ring_0(quadratic_ring rational_field (&0,d)) = (&0,&0) /\
           (!n. ring_of_num(quadratic_ring rational_field (&0,d)) n =
                (&n,&0)) /\
           (!n. ring_of_int(quadratic_ring rational_field (&0,d)) n =
                (real_of_int n,&0)) /\
           (!x1 y1 x2 y2.
              ring_mul(quadratic_ring rational_field (&0,d)) (x1,y1) (x2,y2) =
              (x1 * x2 + d * y1 * y2,x1 * y2 + x2 * y1)) /\
           (!x y. rational x /\ rational y
                  ==> ring_pow(quadratic_ring rational_field (&0,d)) (x,y) 2 =
                      (x pow 2 + d * y pow 2,&2 * x * y))`,
  ASM_SMT_TAC[SQO_CLAUSES; RING_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The biquadratic field Q(sqrt d1, sqrt d2) is a number field.              *)
(* ------------------------------------------------------------------------- *)

let SBQ_NONSQUARE = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2))
           ==> !x. x IN ring_carrier(quadratic_ring rational_field (&0,d1))
                   ==> ~(ring_pow (quadratic_ring rational_field (&0,d1)) x 2 =
                         (d2,&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; SBQ_QR_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PAIR_EQ; REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN SUBST_ALL_TAC)) THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `!x. rational x ==> ~(x pow 2 = d1 * d2)` THEN
    DISCH_THEN(MP_TAC o SPEC `d1 * b:real`) THEN
    ASM_SMT_TAC[RATIONAL_CLOSED];
    ASM_SMT_TAC[]]);;

let SBQ_NUMBER_FIELD = prove
 (`!d1 d2. rational d1 /\ rational d2 /\
           (!x. rational x ==> ~(x pow 2 = d1)) /\
           (!x. rational x ==> ~(x pow 2 = d2)) /\
           (!x. rational x ==> ~(x pow 2 = d1 * d2))
           ==> number_field(quadratic_ring rational_field (&0,d1)) /\
               number_field(quadratic_ring
                             (quadratic_ring rational_field (&0,d1))
                             ((&0,&0),(d2,&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `d1:real`] NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  ASM_SMT_TAC[SBQ_NONSQUARE; NF_QUADRATIC_NUMBER_FIELD; SBQ_QR_CLAUSES;
    RATIONAL_NUM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10examples_iface;;
type_invention_error := ellport_h10examples_tie;;
