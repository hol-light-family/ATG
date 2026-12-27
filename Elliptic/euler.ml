(* ========================================================================= *)
(* The rational points of y^2 = x^3 + 1 are O, (-1,0), (0,+-1) and (2,+-3)   *)
(* (the statement behind Euler's theorem of 1738 that 8 and 9 are the only   *)
(* consecutive positive cube and square). Moving (-1,0) to the origin gives  *)
(* y^2 = x^3 - 3x^2 + 3x, whose 2-isogenous curve is y^2 = x^3 + 6x^2 - 3x.  *)
(* The point-based 2-isogeny criterion EC_ISOG2_FINITE_POINTS shows that     *)
(* E(Q) is finite (positivity on one side, a mod 3 descent on the other).    *)
(* Reduction mod 5 then shows that the six known points are all of it.       *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/flt3.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_euler_iface = !the_interface;;
let ellport_euler_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let EULER_INT_NO_SOLUTIONS_LEMMA_1 = prove
 (`!m e k:int.
      coprime(m,e) /\
      k pow 2 = --(m pow 4) + &6 * m pow 2 * e pow 2 + &3 * e pow 4
      ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&3 divides (m:int)` THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG3_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    MP_TAC(SPEC `k:int` CONG3_INT_SQUARE_NE_2) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `--d + &2 * (m:int) pow 2 * e pow 2 + e pow 4 - &1` THEN
    ASM_INT_ARITH_TAC] THEN
  SUBGOAL_THEN `~(&3 divides (e:int))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&3:int` o
      GEN_REWRITE_RULE I [INT_COPRIME]) THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    UNDISCH_TAC `&3 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `&3 divides (k:int)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `--(&27) * (b:int) pow 4 + &18 * b pow 2 * e pow 2 +
                e pow 4` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
  UNDISCH_TAC `~(&3 divides (e:int))` THEN REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
  ONCE_REWRITE_TAC[GSYM CONG3_INT_DIVIDES_SQUARE] THEN
  REWRITE_TAC[INT_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `(a:int) pow 2 + &9 * b pow 4 - &6 * b pow 2 * e pow 2` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The rank: y^2 = x^3 - 3x^2 + 3x has finite Mordell-Weil group.            *)
(* ------------------------------------------------------------------------- *)

let EULER_INT_NO_SOLUTIONS = prove
 (`!m e k:int.
        coprime(m,e)
        ==> ~(k pow 2 = --(m pow 4) + &6 * m pow 2 * e pow 2 + &3 * e pow 4) /\
            ~(k pow 2 = &3 * m pow 4 + &6 * m pow 2 * e pow 2 - e pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[EULER_INT_NO_SOLUTIONS_LEMMA_1];
    MP_TAC(SPECL [`e:int`; `m:int`; `k:int`] EULER_INT_NO_SOLUTIONS_LEMMA_1)
      THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[INT_COPRIME_SYM]; CONV_TAC INT_RING]]);;

let EULER_BAR_DESCENT = prove
 (`!x y u d. rational y /\ rational u /\ ~(x = &0) /\
             y pow 2 = x pow 3 + &6 * x pow 2 - &3 * x /\
             (d = --(&1) \/ d = &3)
             ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ISOG2_BAR_DESCENT_INT THEN
  MAP_EVERY EXISTS_TAC [`&6`; `--(&3)`; `y:real`] THEN
  ASM_REWRITE_TAC[REAL_ARITH `a + b * x + --c * y = a + b * x - c * y`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[INTEGER_CLOSED] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int`; `n:int`; `k:int`] EULER_INT_NO_SOLUTIONS) THEN
  ASM_SMT_TAC[]);;

let EULER_INT_DIVIDES_3 = prove
 (`!d:int. (d divides &3 \/ d divides --(&3)) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &3 \/ d = --(&3)`,
  CONG_INT_DIVISORS_TAC `3`);;

let EULER_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,--(&3),&0,&3,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\
          y pow 2 = x pow 3 - &3 * x pow 2 + &3 * x) /\
   (!x y. ec_curve(rational_field,&0,&6,&0,--(&3),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\
          y pow 2 = x pow 3 + &6 * x pow 2 - &3 * x)`,
  ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]);;

let EULER_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,--(&3),&0,&3,&0)))`,
  (* The class of alpha at an affine point of the curve (a,b): x d = w^2.   *)
  let classes a b =
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
                RATIONAL_FIELD_CLAUSES] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[RATIONAL_NUM; ec_isog2_alpha]; ALL_TAC] THEN
    MP_TAC(ISPECL [a; b; `SOME(x:real,y:real)`]
      RATIONAL_ISOG2_ALPHA_CLASSES) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; ec_isog2_alpha;
                    RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EULER_CURVE_CLAUSES]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) in
  MP_TAC(SPECL [`--(&3):int`; `&3:int`;
                `{NONE, SOME(&0:real,&0:real)}`;
                `{NONE, SOME(&0:real,&0:real)}`] EC_ISOG2_FINITE_POINTS) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * --(&3)) = &6`;
              REAL_ARITH `(--(&3)) pow 2 - &4 * &3 = --(&3)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EULER_CURVE_CLAUSES;
      CONJUNCT1 ec_curve; CONJUNCT1 ec_add; EC_ADD_EQ_NONE;
      RATIONAL_FIELD_CLAUSES; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    classes `--(&3):int` `&3:int` THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`--x`; `x pow 2 - &3 * x + &3`] REAL_LT_MUL) THEN
      ASM_SMT_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_POW_2;
      EULER_INT_DIVIDES_3; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES];
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONJUNCT1 ec_curve;
      EULER_CURVE_CLAUSES; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point;
      CONJUNCT1 ec_add; RATIONAL_NUM; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  classes `&6:int` `--(&3):int` THEN
  MP_TAC(SPEC `d:int` EULER_INT_DIVIDES_3) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; int_neg_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w:real`; `--(&1)`] EULER_BAR_DESCENT);
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &3`; `&3`] EULER_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `w:real`]] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The torsion, by reduction mod 5 (6 points); the six points are torsion    *)
(* because E(Q) is finite.                                                   *)
(* ------------------------------------------------------------------------- *)

let EULER_CURVE_MOD5 = prove
 (`ec_curve(integer_mod_ring 5,&0,&2,&0,&3,&0) =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,&4), SOME(&3,&2), SOME(&3,&3)}`,
  EC_CURVE_MOD_POINTS_TAC);;

let EULER_TORSION = prove
 (`{P | ec_curve(rational_field,&0,--(&3),&0,&3,&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,--(&3),&0,&3,&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,--(&1)), SOME(&3,&3),
    SOME(&3,--(&3))}`,
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 5 (&0) /\ rat_pint 5 (--(&3)) /\ rat_pint 5 (&3) /\
    ~rat_pmult 5 1 (ec_disc(rational_field,&0,--(&3),&0,&3,&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`5`; `--(&432):int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; INT_DIVIDES_RNEG;
      GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `5` THEN
  MP_TAC(SPECL [`5`; `--(&3)`; `&3`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rat_reduce 5 (&0) = &0 /\ rat_reduce 5 (--(&3)) = &2 /\
    rat_reduce 5 (&3) = &3`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[int_neg_th; int_of_num_th; RAT_REDUCE_INT]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; EULER_CURVE_MOD5] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`&0`; `--(&3)`; `&0`; `&3`; `&0`]
    EC_RATIONAL_FINITE_TORSION) THEN
  REWRITE_TAC[EULER_FINITE; RATIONAL_NUM; RATIONAL_NEG_EQ;
              EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN; ec_curve;
    EULER_CURVE_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The rational points of y^2 = x^3 + 1.                                     *)
(* ------------------------------------------------------------------------- *)

let EULER_TRANS_POINTS = prove
 (`ec_curve(rational_field,&0,--(&3),&0,&3,&0) =
   {NONE, SOME(&0,&0), SOME(&1,&1), SOME(&1,--(&1)), SOME(&3,&3),
    SOME(&3,--(&3))}`,
  ASM_SMT_TAC[EULER_TORSION; EC_RATIONAL_FINITE_TORSION; EULER_FINITE;
    RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM]);;

let EULER_POINTS = prove
 (`ec_curve(rational_field,&0,&0,&0,&0,&1) =
   {NONE, SOME(--(&1),&0), SOME(&0,&1), SOME(&0,--(&1)), SOME(&2,&3),
    SOME(&2,--(&3))}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
    NOT_IN_EMPTY; option_DISTINCT; option_INJ; PAIR_EQ; IN;
    CONJUNCT1 ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  MP_TAC(AP_THM EULER_TRANS_POINTS `SOME(x + &1,y:real)`) THEN
  REWRITE_TAC[REWRITE_RULE[IN] (SPEC_ALL IN_INSERT);
    REWRITE_RULE[IN] NOT_IN_EMPTY; option_DISTINCT; option_INJ; PAIR_EQ;
    EULER_CURVE_CLAUSES; EC_CURVE_J0] THEN
  SUBGOAL_THEN `rational(x + &1) <=> rational x` SUBST1_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `x = (x + &1) - &1` SUBST1_TAC THENL
       [REAL_ARITH_TAC; RATIONAL_TAC];
      RATIONAL_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_euler_iface;;
type_invention_error := ellport_euler_tie;;
