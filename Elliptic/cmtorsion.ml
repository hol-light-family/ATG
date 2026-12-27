(* ========================================================================= *)
(* The torsion points of y^2 = x^3 + k x over Q, for every rational k <> 0.  *)
(* Their number divides 4 (EC_J1728_TORSION_DIVIDES_FOUR); the points of     *)
(* order 2 are (0,0) and, when k = -t^2, the points (t,0)                    *)
(* (EC_J1728_ORDER_2); and for k = -t^2 the torsion points are O, (0,0),     *)
(* (t,0) and (-t,0) (SJ1_TORSION_2X2_SET). So every congruent-number curve   *)
(* y^2 = x^3 - n^2 x has just these four torsion points.                     *)
(*                                                                           *)
(* The upper bound comes from reduction. Modulo a prime p = 3 (mod 4) of     *)
(* good reduction the curve has p + 1 points, and Dirichlet's theorem gives  *)
(* such primes in suitable residue classes, so the number of torsion points  *)
(* divides 4. The points of order 2 are then found explicitly.               *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 56 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/gauss.ml";;
needs "Elliptic/quaternary.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_cmtorsion_iface = !the_interface;;
let ellport_cmtorsion_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Torsion orders from Dirichlet's theorem.                                  *)
(* ------------------------------------------------------------------------- *)

let SDQ_PRIME_EXISTS = prove
 (`!d k N:num.
        1 <= d /\ coprime(k,d) /\ ~(N = 0)
        ==> ?p. prime p /\ (p == k) (mod d) /\ ~(p divides N)`,
  ASM_SMT_TAC[DIRICHLET; INFINITE; num_FINITE; DIVIDES_LE]);;

let SDQ_CONG_FACTOR = prove
 (`!p a b c d:num. (p == a + b * c) (mod (b * d)) ==> (p == a) (mod b)`,
  NUMBER_TAC);;

let SDQ_COPRIME_SQUARE = prove
 (`!a b c:num. a * a = b * c + 1 ==> coprime(a,b)`,
  NUMBER_TAC);;

let SDQ_FOUR_STEP = prove
 (`!n u p:num.
        n divides 4 * u /\ (p == 2 * u + 1) (mod (4 * u)) /\
        n divides p + 1
        ==> n divides 4`,
  NUMBER_TAC);;

let DIRICHLET_DIVIDES_FOUR = prove
 (`!n N. ~(N = 0) /\
        (!p. prime p /\ (p == 3) (mod 4) /\ ~(p divides N)
             ==> n divides (p + 1))
        ==> n divides 4`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H")) THEN
  MP_TAC(SPECL [`8`; `3`; `N:num`] SDQ_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN CONV_TAC COPRIME_CONV;
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)] THEN
  USE_THEN "H" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV
     (SPECL [`q:num`; `3`; `4`; `0`; `2`] SDQ_CONG_FACTOR)) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `?t. q + 1 = 4 * (2 * t + 1)`
    (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `q DIV 8` THEN
    ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4 * (2 * t + 1)`; `2 * (2 * t + 1) + 1`; `N:num`]
    SDQ_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SDQ_COPRIME_SQUARE THEN EXISTS_TAC `(2 * t + 1) + 1` THEN
    ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)] THEN
  USE_THEN "H" (MP_TAC o SPEC `r:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SDQ_CONG_FACTOR o
      REWRITE_RULE[ARITH_RULE `2 * (2 * t + 1) + 1 = 3 + 4 * t`]);
    DISCH_TAC] THEN
  ASM_SIMP_TAC[SDQ_FOUR_STEP]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo primes with p + 1 points.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The point counts over F_p.                                                *)
(* ------------------------------------------------------------------------- *)

let SRM_J1728_CARD_MODP = prove
 (`!p c. prime p /\ (p == 3) (mod 4) /\
         c IN ring_carrier(integer_mod_ring p)
         ==> CARD(ec_curve(integer_mod_ring p,&0,&0,&0,c,&0)) = p + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 < p` ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  ASM_SMT_TAC[SPA_EC_CARD_X3_AX; SPA_NEG1_NONSQUARE; CARD_INTEGER_MOD_RING;
    FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
    INTEGER_MOD_RING_CLAUSES; INT_REM_LT; INT_OF_NUM_LT; INT_POS]);;

(* ------------------------------------------------------------------------- *)
(* Good reduction: the discriminant is -64 k^3.                              *)
(* ------------------------------------------------------------------------- *)

let SRM_DISC_J1728 = prove
 (`!k. ec_disc(rational_field,&0,&0,&0,k,&0) = --(&64) * k pow 3`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

let SRM_PMULT_UNIT = prove
 (`!p n k m. prime p /\ ~(p divides n) /\ ~(k = &0) /\ rat_pint p (inv k)
             ==> ~rat_pmult p 1 (--(&n) * k pow m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`; `0`; `--(&n) * k pow m`; `inv k pow m`]
    RAT_PMULT_MUL) THEN
  ASM_SMT_TAC[RAT_PMULT_0; RAT_PINT_POW; ADD_CLAUSES; REAL_POW_INV;
    REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_POW_EQ_0; SXA_RAT_PMULT_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The order of the torsion divides p + 1.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_J1728_TORSION_MODP = prove
 (`!k p. rational k /\ ~(k = &0) /\ prime p /\ (p == 3) (mod 4) /\
        rat_pint p k /\ rat_pint p (inv k)
        ==> FINITE {P | ec_curve(rational_field,&0,&0,&0,k,&0) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,&0,&0,&0,k,&0))
                                      P n = NONE} /\
            CARD {P | ec_curve(rational_field,&0,&0,&0,k,&0) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,&0,&0,k,&0))
                                    P n = NONE}
            divides (p + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(p = 2)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~rat_pmult p 1 (ec_disc(rational_field,&0,&0,&0,k,&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SRM_DISC_J1728] THEN MATCH_MP_TAC SRM_PMULT_UNIT THEN
    ASM_REWRITE_TAC[ARITH_RULE `64 = 2 EXP 6`] THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[EC_TORSION_REDUCTION_DIVIDES; EC_REDUCE_CURVE_GOOD; RAT_REDUCE_0;
    RAT_PINT_NUM; EC_GROUP_NONSINGULAR; ec_nonsingular; SRM_J1728_CARD_MODP]);;

(* ------------------------------------------------------------------------- *)
(* All primes outside a finite set make k a p-unit, so with                  *)
(* DIRICHLET_DIVIDES_FOUR the order of the torsion divides 4. At n = 0 this  *)
(* lemma gives one such prime in the residue class, which makes the torsion  *)
(* finite.                                                                   *)
(* ------------------------------------------------------------------------- *)

let SRM_PUNIT_PRIMES = prove
 (`!k. rational k /\ ~(k = &0)
       ==> ?N. ~(N = 0) /\
               !p. prime p /\ ~(p divides N)
                   ==> ~(p = 2) /\ rat_pint p k /\ rat_pint p (inv k)`,
  GEN_TAC THEN REWRITE_TAC[RATIONAL_INT_FRAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  EXISTS_TAC `num_of_int(abs(&2 * m * n))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_ABS_POS;
    INT_DIVIDES_RABS] THEN
  ASM_SMT_TAC[rat_pint; REAL_INV_DIV; INT_DIVIDES_RMUL; INT_DIVIDES_REFL]);;

let SRM_TORSION_DIVIDES = prove
 (`!s:A->bool N d e q.
        ~(N = 0) /\ ~(e = 0) /\
        (!p. prime p /\ (p == q) (mod d) /\ ~(p divides N)
             ==> FINITE s /\ CARD s divides (p + 1)) /\
        (!n. ~(N = 0) /\
             (!p. prime p /\ (p == q) (mod d) /\ ~(p divides N)
                  ==> n divides (p + 1))
             ==> n divides e)
        ==> FINITE s /\ CARD s divides e`,
  ASM_SMT_TAC[DIVIDES_ZERO]);;

let EC_J1728_TORSION_DIVIDES_FOUR = prove
 (`!k. rational k /\ ~(k = &0)
      ==> FINITE {P | ec_curve(rational_field,&0,&0,&0,k,&0) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,&0,&0,k,&0))
                                    P n = NONE} /\
          CARD {P | ec_curve(rational_field,&0,&0,&0,k,&0) P /\
                    ?n. ~(n = 0) /\
                        group_pow (ec_group(rational_field,&0,&0,&0,k,&0))
                                  P n = NONE}
          divides 4`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:real` SRM_PUNIT_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SRM_TORSION_DIVIDES THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `4`; `3`] THEN
  ASM_SMT_TAC[EC_J1728_TORSION_MODP; DIRICHLET_DIVIDES_FOUR]);;

(* ------------------------------------------------------------------------- *)
(* Points of order 2.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_J1728_ORDER_2 = prove
 (`!k P. rational k /\ ~(k = &0)
        ==> (P IN group_carrier(ec_group(rational_field,&0,&0,&0,k,&0)) /\
             group_element_order (ec_group(rational_field,&0,&0,&0,k,&0)) P =
             2 <=>
             P = SOME(&0,&0) \/
             ?t. rational t /\ k = --(t pow 2) /\ P = SOME(t,&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `k:real`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM; SRM_DISC_J1728; REAL_POW_EQ_0];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,k,&0)`;
                 `P:(real#real)option`] GROUP_ELEMENT_ORDER_EQ_2_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ c <=> d) ==> (a ==> (b <=> c)) ==> (a /\ b <=> d)`) THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg;
    option_DISTINCT; option_INJ; PAIR_EQ; IN_RATIONAL_FIELD;
    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; REAL_MUL_LZERO; REAL_ADD_LID;
    REAL_ADD_RID] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[REAL_ARITH `--y = y <=> y = &0`] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_CASES_TAC `x:real = &0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `x:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y:real) pow 2 = x pow 3 + k * x`; `~(x:real = &0)`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ASM_SMT_TAC[RATIONAL_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The group of y^2 = x^3 + k x for rational k <> 0 (discriminant -64 k^3).  *)
(* ------------------------------------------------------------------------- *)

let ST4_GROUP = prove
 (`!k. rational k /\ ~(k = &0)
       ==> group_carrier(ec_group(rational_field,&0,&0,&0,k,&0)) =
           ec_curve(rational_field,&0,&0,&0,k,&0) /\
           group_id(ec_group(rational_field,&0,&0,&0,k,&0)) = NONE`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `k:real`; `&0`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[EC_DISC_ISOG2_FORM; RATIONAL_NUM] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(k = &0)` THEN CONV_TAC REAL_RING;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of y^2 = x^3 + k x.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q) and the orders of its elements.              *)
(* ------------------------------------------------------------------------- *)

let SJ1_ORDER_TORSION = prove
 (`!a1 a2 a3 a4 a6 P.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        ~(group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
          0)
        ==> ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
            ?n. ~(n = 0) /\
                group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                NONE`,
  ASM_SMT_TAC[EC_RATIONAL_GROUP; IN; GROUP_POW_ELEMENT_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* The curves y^2 = x^3 + k x: the points of order 2 are torsion points.     *)
(* ------------------------------------------------------------------------- *)

let SJ1_NONSING = prove
 (`!k. rational k /\ ~(k = &0)
       ==> rational(&0) /\ rational k /\
           ~(ec_disc(rational_field,&0,&0,&0,k,&0) = &0)`,
  SIMP_TAC[SRM_DISC_J1728; RATIONAL_NUM; REAL_ENTIRE; REAL_POW_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let SJ1_GROUP = prove
 (`!k. rational k /\ ~(k = &0)
       ==> (!P. P IN group_carrier(ec_group(rational_field,&0,&0,&0,k,&0)) <=>
                ec_curve(rational_field,&0,&0,&0,k,&0) P) /\
           group_id(ec_group(rational_field,&0,&0,&0,k,&0)) = NONE`,
  SIMP_TAC[ST4_GROUP; IN]);;

let SJ1_ORDER2_TORSION = prove
 (`!k P. rational k /\ ~(k = &0) /\
         (P = SOME(&0,&0) \/
          ?t. rational t /\ k = --(t pow 2) /\ P = SOME(t,&0))
         ==> ec_curve(rational_field,&0,&0,&0,k,&0) P /\
             ?n. ~(n = 0) /\
                 group_pow (ec_group(rational_field,&0,&0,&0,k,&0)) P n =
                 NONE`,
  ASM_SMT_TAC[SJ1_NONSING; EC_J1728_ORDER_2; SJ1_ORDER_TORSION]);;

(* ------------------------------------------------------------------------- *)
(* The torsion set: {O, (0,0), (t,0), (-t,0)} for k = -t^2.                  *)
(* ------------------------------------------------------------------------- *)

let SJ1_CARD_SUBSET_4 = prove
 (`!s t:A->bool.
        FINITE t /\ CARD t divides 4 /\ s SUBSET t /\ CARD s = 4 ==> t = s`,
  ASM_SMT_TAC[CARD_SUBSET_EQ; CARD_SUBSET; DIVIDES_LE]);;

let SJ1_TORSION_2X2_SET = prove
 (`!t. rational t /\ ~(t = &0)
       ==> {P | ec_curve(rational_field,&0,&0,&0,--(t pow 2),&0) P /\
                ?n. ~(n = 0) /\
                    group_pow
                     (ec_group(rational_field,&0,&0,&0,--(t pow 2),&0))
                     P n = NONE} =
           {NONE, SOME(&0,&0), SOME(t,&0), SOME(--t,&0)}`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational(--(t pow 2)) /\ ~(--(t pow 2) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_NEG_EQ_0; REAL_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `--(t pow 2)` EC_J1728_TORSION_DIVIDES_FOUR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0,&0), SOME(t,&0), SOME(--t,&0)} = 4`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{NONE, SOME(&0,&0), SOME(t,&0), SOME(--t,&0)} SUBSET
    {P | ec_curve(rational_field,&0,&0,&0,--(t pow 2),&0) P /\
         ?n. ~(n = 0) /\
             group_pow (ec_group(rational_field,&0,&0,&0,--(t pow 2),&0))
                       P n = NONE}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[IN_ELIM_THM] THENL
     [ASM_SMT_TAC[ec_curve; SJ1_GROUP; GROUP_POW_ID];
      MATCH_MP_TAC SJ1_ORDER2_TORSION THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[SJ1_ORDER2_TORSION];
      ASM_SMT_TAC[SJ1_ORDER2_TORSION; RATIONAL_CLOSED]];
    ALL_TAC] THEN
  MATCH_MP_TAC SJ1_CARD_SUBSET_4 THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_cmtorsion_iface;;
type_invention_error := ellport_cmtorsion_tie;;
