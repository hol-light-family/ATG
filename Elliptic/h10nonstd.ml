(* ========================================================================= *)
(* The curve of the H10(Q) preprint over Q(sqrt 2): its data, heights, and   *)
(* valuations at the primes of Z[sqrt 2].                                    *)
(*                                                                           *)
(* The OpenAI preprint "Hilbert's tenth problem over the rational numbers"   *)
(* (2026) works with E: y^2 = x^3 - d^2 x over F = Q(sqrt 2), where          *)
(* d = 75 - 53 sqrt 2, and with its conjugate.                               *)
(*                                                                           *)
(* - Definitions: the two curves (h10q_curve, h10q_ccurve), the rank-one     *)
(*   data m E(F) = Z P0 of the preprint's Proposition 2.1 (h10q_rankdata),   *)
(*   the number of points of a reduction (h10q_redcard), and polynomial      *)
(*   terms with integer coefficients (zterm, zval_real, zval_int).           *)
(* - Heights: heights over Q(sqrt 2), and the growth of the height on the    *)
(*   multiples of P0 (H10_HEIGHT_SQRT2, H10_CANHEIGHT_GROWTH).               *)
(* - Valuations at a prime P of Z[sqrt 2] above an odd prime q: P is         *)
(*   unramified with residue characteristic q, and the valuation of          *)
(*   x + y sqrt 2 is at least the smaller of the q-adic valuations of x      *)
(*   and y (SIB_PVAL_BASICS, SIM_PRIME_ABOVE, SIB_PVAL_PAIR).                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 130 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/h10curve.ml";;
needs "Elliptic/h10phi.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10nonstd_iface = !the_interface;;
let ellport_h10nonstd_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The curve E: y^2 = x^3 - d^2 x over Q(sqrt 2), d = 75 - 53 sqrt 2, its  *)
(* conjugate, and the rank-one data of the preprint's Proposition 2.1:     *)
(* m E(F) = Z P0 with P0 of infinite order.                               *)

let h10q_curve = new_definition
 `h10q_curve =
        (sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),(&0,&0))`;;

let h10q_ccurve = new_definition
 `h10q_ccurve =
        (sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,-- &7950),(&0,&0))`;;

let h10q_rankdata = new_definition
 `h10q_rankdata m P0 <=>
        0 < m /\ P0 IN group_carrier(ec_group h10q_curve) /\
        (!n. ~(n = &0) ==> ~(group_zpow (ec_group h10q_curve) P0 n = NONE)) /\
        IMAGE (\Q. group_pow (ec_group h10q_curve) Q m)
              (group_carrier(ec_group h10q_curve)) =
        IMAGE (group_zpow (ec_group h10q_curve) P0) (:int)`;;

(* The number of points of the reduction at P of y^2 = x^3 + b x.          *)

let h10q_redcard = new_definition
 `h10q_redcard P b =
        CARD(group_carrier
              (ec_group(nf_residue_field sqrt2_field P,
                        ring_0(nf_residue_field sqrt2_field P),
                        nf_residue sqrt2_field P (&0,&0),
                        ring_0(nf_residue_field sqrt2_field P),
                        nf_residue sqrt2_field P b,
                        nf_residue sqrt2_field P (&0,&0))))`;;

(* Polynomials with integer coefficients in the variables ZVar j.          *)

let zterm_INDUCT,zterm_RECURSION = define_type
 "zterm = ZVar num | ZConst int | ZAdd zterm zterm | ZMul zterm zterm";;

let zval_real = define
 `(zval_real (a:num->real) (ZVar j) = a j) /\
  (zval_real a (ZConst c) = real_of_int c) /\
  (zval_real a (ZAdd s t) = zval_real a s + zval_real a t) /\
  (zval_real a (ZMul s t) = zval_real a s * zval_real a t)`;;

let zval_int = define
 `(zval_int (x:num->int) (ZVar j) = x j) /\
  (zval_int x (ZConst c) = c) /\
  (zval_int x (ZAdd s t) = zval_int x s + zval_int x t) /\
  (zval_int x (ZMul s t) = zval_int x s * zval_int x t)`;;

let zvars = define
 `(zvars (ZVar j) = {j}) /\
  (zvars (ZConst c) = {}) /\
  (zvars (ZAdd s t) = zvars s UNION zvars t) /\
  (zvars (ZMul s t) = zvars s UNION zvars t)`;;

(* ------------------------------------------------------------------------- *)
(* Heights over Q and Q(sqrt 2).                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A bound for a product of three integers.                                  *)
(* ------------------------------------------------------------------------- *)

let SIH_ABS_MUL3_LE = prove
 (`!a:int b:int c:int x:int y:int z:int.
        abs a <= x /\ abs b <= y /\ abs c <= z
        ==> abs(a * b * c) <= x * y * z`,
  ASM_SMT_TAC[INT_ABS_MUL; INT_LE_MUL2; INT_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The complex embeddings of Q(sqrt 2) on integral pairs.                    *)
(* ------------------------------------------------------------------------- *)

let SIH_SQRT2_EMBEDDINGS = prove
 (`complex_embeddings sqrt2_field HAS_SIZE 2`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; SQRT2_FIELD_NUMBER_FIELD;
    sqrt2_field; SQO_EXTENSION_DEGREE; RATIONAL_NUM;
    FLT4_RATIONAL_SQUARE_NE_2]);;

let SIH_EMB_PAIR = prove
 (`!g a b.
        g IN complex_embeddings sqrt2_field
        ==> g(real_of_int a,real_of_int b) =
            Cx(real_of_int a) + Cx(real_of_int b) * g(&0,&1)`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(real_of_int a,real_of_int b) =
    ring_add sqrt2_field (ring_of_int sqrt2_field a)
     (ring_mul sqrt2_field (ring_of_int sqrt2_field b) (&0,&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INT; RING_MUL; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_INT; SQRT2_FIELD_CLAUSES; RATIONAL_NUM]);;

let SIH_EMB_SQRT2 = prove
 (`!g. g IN complex_embeddings sqrt2_field
       ==> g(&0,&1) * g(&0,&1) = Cx(&2)`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_mul sqrt2_field (&0,&1) (&0,&1) = ring_of_num sqrt2_field 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[SQRT2_FIELD_CLAUSES; PAIR_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; SQRT2_FIELD_CLAUSES;
      RATIONAL_NUM]);;

let SIH_NORM_SQRT2_LE = prove
 (`!z. &0 <= z /\ z * z = &2 ==> z <= &2`,
  ASM_SMT_TAC[REAL_LT_MUL2]);;

let SIH_EMB_NORM = prove
 (`!g a b.
        g IN complex_embeddings sqrt2_field
        ==> norm(g(real_of_int a,real_of_int b)) <=
            abs(real_of_int a) + &2 * abs(real_of_int b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SIH_EMB_PAIR] THEN
  SUBGOAL_THEN `norm((g:real#real->complex)(&0,&1)) <= &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[SIH_NORM_SQRT2_LE; SIH_EMB_SQRT2; COMPLEX_NORM_MUL;
     COMPLEX_NORM_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Cx(real_of_int a)`;
                 `Cx(real_of_int b) * (g:real#real->complex)(&0,&1)`]
    NORM_TRIANGLE) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MP_TAC(SPECL [`abs(real_of_int b)`;
                `norm((g:real#real->complex)(&0,&1))`; `&2`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC);;

let SIH_EMB_REAL = prove
 (`!g c. g IN complex_embeddings sqrt2_field
         ==> norm(g(real_of_int c,&0)) = abs(real_of_int c)`,
  ASM_SMT_TAC[SIH_EMB_PAIR; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
    COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The height of (x0 + x1 sqrt 2)/x2.                                        *)
(* ------------------------------------------------------------------------- *)

let SIH_PHEIGHT_INT = prove
 (`!a b c B.
        ~(c:int = &0) /\ abs(real_of_int a) <= B /\
        abs(real_of_int b) <= B /\ abs(real_of_int c) <= B
        ==> nf_pheight sqrt2_field
              ((real_of_int a,real_of_int b),(real_of_int c,&0)) <=
            &2 * log(&4 * B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs(real_of_int c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nf_pheight] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= y ==> x - y <= b`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SIH_SQRT2_EMBEDDINGS; HAS_SIZE; SUM_BOUND; LOG_MONO_LE_IMP;
     SIH_EMB_REAL; SIH_EMB_NORM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `P:real#real->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[NFHT_NORM_POS; SQRT2_FIELD_NUMBER_FIELD] THEN
  SUBGOAL_THEN
   `&0:int <= nf_pairval sqrt2_field P
               ((real_of_int a,real_of_int b),(real_of_int c,&0))`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[int_le; int_of_num_th]] THEN
  SUBGOAL_THEN
   `(real_of_int a,real_of_int b) IN
    ring_carrier(ring_of_integers sqrt2_field) /\
    (real_of_int c,&0) IN ring_carrier(ring_of_integers sqrt2_field) /\
    ~((real_of_int c,&0) = ring_0 sqrt2_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SQRT2_INTEGERS; IN_ELIM_PAIR_THM; SQRT2_FIELD_CLAUSES;
                PAIR_EQ; INTEGER_REAL_OF_INT; INTEGER_CLOSED] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[nf_pairval; NUMBER_FIELD_VALUATION_RING_OF_INTEGERS;
    SQRT2_FIELD_NUMBER_FIELD]);;

let SIH_DIV_PAIR = prove
 (`!x0 x1 x2.
        rational x0 /\ rational x1 /\ rational x2 /\ ~(x2 = &0)
        ==> ring_div sqrt2_field (x0,x1) (x2,&0) = (x0 / x2,x1 / x2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; SQRT2_FIELD_CLAUSES; RATIONAL_NUM; PAIR_EQ] THEN
  UNDISCH_TAC `~(x2 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let SIH_HEIGHT_SQRT2_INT = prove
 (`!p0 q0 p1 q1 p2 q2 H0 H1 H2.
        ~(q0:int = &0) /\ ~(q1:int = &0) /\ ~(q2:int = &0) /\
        ~(p2:int = &0) /\
        abs p0 <= &H0 /\ abs q0 <= &H0 /\
        abs p1 <= &H1 /\ abs q1 <= &H1 /\
        abs p2 <= &H2 /\ abs q2 <= &H2
        ==> nf_height sqrt2_field
             (ring_div sqrt2_field
               (real_of_int p0 / real_of_int q0,
                real_of_int p1 / real_of_int q1)
               (real_of_int p2 / real_of_int q2,&0)) <=
            &2 * log(&4 * &H0 * &H1 * &H2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(real_of_int q0 = &0) /\ ~(real_of_int q1 = &0) /\
    ~(real_of_int q2 = &0) /\ ~(real_of_int p2 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div sqrt2_field
      (real_of_int p0 / real_of_int q0,real_of_int p1 / real_of_int q1)
      (real_of_int p2 / real_of_int q2,&0) =
    ring_div sqrt2_field
      (real_of_int(p0 * q1 * q2),real_of_int(p1 * q0 * q2))
      (real_of_int(q0 * q1 * p2),&0)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SIH_DIV_PAIR; RATIONAL_REAL_OF_INT; RATIONAL_CLOSED;
      int_mul_th; REAL_ENTIRE; REAL_DIV_EQ_0; PAIR_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(real_of_int q0 = &0)`; `~(real_of_int q1 = &0)`;
      `~(real_of_int q2 = &0)`; `~(real_of_int p2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sqrt2_field`; `(real_of_int(p0 * q1 * q2),real_of_int(p1 * q0 * q2))`;
    `(real_of_int(q0 * q1 * p2),&0)`] NF_PHEIGHT_DIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_FIELD_CLAUSES; PAIR_EQ;
      RATIONAL_REAL_OF_INT; RATIONAL_NUM; int_mul_th; REAL_ENTIRE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SIH_PHEIGHT_INT THEN ASM_REWRITE_TAC[INT_ENTIRE] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL t SIH_ABS_MUL3_LE))
   [[`p0:int`; `q1:int`; `q2:int`; `&H0:int`; `&H1:int`; `&H2:int`];
    [`q0:int`; `p1:int`; `q2:int`; `&H0:int`; `&H1:int`; `&H2:int`];
    [`q0:int`; `q1:int`; `p2:int`; `&H0:int`; `&H1:int`; `&H2:int`]] THEN
  ASM_REWRITE_TAC[int_le; int_abs_th; int_mul_th; int_of_num_th] THEN
  REAL_ARITH_TAC);;

let H10_HEIGHT_SQRT2 = prove
 (`!x0 x1 x2.
        rational x0 /\ rational x1 /\ rational x2 /\ ~(x2 = &0)
        ==> nf_height sqrt2_field (ring_div sqrt2_field (x0,x1) (x2,&0)) <=
            &2 * log(&4 * &(rat_height x0) * &(rat_height x1) *
                     &(rat_height x2))`,
  ASM_SMT_TAC[RAT_HEIGHT_WORKS; SIH_HEIGHT_SQRT2_INT]);;

(* ------------------------------------------------------------------------- *)
(* Growth of the height on the multiples of P0.                              *)
(* ------------------------------------------------------------------------- *)

let SIH_CURVE_FACTS = prove
 (`number_field sqrt2_field /\
   (&0,&0) IN ring_carrier sqrt2_field /\
   (&0,&0) IN ring_carrier sqrt2_field /\
   (&0,&0) IN ring_carrier sqrt2_field /\
   (-- &11243,&7950) IN ring_carrier sqrt2_field /\
   (&0,&0) IN ring_carrier sqrt2_field /\
   ~(ec_disc(sqrt2_field,(&0,&0),(&0,&0),(&0,&0),(-- &11243,&7950),
             (&0,&0)) = ring_0 sqrt2_field)`,
  REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; SWG_CARRIER; SWG_DISC_NONZERO]);;

let SIH_CANHEIGHT_ZPOW = prove
 (`!P0 n.
        P0 IN group_carrier(ec_group h10q_curve)
        ==> nf_eccanheight h10q_curve
              (group_zpow (ec_group h10q_curve) P0 n) =
            real_of_int n pow 2 * nf_eccanheight h10q_curve P0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM h10q_curve]
    (MATCH_MP NF_EC_GROUP SIH_CURVE_FACTS)) THEN
  MP_TAC(REWRITE_RULE[GSYM h10q_curve]
    (MATCH_MP NF_ECCANHEIGHT_NEG SIH_CURVE_FACTS)) THEN
  MP_TAC(REWRITE_RULE[GSYM h10q_curve]
    (MATCH_MP NF_ECCANHEIGHT_POW SIH_CURVE_FACTS)) THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ec_curve h10q_curve (group_pow (ec_group h10q_curve) P0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_POW; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve h10q_curve P0` ASSUME_TAC THENL
   [UNDISCH_TAC `P0 IN group_carrier(ec_group h10q_curve)` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
    (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_POW; int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let H10_CANHEIGHT_GROWTH = prove
 (`!m P0. h10q_rankdata m P0
         ==> ?c0 C. &0 < c0 /\
                    !n x y. group_zpow (ec_group h10q_curve) P0 n = SOME(x,y)
                            ==> c0 * real_of_int n pow 2 - C <=
                                nf_height sqrt2_field x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[h10q_rankdata] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM h10q_curve]
    (MATCH_MP NF_ECCANHEIGHT_NAIVE SIH_CURVE_FACTS)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (LABEL_TAC "naive")) THEN
  EXISTS_TAC `nf_eccanheight h10q_curve P0` THEN EXISTS_TAC `c:real` THEN
  ASM_SMT_TAC[h10q_curve; NF_EC_GROUP; SIH_CURVE_FACTS; IN; NF_ECCANHEIGHT_POS;
    NF_ECCANHEIGHT_EQ_0; INT_OF_NUM_EQ; GROUP_ZPOW_POW; GROUP_ZPOW; nf_echeight;
    SIH_CANHEIGHT_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial terms with integer coefficients.                               *)
(* ------------------------------------------------------------------------- *)

let ZVAL_REAL_INT = prove
 (`!t x. zval_real (\j. real_of_int(x j)) t = real_of_int(zval_int x t)`,
  MATCH_MP_TAC zterm_INDUCT THEN
  SIMP_TAC[zval_real; zval_int; int_add_th; int_mul_th]);;

(* ------------------------------------------------------------------------- *)
(* Valuations at a prime P of Z[sqrt 2] above an odd prime q.                *)
(* ------------------------------------------------------------------------- *)

let SIB_PVAL_BASICS = prove
 (`!q P. prime q /\ ~(q = 2) /\
         prime_ideal (ring_of_integers sqrt2_field) P /\
         ring_of_num sqrt2_field q IN P
         ==> ~(P = {ring_0 sqrt2_field}) /\
             ring_char(nf_residue_field sqrt2_field P) = q /\
             ramification_index (integer_ring,ring_of_integers sqrt2_field)
               (ring_of_int sqrt2_field) P = 1`,
  ASM_SMT_TAC[SQRT2_FIELD_CLAUSES; PRIME_IMP_NZ; nf_residue_field;
    RING_OF_NUM_IN_PRIME_IDEAL;
    RING_OF_INTEGERS; SQRT2_UNRAMIFIED]);;

let SIB_PVAL_NUM = prove
 (`!q P n. prime q /\ ~(q = 2) /\
           prime_ideal (ring_of_integers sqrt2_field) P /\
           ring_of_num sqrt2_field q IN P /\ ~(n = 0)
           ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I
                 P (&n,&0) =
               &(index q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `q:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(&n,&0) = ring_mul sqrt2_field
                (ring_pow sqrt2_field (ring_of_num sqrt2_field q) (index q n))
                (ring_of_num sqrt2_field m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[SQRT2_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num sqrt2_field q IN ring_carrier sqrt2_field /\
    ~(ring_of_num sqrt2_field q = ring_0 sqrt2_field) /\
    ring_of_num sqrt2_field m IN ring_carrier sqrt2_field /\
    ~(ring_of_num sqrt2_field m = ring_0 sqrt2_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT2_FIELD_CLAUSES; RATIONAL_NUM;
     PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SMT_TAC[NUMBER_FIELD_VALUATION_MUL; SQRT2_FIELD_NUMBER_FIELD; RING_POW;
    INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    NUMBER_FIELD_VALUATION_POW; NF_RESIDUE_CHAR; SVI_RING_OF_INT_UNIT;
    RING_OF_INT_OF_NUM; num_divides; PRIME_COPRIME_EQ; SIB_PVAL_BASICS]);;

let SIB_PVAL_RAT = prove
 (`!q P x. prime q /\ ~(q = 2) /\
           prime_ideal (ring_of_integers sqrt2_field) P /\
           ring_of_num sqrt2_field q IN P /\ rational x /\ ~(x = &0)
           ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I
                 P (x,&0) =
               dedekind_valuation
                 (ring_of_integers rational_field,rational_field) I
                 (rat_prime q) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_ALT]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `x * &b = &a \/ x * &b = -- &a` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
     (REAL_ARITH `abs x = y ==> x = y \/ x = --y`)) THEN
    UNDISCH_TAC `~(b = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P (x,&0) +
    dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P (&b,&0) =
    dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P (&a,&0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM NUMBER_FIELD_VALUATION_MUL; SQRT2_FIELD_NUMBER_FIELD;
     SQRT2_FIELD_CLAUSES; PAIR_EQ; RATIONAL_NUM; REAL_OF_NUM_EQ;
       SIB_PVAL_BASICS] THEN
    ASM_SMT_TAC[REAL_ADD_RID;
      NUMBER_FIELD_VALUATION_NEG; SQRT2_FIELD_CLAUSES; RATIONAL_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `x:real`; `a:num`; `b:num`] SEX_RAT_VAL_RAT) THEN
  ASM_SMT_TAC[rat_prime; SIB_PVAL_NUM]);;

let SIB_PVAL_SQRT2 = prove
 (`!q P. prime q /\ ~(q = 2) /\
         prime_ideal (ring_of_integers sqrt2_field) P /\
         ring_of_num sqrt2_field q IN P
         ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
               (&0,&1) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `P:real#real->bool`; `2`] SIB_PVAL_NUM) THEN
  ASM_SIMP_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN `index q 2 = 0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INDEX_EQ_0; DIVIDES_PRIME_PRIME; PRIME_2];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `P:real#real->bool`; `(&0,&1):real#real`;
                 `(&0,&1):real#real`] NUMBER_FIELD_VALUATION_MUL) THEN
  ASM_SMT_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_FIELD_CLAUSES; RATIONAL_NUM;
    SIB_PVAL_BASICS]);;

let SIB_PVAL_PAIR = prove
 (`!q P x y c.
        prime q /\ ~(q = 2) /\
        prime_ideal (ring_of_integers sqrt2_field) P /\
        ring_of_num sqrt2_field q IN P /\
        rational x /\ rational y /\ ~((x,y) = ring_0 sqrt2_field) /\
        (~(x = &0)
         ==> c <= dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime q) x) /\
        (~(y = &0)
         ==> c <= dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime q) y)
        ==> c <= dedekind_valuation
              (ring_of_integers sqrt2_field,sqrt2_field) I P (x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. rational t /\ ~(t = &0)
        ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I
              P (&0,t) =
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime q) t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM SIB_PVAL_RAT] THEN
    MP_TAC(ISPECL [`sqrt2_field`; `P:real#real->bool`; `(t,&0):real#real`;
                   `(&0,&1):real#real`] NUMBER_FIELD_VALUATION_MUL) THEN
    ASM_SIMP_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_FIELD_CLAUSES; PAIR_EQ;
                    RATIONAL_NUM; REAL_MUL_RZERO;
                    REAL_MUL_RID; REAL_ADD_RID; SIB_PVAL_BASICS;
                      SIB_PVAL_SQRT2] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y = &0` THENL
   [ASM_SMT_TAC[SQRT2_FIELD_CLAUSES; SIB_PVAL_RAT];
    ALL_TAC] THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `P:real#real->bool`; `(x,&0):real#real`;
                 `(&0,y):real#real`] NUMBER_FIELD_VALUATION_ADD) THEN
  ASM_SMT_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_FIELD_CLAUSES; RATIONAL_NUM;
    SIB_PVAL_RAT; SIB_PVAL_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* Primes of Z[sqrt 2] above an odd prime r.                                 *)
(* ------------------------------------------------------------------------- *)

(* A prime of Z[sqrt 2] containing an odd prime r lies above r, with         *)
(* ramification index 1, so v_P(r) = 1.                                      *)

let SIM_PRIME_ABOVE = prove
 (`!r P. prime r /\ ~(r = 2) /\
         prime_ideal (ring_of_integers sqrt2_field) P /\
         ring_of_num sqrt2_field r IN P
         ==> ~(P = {ring_0 sqrt2_field}) /\
             ring_char(nf_residue_field sqrt2_field P) = r /\
             ramification_index (integer_ring,ring_of_integers sqrt2_field)
               (ring_of_int sqrt2_field) P = 1 /\
             dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I P
               (ring_of_num sqrt2_field r) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0 sqrt2_field})` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT2_FIELD_CLAUSES; PRIME_IMP_NZ];
    ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[SWP_PRIME_INT; num_divides; SQRT2_FIELD_CLAUSES;
    DIVIDES_PRIME_PRIME; SQRT2_UNRAMIFIED; NF_RESIDUE_CHAR;
    SQRT2_FIELD_NUMBER_FIELD]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10nonstd_iface;;
type_invention_error := ellport_h10nonstd_tie;;
