(* ========================================================================= *)
(* The Eisenstein integers ZZ[omega], omega^2 + omega + 1 = 0, as the ring   *)
(* quadratic_ring integer_ring (1,-1) of pairs (a,b) = a + b omega: norm,    *)
(* conjugation and units. Division by rounding makes it Euclidean, hence a   *)
(* PID and a UFD. The elements 2 and sqrt(-3) = 1 + 2 omega are prime, and   *)
(* their powers can be extracted.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 43 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/algebra.ml";;
needs "ANT/ufd.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eisenstein_iface = !the_interface;;
let ellport_eisenstein_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring, its norm and conjugation.                                       *)
(* ------------------------------------------------------------------------- *)

let eisenstein_ring = new_definition
 `eisenstein_ring = quadratic_ring integer_ring (&1,--(&1))`;;

let eis_norm = define
 `eis_norm(a:int,b:int) = a pow 2 - a * b + b pow 2`;;

let eis_conj = define
 `eis_conj(a:int,b:int) = (a - b,--b)`;;

let EISENSTEIN_RING_CLAUSES = prove
 (`ring_carrier eisenstein_ring = (:int#int) /\
   ring_0 eisenstein_ring = (&0,&0) /\
   ring_1 eisenstein_ring = (&1,&0) /\
   (!a b. ring_neg eisenstein_ring (a,b) = (--a,--b)) /\
   (!a b c d. ring_add eisenstein_ring (a,b) (c,d) = (a + c,b + d)) /\
   (!a b c d. ring_sub eisenstein_ring (a,b) (c,d) = (a - c,b - d)) /\
   (!a b c d. ring_mul eisenstein_ring (a,b) (c,d) =
              (a * c - b * d,a * d + b * c - b * d))`,
  MP_TAC(ISPECL [`integer_ring`; `&1:int`; `--(&1):int`]
    QUADRATIC_RING_CLAUSES) THEN
  MP_TAC(ISPECL [`integer_ring`; `&1:int`; `--(&1):int`] QUADRATIC_RING) THEN
  REWRITE_TAC[GSYM eisenstein_ring; INTEGER_RING; IN_UNIV] THEN
  SIMP_TAC[CROSS_UNIV; ring_sub; INTEGER_RING] THEN
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[]);;

let EISENSTEIN_CARRIER = prove
 (`!z. z IN ring_carrier eisenstein_ring`,
  REWRITE_TAC[EISENSTEIN_RING_CLAUSES; IN_UNIV]);;

let EIS_NORM_MUL = prove
 (`!z w. eis_norm(ring_mul eisenstein_ring z w) = eis_norm z * eis_norm w`,
  REWRITE_TAC[FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES; eis_norm] THEN
  INT_ARITH_TAC);;

let EIS_NORM_POS = prove
 (`!z. &0 <= eis_norm z`,
  REWRITE_TAC[FORALL_PAIR_THM; eis_norm] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  MP_TAC(ISPEC `&2 * a - b:int` INT_LE_POW_2) THEN
  MP_TAC(ISPEC `b:int` INT_LE_POW_2) THEN INT_ARITH_TAC);;

let EIS_NORM_EQ_0 = prove
 (`!z. eis_norm z = &0 <=> z = (&0,&0)`,
  REWRITE_TAC[FORALL_PAIR_THM; eis_norm; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  EQ_TAC THENL [DISCH_TAC; SIMP_TAC[] THEN INT_ARITH_TAC] THEN
  SUBGOAL_THEN `(b:int) pow 2 = &0 /\ (&2 * a - b) pow 2 = &0` MP_TAC THENL
   [ASM_SMT_TAC[INT_LE_POW_2];
    REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ] THEN INT_ARITH_TAC]);;

let EIS_NORM_POW = prove
 (`!z n. eis_norm(ring_pow eisenstein_ring z n) = eis_norm z pow n`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; EIS_NORM_MUL; INT_POW; EISENSTEIN_RING_CLAUSES;
    eis_norm] THEN
  CONV_TAC INT_REDUCE_CONV);;

let EIS_CONJ_CONJ = prove
 (`!z. eis_conj(eis_conj z) = z`,
  REWRITE_TAC[FORALL_PAIR_THM; eis_conj; PAIR_EQ] THEN INT_ARITH_TAC);;

let EIS_CONJ_MUL = prove
 (`!z w. eis_conj(ring_mul eisenstein_ring z w) =
         ring_mul eisenstein_ring (eis_conj z) (eis_conj w)`,
  REWRITE_TAC[FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES; eis_conj; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let EIS_MUL_CONJ = prove
 (`!z. ring_mul eisenstein_ring z (eis_conj z) = (eis_norm z,&0)`,
  REWRITE_TAC[FORALL_PAIR_THM; EISENSTEIN_RING_CLAUSES; eis_conj; eis_norm;
              PAIR_EQ] THEN
  INT_ARITH_TAC);;

let EIS_CONJ_DIVIDES = prove
 (`!z w. ring_divides eisenstein_ring (eis_conj z) (eis_conj w) <=>
         ring_divides eisenstein_ring z w`,
  ASM_SMT_TAC[ring_divides; EISENSTEIN_RING_CLAUSES; EIS_CONJ_MUL;
    EIS_CONJ_CONJ]);;

let EIS_NORM_4 = prove
 (`!a b. &4 * eis_norm(a,b) = (&2 * a - b) pow 2 + &3 * b pow 2`,
  REWRITE_TAC[eis_norm] THEN INT_ARITH_TAC);;

let EIS_NORM_2 = prove
 (`eis_norm(&2,&0) = &4`,
  REWRITE_TAC[eis_norm] THEN CONV_TAC INT_REDUCE_CONV);;

let EIS_NORM_SQRT3 = prove
 (`eis_norm(&1,&2) = &3`,
  REWRITE_TAC[eis_norm] THEN CONV_TAC INT_REDUCE_CONV);;

let EIS_NORM_NE_2 = prove
 (`!z. ~(eis_norm z = &2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  MP_TAC(SPEC_ALL EIS_NORM_4) THEN
  SPEC_TAC(`&2 * a - b:int`,`x:int`) THEN GEN_TAC THEN
  ASM_CASES_TAC `eis_norm(a,b) = &2` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abs(x:int) < &3 /\ abs(b:int) < &2` MP_TAC THENL
   [REWRITE_TAC[INT_ARITH `abs(x:int) < &3 <=> abs x < abs(&3)`;
      INT_ARITH `abs(x:int) < &2 <=> abs x < abs(&2)`; INT_LT_SQUARE_ABS] THEN
    ASM_SMT_TAC[INT_LE_POW_2];
    UNDISCH_TAC `&4 * &2 = (x:int) pow 2 + &3 * b pow 2`] THEN
  REWRITE_TAC[INT_ARITH `abs(x:int) < &3 <=>
                x = -- &2 \/ x = -- &1 \/ x = &0 \/ x = &1 \/ x = &2`;
              INT_ARITH `abs(x:int) < &2 <=>
                x = -- &1 \/ x = &0 \/ x = &1`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units, and the rational integers inside.                                  *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_UNIT = prove
 (`!z. ring_unit eisenstein_ring z <=> eis_norm z = &1`,
  GEN_TAC THEN REWRITE_TAC[ring_unit; EISENSTEIN_RING_CLAUSES; IN_UNIV] THEN
  ASM_SMT_TAC[EIS_NORM_MUL; eis_norm; INT_MUL_EQ_1; EIS_NORM_POS;
    EIS_MUL_CONJ]);;

let EISENSTEIN_UNITS = prove
 (`!z. ring_unit eisenstein_ring z <=>
       z = (&1,&0) \/ z = (--(&1),&0) \/ z = (&0,&1) \/
       z = (&0,--(&1)) \/ z = (&1,&1) \/ z = (--(&1),--(&1))`,
  REWRITE_TAC[EISENSTEIN_UNIT; FORALL_PAIR_THM; eis_norm; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN EQ_TAC THENL
   [DISCH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV] THEN
  SUBGOAL_THEN `abs(a:int) <= abs(&1) /\ abs(b:int) <= abs(&1)` MP_TAC THENL
   [REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
    MP_TAC(ISPEC `&2 * a - b:int` INT_LE_POW_2) THEN
    MP_TAC(ISPEC `&2 * b - a:int` INT_LE_POW_2) THEN ASM_INT_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let EISENSTEIN_RING_POW_INT = prove
 (`!n:int k. ring_pow eisenstein_ring (n,&0) k = (n pow k,&0)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; EISENSTEIN_RING_CLAUSES; INT_POW; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let EISENSTEIN_INT_DIVIDES = prove
 (`!m n:int. ring_divides eisenstein_ring (m,&0) (n,&0) <=> m divides n`,
  REWRITE_TAC[ring_divides; EXISTS_PAIR_THM; int_divides;
    EISENSTEIN_RING_CLAUSES; IN_UNIV; PAIR_EQ; INT_MUL_LZERO; INT_SUB_RZERO;
    INT_ADD_RID] THEN
  MESON_TAC[INT_MUL_RZERO]);;

let EISENSTEIN_INT_COPRIME = prove
 (`!m n:int. ring_coprime eisenstein_ring ((m,&0),(n,&0)) <=> coprime(m,n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_coprime; EISENSTEIN_RING_CLAUSES; IN_UNIV] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[INT_COPRIME] THEN
    X_GEN_TAC `d:int` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(d:int,&0:int)`) THEN
    ASM_REWRITE_TAC[EISENSTEIN_INT_DIVIDES; EISENSTEIN_UNIT; eis_norm] THEN
    DISCH_TAC THEN REWRITE_TAC[int_divides] THEN ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(m:int,n) ==> ?u v. u * m + v * n = &1`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `d:int#int` THEN STRIP_TAC THEN
    REWRITE_TAC[RING_UNIT_DIVIDES; EISENSTEIN_RING_CLAUSES] THEN
    SUBGOAL_THEN
     `(&1:int,&0:int) =
      ring_add eisenstein_ring (ring_mul eisenstein_ring (u,&0) (m,&0))
                               (ring_mul eisenstein_ring (v,&0) (n,&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EISENSTEIN_RING_CLAUSES; PAIR_EQ] THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SMT_TAC[RING_DIVIDES_LMUL;
        EISENSTEIN_RING_CLAUSES]]]);;

(* ------------------------------------------------------------------------- *)
(* Division with remainder by rounding: Euclidean, hence a PID and UFD.      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_EISENSTEIN_RING = prove
 (`integral_domain eisenstein_ring`,
  REWRITE_TAC[eisenstein_ring] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_QUADRATIC_RING THEN
  REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING; INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[GSYM eisenstein_ring; EISENSTEIN_RING_CLAUSES] THEN
  REWRITE_TAC[FORALL_PAIR_THM; quadratic_norm; GSYM EIS_NORM_EQ_0] THEN
  REWRITE_TAC[ring_sub; INTEGER_RING; INTEGER_RING_POW; eis_norm] THEN
  INT_ARITH_TAC);;

let EIS_ROUND_LEMMA = prove
 (`!x n:int. &0 < n ==> ?s. abs(&2 * (x - s * n)) <= n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `(&2 * x + n) div (&2 * n)` THEN
  ASM_SMT_TAC[]);;

let EIS_EUCLID_IDENTITY = prove
 (`!a1 a2 b1 b2 s t:int.
     eis_norm(b1,b2) *
     eis_norm(a1 - (b1 * s - b2 * t),a2 - (b1 * t + b2 * s - b2 * t)) =
     eis_norm((a1 * b1 - a1 * b2 + a2 * b2) - s * eis_norm(b1,b2),
              (a2 * b1 - a1 * b2) - t * eis_norm(b1,b2))`,
  REWRITE_TAC[eis_norm] THEN CONV_TAC INT_RING);;

let EIS_NORM_BOUND = prove
 (`!u v n:int. abs(&2 * u) <= n /\ abs(&2 * v) <= n
               ==> &4 * eis_norm(u,v) <= &3 * n pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&2 * u:int`; `n:int`] INT_LE_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`&2 * v:int`; `n:int`] INT_LE_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`abs(&2 * u:int)`; `n:int`; `abs(&2 * v:int)`; `n:int`]
    INT_LE_MUL2) THEN
  ASM_REWRITE_TAC[GSYM INT_ABS_MUL; INT_ABS_POS; eis_norm] THEN
  ASM_INT_ARITH_TAC);;

let EUCLIDEAN_EISENSTEIN_RING = prove
 (`euclidean_ring eisenstein_ring`,
  REWRITE_TAC[euclidean_ring; EISENSTEIN_RING_CLAUSES; IN_UNIV] THEN
  EXISTS_TAC `\z. num_of_int(eis_norm z)` THEN
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT; EIS_NORM_POS;
    FORALL_PAIR_THM; EXISTS_PAIR_THM; EISENSTEIN_RING_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `a2:int`; `b1:int`; `b2:int`] THEN
  REWRITE_TAC[GSYM EIS_NORM_EQ_0] THEN DISCH_TAC THEN
  ABBREV_TAC `N = eis_norm(b1,b2)` THEN
  SUBGOAL_THEN `&0:int < N` ASSUME_TAC THENL
   [ASM_MESON_TAC[EIS_NORM_POS; INT_LT_LE]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1 * b1 - a1 * b2 + a2 * b2:int`; `N:int`]
    EIS_ROUND_LEMMA) THEN
  MP_TAC(SPECL [`a2 * b1 - a1 * b2:int`; `N:int`] EIS_ROUND_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN
  MAP_EVERY EXISTS_TAC
   [`s:int`; `t:int`; `a1 - (b1 * s - b2 * t):int`;
    `a2 - (b1 * t + b2 * s - b2 * t):int`] THEN
  CONJ_TAC THENL [REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC; DISJ2_TAC] THEN
  MP_TAC(SPEC_ALL EIS_EUCLID_IDENTITY) THEN
  MP_TAC(SPECL [`(a1 * b1 - a1 * b2 + a2 * b2) - s * N:int`;
                `(a2 * b1 - a1 * b2) - t * N:int`; `N:int`]
    EIS_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`eis_norm (a1 - (b1 * s - b2 * t),a2 - (b1 * t + b2 * s - b2 * t))`,
           `m:int`) THEN
  SPEC_TAC(`eis_norm ((a1 * b1 - a1 * b2 + a2 * b2) - s * N,
                      a2 * b1 - a1 * b2 - t * N)`, `k:int`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`&4 * m:int`; `&3 * N:int`; `N:int`] INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let PID_EISENSTEIN_RING = prove
 (`PID eisenstein_ring`,
  MATCH_MP_TAC EUCLIDEAN_DOMAIN_IMP_PID THEN
  REWRITE_TAC[INTEGRAL_DOMAIN_EISENSTEIN_RING; EUCLIDEAN_EISENSTEIN_RING]);;

let UFD_EISENSTEIN_RING = prove
 (`UFD eisenstein_ring`,
  SIMP_TAC[PID_IMP_UFD; PID_EISENSTEIN_RING]);;

(* ------------------------------------------------------------------------- *)
(* The primes 2 and sqrt(-3), and extraction of their powers.                *)
(* ------------------------------------------------------------------------- *)

let EIS_INT_MUL_EQ_4 = prove
 (`!x y:int. &0 <= x /\ &0 <= y /\ x * y = &4 /\ ~(x = &1) /\ ~(y = &1)
             ==> x = &2 /\ y = &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:int = &0) /\ ~(y:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_ARITH `~(&4:int = &0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2:int`; `x:int`; `y:int`] INT_LE_RMUL) THEN
  MP_TAC(SPECL [`x:int`; `&2:int`; `y:int`] INT_LE_LMUL) THEN
  ASM_INT_ARITH_TAC);;

let EIS_INT_MUL_EQ_3 = prove
 (`!x y:int. &0 <= x /\ &0 <= y /\ x * y = &3 ==> x = &1 \/ y = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(x:int = &0) /\ ~(y:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_ARITH `~(&3:int = &0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2:int`; `x:int`; `&2:int`; `y:int`] INT_LE_MUL2) THEN
  ASM_INT_ARITH_TAC);;

let EISENSTEIN_IRREDUCIBLE_2 = prove
 (`ring_irreducible eisenstein_ring (&2,&0)`,
  REWRITE_TAC[ring_irreducible; EISENSTEIN_RING_CLAUSES; IN_UNIV;
              EISENSTEIN_UNIT] THEN
  ASM_SMT_TAC[eis_norm; EIS_NORM_MUL; EIS_INT_MUL_EQ_4; EIS_NORM_NE_2;
    EIS_NORM_POS]);;

let EISENSTEIN_IRREDUCIBLE_SQRT3 = prove
 (`ring_irreducible eisenstein_ring (&1,&2)`,
  REWRITE_TAC[ring_irreducible; EISENSTEIN_RING_CLAUSES; IN_UNIV;
              EISENSTEIN_UNIT] THEN
  ASM_SMT_TAC[eis_norm; EIS_NORM_MUL; EIS_INT_MUL_EQ_3; EIS_NORM_POS]);;

let EISENSTEIN_PRIME_2 = prove
 (`ring_prime eisenstein_ring (&2,&0)`,
  MESON_TAC[PID_IRREDUCIBLE_EQ_PRIME; PID_EISENSTEIN_RING;
            EISENSTEIN_IRREDUCIBLE_2]);;

let EISENSTEIN_PRIME_SQRT3 = prove
 (`ring_prime eisenstein_ring (&1,&2)`,
  MESON_TAC[PID_IRREDUCIBLE_EQ_PRIME; PID_EISENSTEIN_RING;
            EISENSTEIN_IRREDUCIBLE_SQRT3]);;

let EISENSTEIN_EXTRACT_2_SQRT3 = prove
 (`!z. ~(z = (&0,&0))
       ==> ?A B w. z = ring_mul eisenstein_ring
                         (ring_pow eisenstein_ring (&2,&0) A)
                         (ring_mul eisenstein_ring
                            (ring_pow eisenstein_ring (&1,&2) B) w) /\
                   ~ring_divides eisenstein_ring (&2,&0) w /\
                   ~ring_divides eisenstein_ring (&1,&2) w`,
  MATCH_MP_TAC(REWRITE_RULE[WF_IND]
   (ISPEC `\z:int#int. num_of_int(eis_norm z)` WF_MEASURE)) THEN
  SIMP_TAC[MEASURE; GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT; EIS_NORM_POS] THEN
  X_GEN_TAC `z:int#int` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM EIS_NORM_EQ_0] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_divides eisenstein_ring (&2,&0) z` THENL
   [ASM_SMT_TAC[ring_divides; EISENSTEIN_CARRIER; EIS_NORM_MUL; EIS_NORM_2;
      EIS_NORM_EQ_0; EIS_NORM_POS; ring_pow; RING_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_divides eisenstein_ring (&1,&2) z` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    REWRITE_TAC[EISENSTEIN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int#int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:int#int`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EIS_NORM_MUL; EIS_NORM_SQRT3]) THEN
    REWRITE_TAC[EIS_NORM_MUL; EIS_NORM_SQRT3; GSYM EIS_NORM_EQ_0; IMP_IMP] THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `y:int#int` EIS_NORM_POS) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:num` (X_CHOOSE_THEN `B:num`
     (X_CHOOSE_THEN `w:int#int` (CONJUNCTS_THEN2 SUBST1_TAC
       STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`A:num`; `SUC B`; `w:int#int`] THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_AC; EISENSTEIN_CARRIER];
    MAP_EVERY EXISTS_TAC [`0:num`; `0:num`; `z:int#int`] THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_LID; EISENSTEIN_CARRIER]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eisenstein_iface;;
type_invention_error := ellport_eisenstein_tie;;
