(* ========================================================================= *)
(* The Picard groups of the orders Z + n O_K of the imaginary quadratic      *)
(* fields K = Q(sqrt(-N)): finiteness of the group, and principal powers of  *)
(* invertible ideals.                                                        *)
(*                                                                           *)
(* Let N be squarefree, K = imq_field N, n > 0, and O the order of           *)
(* conductor n, conductor_order (imq_field N) n.                             *)
(*                                                                           *)
(* - The Picard group of O is finite (IMQ_ORDER_FINITE_PICARD_GROUP).        *)
(*   Every lattice is b (Z w + Z) with w in the fundamental domain of the    *)
(*   modular group (IMQC_LATTICE_REDUCED). If it is an invertible ideal of   *)
(*   O, then w is a root of a form A w^2 + B w + C with integers A > 0, B,   *)
(*   C whose discriminant is that of O, and its class is determined by w.    *)
(*   The fundamental domain has only finitely many roots of forms of a       *)
(*   given discriminant d, since there |B| <= A and 3 A^2 <= |d|             *)
(*   (IMQC_FINITE_REDUCED).                                                  *)
(* - For an invertible ideal j of O some power j^m, m > 0, is a principal    *)
(*   ideal (x), and then x cnj(x) = N(j)^m                                   *)
(*   (IMQ_ORDER_INVERTIBLE_POW_PRINCIPAL): the class of j has finite order   *)
(*   and the norm of j^m is N(j)^m (IMQC_IDEAL_NORM_POW).                    *)
(*                                                                           *)
(* Sources: D. A. Cox, "Primes of the form x^2 + n y^2" (section 2, reduced  *)
(* forms and the finiteness of the class number; section 7, orders in        *)
(* quadratic fields and their ideal classes); S. Lang, "Elliptic Functions"  *)
(* (chapter 8, lattices in quadratic fields).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

needs "Congruent/imqproper.ml";;
needs "Modular/modular_group.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Reduction: every lattice is b (Z w + Z) with w in the fundamental domain  *)
(* of the modular group, and the fundamental domain has finitely many roots  *)
(* of integral quadratic forms of a given discriminant.                      *)
(* ------------------------------------------------------------------------- *)

let IMQC_LATTICE_REDUCED = prove
 (`!L. complex_lattice L
       ==> ?b w. ~(b = Cx(&0)) /\ w IN modular_fundamental_domain /\
                 L = period_lattice (b * w) b`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_LATTICE_TAU; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  MAP_EVERY EXISTS_TAC
   [`a * automorphy_factor g z`; `fractional_linear g z`] THEN
  ASM_SMT_TAC[COMPLEX_ENTIRE; AUTOMORPHY_FACTOR_NONZERO; IN_MODULAR_GROUP;
    IN_UPPER_HALFPLANE; LATTICE_TAU_EQ;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let IMQC_REDUCED_BOUNDS = prove
 (`!a b x y D.
        &1 <= a /\ abs x <= &1 / &2 /\ &3 / &4 <= y pow 2 /\
        &2 * a * x = --b /\ (&2 * a * y) pow 2 = D
        ==> abs a <= D /\ abs b <= D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a pow 2 * &3 / &4 <= a pow 2 * y pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * &1 <= a * a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs a * abs x <= abs a * &1 / &2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    REWRITE_TAC[GSYM REAL_ABS_MUL]] THEN
  ASM_SMT_TAC[]);;

let IMQC_FINITE_REDUCED = prove
 (`!d:int.
        FINITE {z | z IN modular_fundamental_domain /\
                    ?A B C:int.
                        &0 < A /\ B pow 2 - &4 * A * C = d /\
                        Cx(real_of_int A) * z pow 2 +
                        Cx(real_of_int B) * z + Cx(real_of_int C) =
                        Cx(&0)}`,
  GEN_TAC THEN
  MP_TAC(SPEC `abs d:int` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\(A,B). complex(--real_of_int B / (&2 * real_of_int A),
                           sqrt(--real_of_int d) / (&2 * real_of_int A)))
          {(A:int,B:int) | abs A <= &K /\ abs B <= &K}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_INT_BOX; SUBSET; IN_ELIM_THM; IN_IMAGE;
    EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  X_GEN_TAC `z:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`A:int`; `B:int`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
  MP_TAC(SPECL
   [`real_of_int A`; `real_of_int B`; `real_of_int C`; `z:complex`]
   IMQP_FORM_RE_IM) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  SUBGOAL_THEN
   `&4 * real_of_int A * real_of_int C - real_of_int B pow 2 =
    --real_of_int d`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= real_of_int A` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_le] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(real_of_int d) = &K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`real_of_int A`; `real_of_int B`; `Re z`; `Im z`; `--real_of_int d`]
   IMQC_REDUCED_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[int_le; int_abs_th; int_of_num_th] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&2 * real_of_int A * Re z = --real_of_int B` THEN
      UNDISCH_TAC `&1 <= real_of_int A` THEN CONV_TAC REAL_FIELD;
      SUBGOAL_THEN `sqrt(--real_of_int d) = &2 * real_of_int A * Im z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_UNIQUE THEN ASM_REWRITE_TAC[] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&1 <= real_of_int A` THEN CONV_TAC REAL_FIELD]];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Picard group of an order is finite: a class contains an ideal         *)
(* b (Z w + Z) with w in the fundamental domain, w is one of the finitely    *)
(* many roots there of forms of the discriminant of the order, and w         *)
(* determines the class.                                                     *)
(* ------------------------------------------------------------------------- *)

let IMQ_ORDER_FINITE_PICARD_GROUP = prove
 (`!N n. squarefree N /\ ~(n = 0)
         ==> FINITE(group_carrier(picard_group(conductor_order (imq_field N)
               n)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:complex`,`:B`] CARD_LE_FINITE) THEN
  EXISTS_TAC
   `{z | z IN modular_fundamental_domain /\
         ?A B C:int.
            &0 < A /\
            B pow 2 - &4 * A * C =
            &n pow 2 * (if (N == 3) (mod 4) then -- &N else -- &4 * &N) /\
            Cx(real_of_int A) * z pow 2 +
            Cx(real_of_int B) * z + Cx(real_of_int C) = Cx(&0)}` THEN
  REWRITE_TAC[IMQC_FINITE_REDUCED] THEN
  MATCH_MP_TAC CARD_LE_RELATIONAL_FULL THEN
  EXISTS_TAC
   `\(z:complex) (c:(complex->bool)->bool).
        ?b. ~(b = Cx(&0)) /\
            invertible_ideal (conductor_order (imq_field N) n)
              (period_lattice (b * z) b) /\
            c = ideal_class (conductor_order (imq_field N) n)
                  (period_lattice (b * z) b)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[PICARD_GROUP; IMQ_ORDER_CLAUSES; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[IMQ_ORDER_INVERTIBLE_IDEAL; IMQ_ORDER_IDEAL_LATTICE;
      IMQC_LATTICE_REDUCED; IMQ_ORDER_INVERTIBLE_IDEAL_FORM;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`z:complex`; `c:(complex->bool)->bool`;
      `c':(complex->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b':complex` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t ->
      MP_TAC(SPECL [`N:num`; `n:num`; t] IMQ_ORDER_INVERTIBLE_IDEAL))
     [`period_lattice (b' * z) b'`; `period_lattice (b * z) b`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IDEAL_CLASS_EQ; IMQ_ORDER_CLAUSES; IMQ_ORDER_IDEAL_CLASS] THEN
    EXISTS_TAC `b' / b:complex` THEN
    ASM_SIMP_TAC[GSYM PERIOD_LATTICE_SCALE; COMPLEX_DIV_EQ_0; COMPLEX_DIV_RMUL;
      COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* A power of an invertible ideal j with a positive exponent m is a          *)
(* principal ideal (x), and x cnj(x) = N(j)^m.                               *)
(* ------------------------------------------------------------------------- *)

let IMQC_IDEAL_NORM_POW = prove
 (`!N n j m.
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) j
        ==> ideal_norm (conductor_order (imq_field N) n)
              (ideal_pow (conductor_order (imq_field N) n) j m) =
            ideal_norm (conductor_order (imq_field N) n) j EXP m`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[ideal_pow; IDEAL_NORM_CARRIER; EXP;
    IMQ_ORDER_IDEAL_NORM_MUL; INVERTIBLE_IDEAL_POW; IMQ_ORDER_CLAUSES]);;

let IMQ_ORDER_INVERTIBLE_POW_PRINCIPAL = prove
 (`!N n j.
      squarefree N /\ ~(n = 0) /\
      invertible_ideal (conductor_order (imq_field N) n) j
      ==> ?m x. ~(m = 0) /\
                x IN ring_carrier (conductor_order (imq_field N) n) /\
                ideal_pow (conductor_order (imq_field N) n) j m =
                ideal_generated (conductor_order (imq_field N) n) {x} /\
                x * cnj x =
                Cx(&(ideal_norm (conductor_order (imq_field N) n) j)) pow m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `m = CARD(group_carrier
              (picard_group(conductor_order (imq_field N) n)))` THEN
  EXISTS_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`picard_group(conductor_order (imq_field N) n)`;
    `ideal_class (conductor_order (imq_field N) n) j`]
   GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[IDEAL_CLASS_IN_PICARD_GROUP; IMQ_ORDER_CLAUSES;
    PICARD_GROUP_POW; PICARD_CLASS_EQ_ID; INVERTIBLE_IDEAL_POW;
    principal_ideal; LEFT_IMP_EXISTS_THM; IMQ_ORDER_FINITE_PICARD_GROUP] THEN
  ASM_SMT_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY; INVERTIBLE_IDEAL_IMP_NONZERO;
    IDEAL_GENERATED_0; IMQ_ORDER_CLAUSES; IMQ_ORDER_IDEAL_NORM_PRINCIPAL;
    IMQC_IDEAL_NORM_POW; COMPLEX_MUL_CNJ; CX_POW; REAL_OF_NUM_POW;
    INVERTIBLE_IDEAL_POW; IMQ_ORDER_FINITE_PICARD_GROUP]);;
