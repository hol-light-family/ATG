(* ========================================================================= *)
(* The 2-descent on the congruent number curves E_D: y^2 = x^3 - D^2 x in    *)
(* Monsky's form, for D odd and squarefree (Bhargava and Burungale, "A       *)
(* Diophantine definition of Z in Q", Lemma 2.4; Monsky's appendix to        *)
(* Heath-Brown, "The size of Selmer groups for the congruent number          *)
(* problem, II").                                                            *)
(*                                                                           *)
(* monsky_cong Q U V is the system (2.2) of Bhargava and Burungale for the   *)
(* set Q of the primes of D and the vectors a = 1_U, b = 1_V:                *)
(*   A a = D_y b,   A b = D_y b + D_z a,                                     *)
(* where A_pq = [q/p] off the diagonal, A 1 = 0 (monsky_row of               *)
(* Elliptic/monsky.ml), y_p = [-1/p] and z_p = [2/p] (legbit).               *)
(*                                                                           *)
(* - The Kummer map P |-> (x, x - D) modulo squares is ec_full2_descent for  *)
(*   the roots (0, D, -D). Every rational point P with y <> 0 has a          *)
(*   translate P + T, 2 T = O, with x > D and v_2(x - D) even                *)
(*   (CGD_NORMALIZE), and then x = d(U) r^2, x - D = d(V) s^2 for sets U, V  *)
(*   of primes of D, d(U) the product of U (CGD_SUPPORT).                    *)
(* - At a prime p of D all three root differences have valuation one. A      *)
(*   pair of classes of even valuation that is locally solvable at p         *)
(*   consists of p-adic squares (CGD_FULL2_LOCSOLV_UNITS for units, any      *)
(*   three roots and any number field; CGD_LOCAL_SQUARES over Q);            *)
(*   translation by the 2-torsion classes (-1,-D) and (D,2) reduces every    *)
(*   locally solvable pair to this case (CGD_LOCAL_MAIN), and in Legendre    *)
(*   symbols the two conditions are the rows of the system at p              *)
(*   (CGD_BITS, CGD_LOCAL_SYSTEM).                                           *)
(* - Hence (U,V) solves the system (CONG_DESCENT_MONSKY). The pair is        *)
(*   trivial only if P + T is a double. On every elliptic curve over Q with  *)
(*   a point of infinite order, such a point of least canonical height is    *)
(*   not a double plus a torsion point (CGD_INFINITE_ORDER_NOT_DOUBLE; for   *)
(*   E_D, where the points of infinite order are those with y <> 0,          *)
(*   CGD_MINIMAL_POINT). So if D is a congruent number and every nonzero     *)
(*   solution has d(U) = j, then E_D has a rational point with x in j Q*^2   *)
(*   and y <> 0 (CONG_POINT_IN_CLASS).                                       *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/congruent.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/cmtorsion.ml";;
needs "Elliptic/monsky.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_congmonsky_iface = !the_interface;;
let ellport_congmonsky_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The system (2.2).                                                         *)
(* ------------------------------------------------------------------------- *)

let monsky_cong = new_definition
 `monsky_cong (Q:num->bool) (U:num->bool) (V:num->bool) <=>
        U SUBSET Q /\ V SUBSET Q /\
        !p. p IN Q
            ==> (monsky_row Q U p <=> legbit p (-- &1:int) /\ p IN V) /\
                (monsky_row Q V p <=>
                 ~(legbit p (-- &1:int) /\ p IN V <=>
                   legbit p (&2:int) /\ p IN U))`;;

(* ------------------------------------------------------------------------- *)
(* E_d: y^2 = x^3 - d^2 x as the curve with the roots 0, d, -d; its group    *)
(* and the values of the descent map.                                        *)
(* ------------------------------------------------------------------------- *)

let CGD_FULL2 = prove
 (`!d:real. ec_full2 rational_field (&0,d,--d) =
            (rational_field,&0,&0,&0,--(d pow 2),&0)`,
  GEN_TAC THEN
  REWRITE_TAC[ec_full2; RATIONAL_FIELD_CLAUSES; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let CGD_HYPS = prove
 (`!d. rational d /\ ~(d = &0)
       ==> field rational_field /\ ~(ring_char rational_field = 2) /\
           &0 IN ring_carrier rational_field /\
           d IN ring_carrier rational_field /\
           --d IN ring_carrier rational_field /\
           ~(&0 = d) /\ ~(&0 = --d) /\ ~(d = --d)`,
  ASM_SMT_TAC[FIELD_RATIONAL_FIELD; RING_CHAR_RATIONAL_FIELD;
    IN_RATIONAL_FIELD; RATIONAL_CLOSED]);;

let CGD_CURVE = prove
 (`!d x y. ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) (SOME(x,y)) <=>
           rational x /\ rational y /\ y pow 2 = x pow 3 - d pow 2 * x`,
  ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]);;

let CGD_GROUP = prove
 (`!d. rational d /\ ~(d = &0)
       ==> abelian_group
             (ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)) /\
           group_carrier
             (ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)) =
           ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) /\
           group_id (ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)) =
           NONE /\
           group_mul (ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)) =
           ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(d pow 2)`; `&0`] EC_RATIONAL_GROUP) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; SRM_DISC_J1728; REAL_ENTIRE; REAL_POW_EQ_0;
               REAL_NEG_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[]);;

let CGD_DOUBLE_NONE = prove
 (`!d x y. ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                  (SOME(x,y)) (SOME(x,y)) = NONE <=>
           y = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES] THEN
  ASM_SMT_TAC[]);;

let CGD_NONZERO = prove
 (`!d x y. y pow 2 = x pow 3 - d pow 2 * x /\ ~(y = &0)
           ==> ~(x = &0) /\ ~(x = d) /\ ~(x = --d) /\ ~(x - d = &0)`,
  CONV_TAC REAL_RING);;

let CGD_DESCENT = prove
 (`!d x y. ~(x = &0) /\ ~(x = d)
           ==> ec_full2_descent rational_field (&0,d,--d) (SOME(x,y)) =
               (x,x - d)`,
  ASM_SIMP_TAC[ec_full2_descent; RATIONAL_FIELD_OPS; REAL_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Translation by a point of order dividing 2: the sum is again a point      *)
(* with y <> 0, and the descent map is multiplicative.                       *)
(* ------------------------------------------------------------------------- *)

let CGD_GROUP_TRANSLATE = prove
 (`!G (x:A) t.
        abelian_group G /\ x IN group_carrier G /\ t IN group_carrier G /\
        group_mul G t t = group_id G
        ==> group_mul G (group_mul G x t) (group_mul G x t) =
            group_mul G x x /\
            group_mul G (group_mul G x t) t = x`,
  ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RID; abelian_group; GROUP_MUL]);;

let CGD_TRANSLATE = prove
 (`!d x y t.
        rational d /\ ~(d = &0) /\
        rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - d pow 2 * x /\
        ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) t /\
        ec_add (rational_field,&0,&0,&0,--(d pow 2),&0) t t = NONE
        ==> ?x' y' z1 z2.
              ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                     (SOME(x,y)) t = SOME(x',y') /\
              rational x' /\ rational y' /\ ~(y' = &0) /\
              y' pow 2 = x' pow 3 - d pow 2 * x' /\
              rational z1 /\ rational z2 /\
              x' * x * FST(ec_full2_descent rational_field (&0,d,--d) t) =
              z1 pow 2 /\
              (x' - d) * (x - d) *
              SND(ec_full2_descent rational_field (&0,d,--d) t) = z2 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0`; `d:real`; `--d`;
                 `SOME(x:real,y:real)`; `t:(real#real)option`]
    EC_FULL2_DESCENT_ADD) THEN
  ASM_SIMP_TAC[CGD_FULL2; CGD_CURVE; CGD_HYPS] THEN
  MP_TAC(ISPECL
   [`ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)`;
    `SOME(x:real,y:real)`; `t:(real#real)option`]
    CGD_GROUP_TRANSLATE) THEN
  MP_TAC(ISPECL
   [`ec_group (rational_field,&0,&0,&0,--(d pow 2),&0)`;
    `SOME(x:real,y:real)`; `t:(real#real)option`] GROUP_MUL) THEN
  ASM_SIMP_TAC[CGD_GROUP] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [IN] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o ONCE_DEPTH_CONV) [IN] THEN
  ASM_SIMP_TAC[CGD_CURVE] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                   (SOME(x:real,y:real)) t`,`r:(real#real)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ec_add; CGD_DOUBLE_NONE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[CGD_CURVE; CGD_DOUBLE_NONE; CGD_NONZERO; CGD_DESCENT;
    IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
    REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Normalization at the real place and at 2: some translate by a point of    *)
(* order dividing 2 has x > D and v_2(x - D) even. The classes of (0,0),     *)
(* (D,0) and (-D,0) are (-1,-D), (D,2) and (-D,-2 D) modulo squares.         *)
(* ------------------------------------------------------------------------- *)

let CGD_SQUARE_SIGN = prove
 (`!a b z. &0 < b /\ a * b = z pow 2 /\ ~(a = &0) ==> &0 < a`,
  ASM_SMT_TAC[REAL_LT_MUL; REAL_LE_POW_2; REAL_MUL_LNEG]);;

let CGD_POS_GT = prove
 (`!d x y. &0 < d /\ &0 < x /\ ~(y = &0) /\
           y pow 2 = x pow 3 - d pow 2 * x
           ==> d < x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:real`; `(d - x) * (d + x)`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LE_MUL; REAL_LT_POW_2]);;

let CGD_NORMALIZE_STEP = prove
 (`!D x y t c1 c2.
        ~(D = 0) /\
        rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - &D pow 2 * x /\
        ec_curve (rational_field,&0,&0,&0,--(&D pow 2),&0) t /\
        ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0) t t = NONE /\
        ec_full2_descent rational_field (&0,&D,--(&D)) t = (c1,c2) /\
        rational c2 /\ ~(c2 = &0) /\ &0 < x * c1 /\
        (&2 divides
         dedekind_valuation (ring_of_integers rational_field,rational_field)
           I (rat_prime 2) (x - &D) <=>
         &2 divides
         dedekind_valuation (ring_of_integers rational_field,rational_field)
           I (rat_prime 2) c2)
        ==> ?x' y'.
              ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0)
                     (SOME(x,y)) t = SOME(x',y') /\
              rational x' /\ rational y' /\ ~(y' = &0) /\
              y' pow 2 = x' pow 3 - &D pow 2 * x' /\
              &D < x' /\
              &2 divides
              dedekind_valuation
                (ring_of_integers rational_field,rational_field)
                I (rat_prime 2) (x' - &D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&D:real`; `x:real`; `y:real`; `t:(real#real)option`]
    CGD_TRANSLATE) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x':real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y':real` THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:real` (X_CHOOSE_THEN `z2:real`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&D:real`; `x:real`; `y:real`] CGD_NONZERO) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CGD_POS_GT; CGD_SQUARE_SIGN; CGD_NONZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`;
    `dedekind_valuation (ring_of_integers rational_field,rational_field)
       I (rat_prime 2)`] SJF_VAL) THEN
  REWRITE_TAC[PRIME_2] THEN
  ABBREV_TAC
   `v = dedekind_valuation (ring_of_integers rational_field,rational_field)
          I (rat_prime 2)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(z2 = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ENTIRE; CGD_NONZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `v:real->int` o check
   (fun th -> is_eq(concl th) && rand(concl th) = `z2 pow 2`)) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; CGD_NONZERO] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\i:int. &2 divides i`) THEN
  ASM_SIMP_TAC[INT_2_DIVIDES_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

let CGD_VAL2 = prove
 (`!D. ODD D
       ==> dedekind_valuation (ring_of_integers rational_field,rational_field)
             I (rat_prime 2) (&1) = &0 /\
           dedekind_valuation (ring_of_integers rational_field,rational_field)
             I (rat_prime 2) (&0 - &D) = &0 /\
           dedekind_valuation (ring_of_integers rational_field,rational_field)
             I (rat_prime 2) ((&D - &0) * (&D - --(&D))) = &1 /\
           dedekind_valuation (ring_of_integers rational_field,rational_field)
             I (rat_prime 2) (--(&D) - &D) = &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(D = 0) /\ ~(2 divides D)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `2` SJL_VAL) THEN REWRITE_TAC[PRIME_2] THEN
  ABBREV_TAC
   `v = dedekind_valuation (ring_of_integers rational_field,rational_field)
          I (rat_prime 2)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(v:real->int) (&D) = &0 /\ v (&2) = &1 /\ v (&1) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ; INDEX_ZERO; INDEX_REFL; INDEX_1] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 - d = --d /\ (d - &0) * (d - --d) = &2 * d pow 2
    /\ --d - d = --(&2 * d)`; RATIONAL_CLOSED; REAL_OF_NUM_EQ; ARITH_EQ;
    REAL_POW_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV);;

let CGD_TORSION_POINTS = prove
 (`!d. rational d
       ==> ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) NONE /\
           ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0)
                    (SOME(&0,&0)) /\
           ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0)
                    (SOME(d,&0)) /\
           ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0)
                    (SOME(--d,&0)) /\
           ec_add (rational_field,&0,&0,&0,--(d pow 2),&0) NONE NONE =
           NONE /\
           ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                  (SOME(&0,&0)) (SOME(&0,&0)) = NONE /\
           ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                  (SOME(d,&0)) (SOME(d,&0)) = NONE /\
           ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                  (SOME(--d,&0)) (SOME(--d,&0)) = NONE`,
  ASM_SMT_TAC[CGD_CURVE; CGD_DOUBLE_NONE; ec_curve; ec_add; RATIONAL_CLOSED]);;

let CGD_SIGNS = prove
 (`!d x. &0 < d /\ ~(x = &0)
         ==> (&0 < x ==> &0 < x * &1 /\ &0 < x * (d - &0)) /\
             (~(&0 < x)
              ==> &0 < x * ((&0 - d) * (&0 - --d)) /\
                  &0 < x * (--d - &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `x * &1 = x /\ x * (d - &0) = x * d /\
    x * ((&0 - d) * (&0 - --d)) = --x * d * d /\
    x * (--d - &0) = --x * d`] THEN
  ASM_SMT_TAC[REAL_LT_MUL]);;

let CGD_NORMALIZE = prove
 (`!D x y.
        ~(D = 0) /\ ODD D /\ rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - &D pow 2 * x
        ==> ?t x' y'.
              ec_curve (rational_field,&0,&0,&0,--(&D pow 2),&0) t /\
              ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0) t t = NONE /\
              ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0)
                     (SOME(x,y)) t = SOME(x',y') /\
              rational x' /\ rational y' /\ ~(y' = &0) /\
              y' pow 2 = x' pow 3 - &D pow 2 * x' /\
              &D < x' /\
              &2 divides
              dedekind_valuation
                (ring_of_integers rational_field,rational_field)
                I (rat_prime 2) (x' - &D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&D:real`; `x:real`; `y:real`] CGD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CGD_VAL2) THEN
  MP_TAC(SPEC `&D:real` CGD_TORSION_POINTS) THEN
  REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < x` THEN
  ASM_CASES_TAC
   `&2 divides
    dedekind_valuation (ring_of_integers rational_field,rational_field)
      I (rat_prime 2) (x - &D)` THENL
   [EXISTS_TAC `NONE:(real#real)option`;
    EXISTS_TAC `SOME(&D:real,&0:real)`;
    EXISTS_TAC `SOME(&0:real,&0:real)`;
    EXISTS_TAC `SOME(--(&D):real,&0:real)`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC CGD_NORMALIZE_STEP THEN
  ASM_SIMP_TAC[ec_full2_descent; RATIONAL_FIELD_OPS;
                  RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[PAIR_EQ; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM;
              UNWIND_THM1] THEN
  MP_TAC(SPECL [`&D:real`; `x:real`] CGD_SIGNS) THEN
  ASM_SMT_TAC[RATIONAL_CLOSED; INT_DIVIDES_0; REAL_ENTIRE; SJL_TWO_ODD]);;

(* ------------------------------------------------------------------------- *)
(* Local squares at a prime P of odd residue characteristic at which two     *)
(* root differences have valuation one: a locally solvable pair of P-units   *)
(* consists of P-adic squares, over any number field (the two conics of the  *)
(* covering have a coefficient of valuation one). Over Q the same follows    *)
(* for elements of even valuation.                                           *)
(* ------------------------------------------------------------------------- *)

let CGD_UNIT_IDS = prove
 (`!r:A ring d1 d2 i.
        d1 IN ring_carrier r /\ d2 IN ring_carrier r /\ i IN ring_carrier r /\
        ring_mul r d1 i = ring_1 r
        ==> ring_neg r (ring_mul r (ring_neg r d2) i) = ring_mul r d2 i /\
            ring_neg r (ring_mul r (ring_neg r (ring_mul r d1 d2)) i) = d2 /\
            ring_mul r (ring_mul r d2 i) d2 =
            ring_mul r d1 (ring_pow r (ring_mul r d2 i) 2)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CGD_FULL2_LOCSOLV_UNITS = prove
 (`!k:A ring P e1 e2 e3 d1 d2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ring_char (nf_residue_field k P) = 2) /\
        e1 IN ring_carrier k /\ e2 IN ring_carrier k /\ e3 IN ring_carrier k /\
        nf_pmult k P 1 (ring_sub k e2 e1) /\
        ~nf_pmult k P 2 (ring_sub k e2 e1) /\
        nf_pmult k P 1 (ring_sub k e3 e1) /\
        ~nf_pmult k P 2 (ring_sub k e3 e1) /\
        nf_pint k P d1 /\ ~nf_pmult k P 1 d1 /\
        nf_pint k P d2 /\ ~nf_pmult k P 1 d2 /\
        nf_full2_locsolv k P (e1,e2,e3) (d1,d2)
        ==> nf_psquare k P d1 /\ nf_psquare k P d2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d1:A`] NF_PINT_UNIT) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(d1:A) IN ring_carrier k /\ d2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NF_FULL2_LOCSOLV_CONIC) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN CONJ_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d1:A`;
                 `ring_neg k (ring_mul k d1 d2):A`; `ring_sub k e3 e1:A`]
    NF_CONIC_LOCSOLV_ONE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d1:A`;
                 `ring_neg k d2:A`; `ring_sub k e2 e1:A`]
    NF_CONIC_LOCSOLV_ONE) THEN
  ASM_SIMP_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `d1:A`; `d2:A`; `ring_inv k d1:A`]
    CGD_UNIT_IDS) THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    ASSUME_TAC)) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k d2 (ring_inv k d1):A`; `d2:A`]
    NF_PSQUARE_MUL) THEN
  ASM_SMT_TAC[NF_PSQUARE_SQUARES; RING_MUL; RING_INV; FIELD_MUL_EQ_0;
    NF_PMULT_0; NF_PMULT_NEG; RING_NEG_NEG;
      NF_PMULT_UNIT_MUL; NF_PINT_UNIT]);;

let CGD_LOCAL_UNIT = prove
 (`!q e1 e2 e3 x1 x2.
        prime q /\ ~(q = 2) /\
        rational e1 /\ rational e2 /\ rational e3 /\
        ~(e1 = e2) /\ ~(e1 = e3) /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) (e2 - e1) = &1 /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) (e3 - e1) = &1 /\
        rational x1 /\ rational x2 /\ ~(x1 = &0) /\ ~(x2 = &0) /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) x1 = &0 /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) x2 = &0 /\
        nf_full2_locsolv rational_field (rat_prime q) (e1,e2,e3) (x1,x2)
        ==> nf_psquare rational_field (rat_prime q) x1 /\
            nf_psquare rational_field (rat_prime q) x2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:num` SJL_PRIME) THEN ASM_SMT_TAC[RATIONAL_CLOSED;
    CGD_FULL2_LOCSOLV_UNITS; IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
    SJL_PINT_PMULT]);;

let CGD_LOCAL_SQUARES = prove
 (`!q e1 e2 e3 x1 x2.
        prime q /\ ~(q = 2) /\
        rational e1 /\ rational e2 /\ rational e3 /\
        ~(e1 = e2) /\ ~(e1 = e3) /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) (e2 - e1) = &1 /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) (e3 - e1) = &1 /\
        rational x1 /\ rational x2 /\ ~(x1 = &0) /\ ~(x2 = &0) /\
        &2 divides
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) x1 /\
        &2 divides
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) x2 /\
        nf_full2_locsolv rational_field (rat_prime q) (e1,e2,e3) (x1,x2)
        ==> nf_psquare rational_field (rat_prime q) x1 /\
            nf_psquare rational_field (rat_prime q) x2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `x1:real`] SJL_EVEN_SCALE) THEN
  MP_TAC(SPECL [`q:num`; `x2:real`] SJL_EVEN_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime q`; `e1:real`; `e2:real`;
                 `e3:real`; `x1:real`; `x2:real`; `t1:real`;
                 `t2:real`] NF_FULL2_LOCSOLV_SQUARES) THEN
  ASM_SMT_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
    RATIONAL_CLOSED; CGD_LOCAL_UNIT; REAL_ENTIRE; REAL_POW_EQ_0;
      NF_PSQUARE_SQUARES; SJL_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The primes p of D: p is odd, v_p(D) = 1, and translation by (0,0) and     *)
(* (D,0) multiplies a locally solvable pair by (-1,-D) and (D,2).            *)
(* ------------------------------------------------------------------------- *)

let CGD_PFACTS = prove
 (`!D p. squarefree D /\ ODD D /\ prime p /\ p divides D
         ==> ~(D = 0) /\ ~(p = 2) /\ ~(p divides 2) /\ index p D = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2;
    ARITH_RULE `n = 1 <=> 1 <= n /\ ~(2 <= n)`] THEN
  ASM_SMT_TAC[LE_INDEX; PRIME_1; squarefree; DIVIDES_2]);;

let CGD_PVALS = prove
 (`!D p. squarefree D /\ ODD D /\ prime p /\ p divides D
         ==> dedekind_valuation
               (ring_of_integers rational_field,rational_field) I (rat_prime p)
               (&2) = &0 /\
             dedekind_valuation
               (ring_of_integers rational_field,rational_field) I (rat_prime p)
               (&D) = &1`,
  ASM_SMT_TAC[CGD_PFACTS; SJL_VAL; INDEX_ZERO]);;

let CGD_TORSION_CLASSES = prove
 (`!D p x1 x2.
        ~(D = 0) /\ prime p /\
        rational x1 /\ rational x2 /\ ~(x1 = &0) /\ ~(x2 = &0) /\
        nf_full2_locsolv rational_field (rat_prime p) (&0,&D,--(&D))
          (x1,x2)
        ==> nf_full2_locsolv rational_field (rat_prime p) (&0,&D,--(&D))
              (--x1,--(&D * x2)) /\
            nf_full2_locsolv rational_field (rat_prime p) (&0,&D,--(&D))
              (&D * x1,&2 * x2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&D = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&0:real`;
                 `&D:real`; `--(&D):real`; `x1:real`; `x2:real`]
    NF_FULL2_LOCSOLV_TORSION) THEN
  ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
               RATIONAL_CLOSED; SJL_PRIME] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(&D = &0)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `x1 * (&0 - &D) * (&0 - --(&D)) = --x1 * &D pow 2 /\
    x2 * (&0 - &D) = --(&D * x2) * &1 pow 2 /\
    x1 * (&D - &0) = (&D * x1) * &1 pow 2 /\
    x2 * (&D - &0) * (&D - --(&D)) = (&2 * x2) * &D pow 2`
   (fun th -> REWRITE_TAC[th])
  THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&0:real`;
                 `&D:real`; `--(&D):real`; `--x1:real`; `--(&D * x2):real`;
                 `&D:real`; `&1:real`] NF_FULL2_LOCSOLV_SQUARES) THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&0:real`;
                 `&D:real`; `--(&D):real`; `&D * x1:real`; `&2 * x2:real`;
                 `&1:real`; `&D:real`] NF_FULL2_LOCSOLV_SQUARES) THEN
  ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
               RATIONAL_CLOSED; REAL_OF_NUM_EQ; ARITH_EQ; SJL_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The local condition at a prime p of D: after translation by the           *)
(* 2-torsion classes that make both valuations even, both entries are        *)
(* p-adic squares.                                                           *)
(* ------------------------------------------------------------------------- *)

let CGD_LOCAL_MAIN = prove
 (`!D p x1 x2.
        squarefree D /\ ODD D /\ prime p /\ p divides D /\
        rational x1 /\ rational x2 /\ ~(x1 = &0) /\ ~(x2 = &0) /\
        nf_full2_locsolv rational_field (rat_prime p) (&0,&D,--(&D)) (x1,x2)
        ==> nf_psquare rational_field (rat_prime p)
              (x1 *
               (if &2 divides
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) x1
                then &1 else &D) *
               (if &2 divides
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) x2
                then &1 else -- &1)) /\
            nf_psquare rational_field (rat_prime p)
              (x2 *
               (if &2 divides
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) x2
                then &1 else --(&D)) *
               (if &2 divides
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field) I
                     (rat_prime p) x1
                then &1 else &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CGD_PFACTS) THEN
  MP_TAC(SPEC_ALL CGD_PVALS) THEN
  MP_TAC(SPEC `p:num` SJL_VAL) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = dedekind_valuation (ring_of_integers rational_field,rational_field)
          I (rat_prime p)` THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&D = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. rational y1 /\ rational y2 /\ ~(y1 = &0) /\ ~(y2 = &0) /\
            &2 divides (v:real->int) y1 /\ &2 divides v y2 /\
            nf_full2_locsolv rational_field (rat_prime p)
              (&0,&D,--(&D)) (y1,y2)
            ==> nf_psquare rational_field (rat_prime p) y1 /\
                nf_psquare rational_field (rat_prime p) y2`
  (LABEL_TAC "E") THENL
   [ASM_SMT_TAC[CGD_LOCAL_SQUARES; RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. rational y1 /\ rational y2 /\ ~(y1 = &0) /\ ~(y2 = &0) /\
            &2 divides (v:real->int) y2 /\
            nf_full2_locsolv rational_field (rat_prime p)
              (&0,&D,--(&D)) (y1,y2)
            ==> nf_psquare rational_field (rat_prime p)
                  (y1 * (if &2 divides v y1 then &1 else &D)) /\
                nf_psquare rational_field (rat_prime p)
                  (y2 * (if &2 divides v y1 then &1 else &2))`
  (LABEL_TAC "S") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "E" (MP_TAC o SPECL [`&D * y1`; `&2 * y2`]) THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; INT_2_DIVIDES_ADD; SJL_TWO_ODD;
      INT_DIVIDES_0; REAL_OF_NUM_EQ; ARITH_EQ; CGD_TORSION_CLASSES;
      REAL_MUL_SYM];
    ALL_TAC] THEN
  ASM_CASES_TAC `&2 divides (v:real->int) x2` THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_LID] THENL
   [REMOVE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "S" (MP_TAC o SPECL [`--x1:real`; `--(&D * x2)`]) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE; REAL_NEG_EQ_0; INT_2_DIVIDES_ADD;
    SJL_TWO_ODD; CGD_TORSION_CLASSES; REAL_ARITH `!c. --x1 * c = x1 * c * --
    &1:real`; REAL_ARITH `!c. --(d * x2) * c = x2 * --d * c:real`]);;

(* ------------------------------------------------------------------------- *)
(* Legendre bits: for a finite set Q of odd primes, U inside Q, p in Q and   *)
(* a unit c at p, the number c d(U) d(Q)^[p in U] is a p-adic square iff     *)
(* the row of U at p is the bit of c. With c = (-1)^[p in V] and             *)
(* c = (-1)^[p in V] 2^[p in U] these are the two rows of the system.        *)
(* ------------------------------------------------------------------------- *)

let CGD_BIT_EQ = prove
 (`!U (p:num) c u w.
        real_of_int c * &((if p IN U then p else 1) * u) *
        (if p IN U then &(p * w) else &1) =
        real_of_int(c * &(u * (if p IN U then w else 1))) *
        real_of_int(if p IN U then &p else &1) pow 2`,
  ASM_SMT_TAC[int_mul_th; int_of_num_th; REAL_OF_NUM_MUL]);;

let CGD_BIT = prove
 (`!Q U p c.
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q = 2)) /\
        U SUBSET Q /\ p IN Q /\ ~(&p divides c)
        ==> (nf_psquare rational_field (rat_prime p)
               (real_of_int c * &(nproduct U (\q. q)) *
                (if p IN U then &(nproduct Q (\q. q)) else &1)) <=>
             (monsky_row Q U p <=> legbit p c))`,
  ASM_SMT_TAC[FINITE_SUBSET; SJM_NPRODUCT_SPLIT; SJM_ROW_BIT; CGD_BIT_EQ;
    num_divides; PRIME_IMP_NZ; SJM_PSQUARE_UNIT_SQ;
    INT_PRIME_DIVPROD_EQ; INT_PRIME; SJM_LEGBIT_MUL]);;

let CGD_BITS = prove
 (`!Q U V p.
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q = 2)) /\
        U SUBSET Q /\ V SUBSET Q /\ p IN Q
        ==> (nf_psquare rational_field (rat_prime p)
               (&(nproduct U (\q. q)) *
                (if p IN U then &(nproduct Q (\q. q)) else &1) *
                (if p IN V then -- &1 else &1)) <=>
             (monsky_row Q U p <=> legbit p (-- &1) /\ p IN V)) /\
            (nf_psquare rational_field (rat_prime p)
               (&(nproduct V (\q. q)) *
                (if p IN V then --(&(nproduct Q (\q. q))) else &1) *
                (if p IN U then &2 else &1)) <=>
             (monsky_row Q V p <=>
              ~(legbit p (-- &1) /\ p IN V <=> legbit p (&2) /\ p IN U)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `legbit p (-- &2) <=> ~(legbit p (-- &1) <=> legbit p (&2))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SJM_LEGBIT_MUL; INT_DIVIDES_RNEG; num_divides; DIVIDES_ONE;
      DIVIDES_PRIME_PRIME; PRIME_2; PRIME_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`Q:num->bool`; `U:num->bool`; `p:num`;
                  `if (p:num) IN V then -- &1 else &1:int`] CGD_BIT);
    MP_TAC(SPECL [`Q:num->bool`; `V:num->bool`; `p:num`;
                  `(if (p:num) IN V then -- &1 else &1) *
                   (if (p:num) IN U then &2 else &1):int`] CGD_BIT)] THEN
  ASM_SMT_TAC[SJM_LEGBIT_1; INT_DIVIDES_RNEG; num_divides; DIVIDES_ONE;
    DIVIDES_PRIME_PRIME; PRIME_2; PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The rows of the system at a prime p of D, for a locally solvable pair     *)
(* (d(U) r^2, d(V) s^2) with U, V sets of primes of D.                       *)
(* ------------------------------------------------------------------------- *)

let CGD_EVEN_INDEX = prove
 (`!p U. prime p /\ FINITE U /\ (!q. q IN U ==> prime q)
         ==> (&2 divides
              dedekind_valuation
                (ring_of_integers rational_field,rational_field) I
                (rat_prime p) (&(nproduct U (\q. q))) <=>
              ~(p IN U))`,
  ASM_SMT_TAC[SJS_PROD_NZ; SQUAREFREE_NPRODUCT; PRIME_IMP_SQUAREFREE; pairwise;
    DISTINCT_PRIME_COPRIME; SJL_VAL; num_divides; DIVIDES_2;
    SJS_EVEN_INDEX_SQF; SJS_PRIME_DIVIDES_PROD]);;

let CGD_PRIMES = prove
 (`!D. squarefree D /\ ODD D
       ==> FINITE {q | prime q /\ q divides D} /\
           (!q. q IN {q | prime q /\ q divides D} ==> prime q /\ ~(q = 2)) /\
           nproduct {q | prime q /\ q divides D} (\q. q) = D`,
  ASM_SMT_TAC[SQUAREFREE_EXPAND; FINITE_SPECIAL_DIVISORS; DIVIDES_2]);;

let CGD_LOCAL_SYSTEM = prove
 (`!D p U V r s.
        squarefree D /\ ODD D /\ prime p /\ p divides D /\
        U SUBSET {q | prime q /\ q divides D} /\
        V SUBSET {q | prime q /\ q divides D} /\
        rational r /\ ~(r = &0) /\ rational s /\ ~(s = &0) /\
        nf_full2_locsolv rational_field (rat_prime p) (&0,&D,--(&D))
          (&(nproduct U (\q. q)) * r pow 2,&(nproduct V (\q. q)) * s pow 2)
        ==> (monsky_row {q | prime q /\ q divides D} U p <=>
             legbit p (-- &1) /\ p IN V) /\
            (monsky_row {q | prime q /\ q divides D} V p <=>
             ~(legbit p (-- &1) /\ p IN V <=> legbit p (&2) /\ p IN U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `D:num` CGD_PRIMES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Q = {q | prime q /\ q divides D}` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(U:num->bool) /\ FINITE(V:num->bool) /\
    (!q. q IN U ==> prime q) /\ (!q. q IN V ==> prime q) /\ (p:num) IN Q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET];
      ASM_MESON_TAC[FINITE_SUBSET];
      ASM_MESON_TAC[SUBSET];
      ASM_MESON_TAC[SUBSET];
      EXPAND_TAC "Q" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SJS_PROD_NZ) THEN
  MP_TAC(SPEC `V:num->bool` SJS_PROD_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&0:real`; `&D:real`;
                 `--(&D):real`; `&(nproduct U (\q. q)):real`;
                 `&(nproduct V (\q. q)):real`; `r:real`; `s:real`]
    NF_FULL2_LOCSOLV_SQUARES) THEN
  ASM_SMT_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
    RATIONAL_CLOSED; CGD_LOCAL_MAIN; CGD_EVEN_INDEX; CGD_BITS; SJL_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Support: on E_L the valuation of x is even at every prime at which that   *)
(* of L is even; at an odd prime not dividing D both x and x - D have even   *)
(* valuation. So a normalized point has x = d(U) r^2 and x - D = d(V) s^2.   *)
(* ------------------------------------------------------------------------- *)

let CGD_CURVE_EVEN = prove
 (`!q v L X Y.
        prime q /\
        dedekind_valuation (ring_of_integers rational_field,rational_field) I
          (rat_prime q) = v /\
        rational L /\ rational X /\ rational Y /\
        ~(L = &0) /\ ~(X = &0) /\
        Y pow 2 = X pow 3 - L pow 2 * X /\ &2 divides v L
        ==> &2 divides v X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SJF_VAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:real->int)(--L) = v L` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `Y = &0` THENL
   [SUBGOAL_THEN `X = L \/ X = --L` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(X = &0)`; `Y pow 2 = X pow 3 - L pow 2 * X`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(X - L = &0) /\ ~(X + L = &0) /\
                Y pow 2 = X * (X - L) * (X + L)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(Y = &0)`; `Y pow 2 = X pow 3 - L pow 2 * X`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (v:real->int) Y = v X + v(X - L) + v(X + L)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_ENTIRE; RATIONAL_CLOSED];
    ALL_TAC] THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (INT_ARITH `(v:real->int) X < v L \/ v X = v L \/ v L < v X`) THENL
   [SUBGOAL_THEN `(v:real->int)(X - L) = v X /\ v(X + L) = v X`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RATIONAL_CLOSED];
      ALL_TAC];
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `(v:real->int)(X - L) = v L /\ v(X + L) = v L`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_NEG_EQ_0; RATIONAL_CLOSED];
      ALL_TAC]] THEN
  UNDISCH_TAC `&2 * (v:real->int) Y = v X + v(X - L) + v(X + L)` THEN
  ASM_SIMP_TAC[SJF_PARITY]);;

let CGD_UNRAMIFIED = prove
 (`!D p x y.
        ~(D = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides D) /\
        rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - &D pow 2 * x
        ==> &2 divides
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x /\
            &2 divides
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (x - &D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&D:real`; `x:real`; `y:real`] CGD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_PRIME_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `&D:real`; `--(&D):real`;
                 `SOME(x:real,y:real)`; `rat_prime p`]
    NF_EC_FULL2_DESCENT_UNRAMIFIED) THEN
  ASM_SIMP_TAC[CGD_DESCENT; CGD_FULL2; CGD_CURVE;
               NUMBER_FIELD_RATIONAL_FIELD;
               RING_OF_INTEGERS_RATIONAL_FIELD; INTEGER_CLOSED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_ARITH `(&0 = d <=> d = &0) /\ (&0 = --d <=> d = &0) /\
                              (d = --d <=> d = &0)`; REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[nf_full2_bad; IN_ELIM_THM; RATIONAL_FIELD_OPS;
              RATIONAL_FIELD_CLAUSES] THEN
  SUBGOAL_THEN
   `&2 * (&0 - &D) * (&0 - --(&D)) * (&D - --(&D)) =
    real_of_int(--(&4 * &D pow 3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_neg_th; int_mul_th; int_pow_th; int_of_num_th] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_DIVIDES_RNEG; INT_OF_NUM_POW; INT_OF_NUM_MUL;
                  GSYM num_divides] THEN
  SUBST1_TAC(ARITH_RULE `4 = 2 EXP 2`) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
               PRIME_2]);;

let CGD_POSITIVE_REP = prove
 (`!n x. rational x /\ &0 < x /\
         (!p. prime p /\ ~(p divides n)
              ==> &2 divides
                  dedekind_valuation
                    (ring_of_integers rational_field,rational_field) I
                    (rat_prime p) x)
         ==> ?U r. U SUBSET {p | prime p /\ p divides n} /\
                   rational r /\ ~(r = &0) /\
                   x = &(nproduct U (\p. p)) * r pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` SJQ_SQUAREFREE_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `m = num_of_int(abs d)` THEN
  SUBGOAL_THEN `d:int = &m` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_MUL_LNEG];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`{p | prime p /\ p divides m}`; `r:real`] THEN
  ASM_SMT_TAC[SQUAREFREE_EXPAND; SJQ_VAL_SQUAREFREE_ODD]);;

let CGD_SUPPORT = prove
 (`!D x y.
        squarefree D /\ ODD D /\ rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - &D pow 2 * x /\ &D < x /\
        &2 divides
        dedekind_valuation (ring_of_integers rational_field,rational_field)
          I (rat_prime 2) (x - &D)
        ==> ?U V r s.
              U SUBSET {p | prime p /\ p divides D} /\
              V SUBSET {p | prime p /\ p divides D} /\
              rational r /\ ~(r = &0) /\ rational s /\ ~(s = &0) /\
              x = &(nproduct U (\p. p)) * r pow 2 /\
              x - &D = &(nproduct V (\p. p)) * s pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPECL [`&D:real`; `x:real`; `y:real`] CGD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides D)
        ==> &2 divides
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x /\
            &2 divides
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) (x - &D)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `p = 2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CGD_CURVE_EVEN THEN
      MAP_EVERY EXISTS_TAC [`2`; `&D:real`; `y:real`] THEN
      ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[SJL_VAL; INDEX_ZERO; INT_DIVIDES_0];
      ASM_SIMP_TAC[CGD_UNRAMIFIED]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:num`; `x - &D:real`] CGD_POSITIVE_REP) THEN
  MP_TAC(SPECL [`D:num`; `x:real`] CGD_POSITIVE_REP) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_SUB_LT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `&D:real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:num->bool` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `s:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`U:num->bool`; `V:num->bool`; `r:real`; `s:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The 2-descent lemma: every rational point with y <> 0 has a translate by  *)
(* a point of order dividing 2 whose Kummer pair (x, x - D) is               *)
(* (d(U), d(V)) modulo squares for a solution (U,V) of the system.           *)
(* ------------------------------------------------------------------------- *)

let CONG_DESCENT_MONSKY = prove
 (`!D (x:real) (y:real).
        squarefree D /\ ODD D /\
        rational x /\ rational y /\ ~(y = &0) /\
        y pow 2 = x pow 3 - &D pow 2 * x
        ==> ?t (x':real) (y':real) U V (r:real) (s:real).
              ec_curve (rational_field,&0,&0,&0,--(&D pow 2),&0) t /\
              ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0) t t = NONE /\
              ec_add (rational_field,&0,&0,&0,--(&D pow 2),&0)
                     (SOME(x,y)) t = SOME(x',y') /\
              rational x' /\ rational y' /\ ~(y' = &0) /\
              y' pow 2 = x' pow 3 - &D pow 2 * x' /\
              monsky_cong {p | prime p /\ p divides D} U V /\
              rational r /\ ~(r = &0) /\ rational s /\ ~(s = &0) /\
              x' = &(nproduct U (\p. p)) * r pow 2 /\
              x' - &D = &(nproduct V (\p. p)) * s pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPEC_ALL CGD_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(real#real)option` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x':real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y':real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`D:num`; `x':real`; `y':real`] CGD_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `V:num->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[monsky_cong; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CGD_LOCAL_SYSTEM THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `s:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime p`; `&0:real`; `&D:real`;
                 `--(&D):real`; `SOME(x':real,y':real)`]
    NF_EC_FULL2_DESCENT_LOCSOLV) THEN
  ASM_SMT_TAC[CGD_FULL2; CGD_CURVE; CGD_DESCENT; CGD_HYPS; RATIONAL_NUM;
    SJL_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* A point outside 2 E(Q) + E(Q)_tors, for any elliptic curve over Q with a  *)
(* point of infinite order: a point of infinite order of least canonical     *)
(* height is not a double plus a torsion point, since the canonical height   *)
(* of 2 Q + T is 4 times that of Q.                                          *)
(* ------------------------------------------------------------------------- *)

let CGD_INFINITE_ORDER_NOT_DOUBLE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\
        ~(ec_disc (rational_field,a1,a2,a3,a4,a6) = &0) /\
        (?p. ec_curve (rational_field,a1,a2,a3,a4,a6) p /\
             !n. ~(n = 0)
                 ==> ~(group_pow (ec_group (rational_field,a1,a2,a3,a4,a6))
                                 p n = NONE))
        ==> ?p. ec_curve (rational_field,a1,a2,a3,a4,a6) p /\
                (!n. ~(n = 0)
                     ==> ~(group_pow
                             (ec_group (rational_field,a1,a2,a3,a4,a6))
                             p n = NONE)) /\
                !q t n. ec_curve (rational_field,a1,a2,a3,a4,a6) q /\
                        ec_curve (rational_field,a1,a2,a3,a4,a6) t /\
                        ~(n = 0) /\
                        group_pow (ec_group (rational_field,a1,a2,a3,a4,a6))
                                  t n = NONE
                        ==> ~(p = ec_add (rational_field,a1,a2,a3,a4,a6)
                                    (ec_add (rational_field,a1,a2,a3,a4,a6)
                                            q q) t)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(real#real)option` MP_TAC) THEN
  MP_TAC(SPEC_ALL EC_CANHEIGHT_FINITE) THEN
  MP_TAC(SPEC_ALL EC_CANHEIGHT_ADD_TORSION) THEN
  MP_TAC(SPEC_ALL EC_CANHEIGHT_DOUBLE) THEN
  MP_TAC(SPEC_ALL EC_CANHEIGHT_POS) THEN
  MP_TAC(SPEC_ALL EC_CANHEIGHT_EQ_0) THEN
  MP_TAC(SPEC_ALL EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `E = (rational_field,a1:real,a2:real,a3:real,a4:real,a6:real)` THEN
  STRIP_TAC THEN
  DISCH_THEN(LABEL_TAC "zero") THEN
  DISCH_THEN(LABEL_TAC "pos") THEN DISCH_THEN(LABEL_TAC "dbl") THEN
  DISCH_THEN(LABEL_TAC "tor") THEN
  DISCH_THEN(MP_TAC o SPEC `ec_canheight E p0`) THEN DISCH_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_canheight E p0 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_canheight (E:real ring#real#real#real#real#real)`;
    `{p | p IN {p | ec_curve E p /\
                    ec_canheight E p <= ec_canheight E p0} /\
          ~(ec_canheight E p = &0)}`]
   FINITE_REAL_MIN_EXISTS) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `p0:(real#real)option` THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[GROUP_MUL; IN]);;

(* ------------------------------------------------------------------------- *)
(* On E_d the torsion points are O and the points with y = 0. So if E_d has  *)
(* a point with y <> 0, it has one that is not a double plus a point of      *)
(* order dividing 2.                                                         *)
(* ------------------------------------------------------------------------- *)

let CGD_TORSION = prove
 (`!d p. rational d /\ ~(d = &0) /\
         ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) p
         ==> ((?n. ~(n = 0) /\
                   group_pow
                     (ec_group (rational_field,&0,&0,&0,--(d pow 2),&0))
                     p n = NONE) <=>
              p = NONE \/ ?x. p = SOME(x,&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  MP_TAC(SPEC `d:real` SJ1_TORSION_2X2_SET) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(real#real)option` o
             REWRITE_RULE[EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`p:(real#real)option`,`p:(real#real)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; CGD_CURVE; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[MESON[] `(?x':real. x = x' /\ y = &0) <=> y = &0`] THEN
  UNDISCH_TAC `y pow 2 = x pow 3 - d pow 2 * x` THEN
  CONV_TAC REAL_RING);;

let CGD_MINIMAL_POINT = prove
 (`!d. rational d /\ ~(d = &0) /\
       (?x y. rational x /\ rational y /\ ~(y = &0) /\
              y pow 2 = x pow 3 - d pow 2 * x)
       ==> ?x y. rational x /\ rational y /\ ~(y = &0) /\
                 y pow 2 = x pow 3 - d pow 2 * x /\
                 !q t. ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) q /\
                       ec_curve (rational_field,&0,&0,&0,--(d pow 2),&0) t /\
                       ec_add (rational_field,&0,&0,&0,--(d pow 2),&0) t t =
                       NONE
                       ==> ~(SOME(x,y) =
                             ec_add (rational_field,&0,&0,&0,--(d pow 2),&0)
                               (ec_add (rational_field,&0,&0,&0,
                                        --(d pow 2),&0) q q) t)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `x0:real` (X_CHOOSE_THEN `y0:real`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(d pow 2)`; `&0`]
    CGD_INFINITE_ORDER_NOT_DOUBLE) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; SRM_DISC_J1728; REAL_ENTIRE; REAL_POW_EQ_0;
               REAL_NEG_EQ_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[MESON[]
   `(!n. ~(n = 0) ==> ~(P n)) <=> ~(?n:num. ~(n = 0) /\ P n)`] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `SOME(x0:real,y0:real)` THEN
    ASM_SMT_TAC[CGD_TORSION; CGD_CURVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(real#real)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC))) THEN
  ASM_SIMP_TAC[CGD_TORSION] THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`p:(real#real)option`,`p:(real#real)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; CGD_CURVE; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  ASM_SMT_TAC[GROUP_POW_2; IN; CGD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* If D is a congruent number and every nonzero solution (U,V) of the        *)
(* system has d(U) = j, then E_D has a rational point with x in j Q*^2 and   *)
(* y <> 0: the pair of a point outside 2 E_D(Q) + E_D[2] is not trivial,     *)
(* since a point with a trivial pair is a double.                            *)
(* ------------------------------------------------------------------------- *)

let CONG_POINT_IN_CLASS = prove
 (`!D j.
        squarefree D /\ ODD D /\ congruent_number(&D) /\
        (!U V. monsky_cong {p | prime p /\ p divides D} U V /\
               ~(U = {} /\ V = {})
               ==> nproduct U (\p. p) = j)
        ==> ?(x:real) (y:real) (r:real).
              rational x /\ rational y /\ rational r /\
              y pow 2 = x pow 3 - &D pow 2 * x /\ ~(y = &0) /\
              x = &j * r pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(SPEC `&D:real` CGD_MINIMAL_POINT) THEN
  REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[CONGRUENT_NUMBER_CURVE; CGD_CURVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL CONG_DESCENT_MONSKY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real#real)option` (X_CHOOSE_THEN `x':real`
   (X_CHOOSE_THEN `y':real` (X_CHOOSE_THEN `U:num->bool`
     (X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `r:real`
       (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC))))))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
   (fun th -> is_eq(concl th) && lhand(concl th) = `x' - &D`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check
   (fun th -> is_eq(concl th) && lhand(concl th) = `x':real`)) THEN
  MAP_EVERY EXISTS_TAC [`x':real`; `y':real`; `r:real`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `U:num->bool = {} /\ V:num->bool = {}` THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NPRODUCT_CLAUSES; REAL_MUL_LID]) THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  MP_TAC(SPECL [`&D:real`; `x':real`; `y':real`] CGD_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `&D:real` CGD_HYPS) THEN
  MP_TAC(SPEC `&D:real` CGD_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `&0:real`; `&D:real`; `--(&D):real`;
                 `SOME(x':real,y':real)`] EC_FULL2_DESCENT_KERNEL) THEN
  ASM_SIMP_TAC[CGD_FULL2; CGD_CURVE; CGD_DESCENT; NOT_IMP] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> ~(a <=> b)`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`r:real`; `s:real`] THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(real#real)option` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:(real#real)option`; `t:(real#real)option`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              lhand(concl th) = `SOME(x':real,y':real)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (let tm = `SOME(x':real,y':real)` in fun th -> is_eq(concl th) &&
              rand(concl th) = tm)) THEN
  MP_TAC(ISPECL
   [`ec_group (rational_field,&0,&0,&0,--(&D pow 2),&0)`;
    `SOME(x:real,y:real)`; `t:(real#real)option`]
    CGD_GROUP_TRANSLATE) THEN
  ASM_SMT_TAC[IN; CGD_CURVE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_congmonsky_iface;;
type_invention_error := ellport_congmonsky_tie;;
