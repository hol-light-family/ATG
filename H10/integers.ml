(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the integer behind a point.               *)
(*                                                                           *)
(* The integer n is represented by the point h10_pt n of the curve           *)
(* E: y^2 = x^3 - d^2 x over F = Q(sqrt 2) (H10/defs.ml). This file shows    *)
(* that the relation h10_int m1 N3 b n between a rational number b and an    *)
(* index n holds exactly when b = n, after M. Bhargava and A. Burungale,     *)
(* "Hilbert's tenth problem over number fields" (arXiv 2612.08971),          *)
(* Proposition 4.2, here at the prime 3, which is inert in F.                *)
(*                                                                           *)
(* The relation says: for some m >= max(m1,|n|) the test relation holds at   *)
(* the pair (O, h10_pt m) with the list [b], and with V = h10_pt(3^m N3)     *)
(* and U = h10_pt(n 3^m N3) = [n]V one has t(U) - b t(V) = t(V)^2 Y for a Y  *)
(* in F with both coordinates integral at 3. Here t = x / y is the           *)
(* parameter at the origin, and N3 is such that W = h10_pt N3 reduces to O   *)
(* modulo 3.                                                                 *)
(*                                                                           *)
(* - Two lemmas about a point Q in the kernel of reduction of                *)
(*   y^2 = x^3 + a x^2 + b x + c over a number field, at any prime P where   *)
(*   a, b, c are integral: t([n]Q) - n t(Q) = t(Q)^2 y with y integral at P  *)
(*   (NF_EC_TCOORD_ZPOW_QUOTIENT); and if t([n]Q) - x t(Q) = t(Q)^2 y with   *)
(*   y integral at P, then x = n or v_P(x - n) >= v_P(t(Q))                  *)
(*   (NF_EC_TCOORD_ZPOW_MULTIPLIER).                                         *)
(*                                                                           *)
(* - The prime: sqrt2_p3 = 3 Z[sqrt 2] is a prime ideal, since 2 is not a    *)
(*   square modulo 3 (SQRT2_P3_PRIME), with residue characteristic 3 and     *)
(*   ramification index 1 (SQRT2_P3). An element x + y sqrt 2 is integral    *)
(*   at it exactly when x and y are integral at 3 (SQRT2_P3_PINT), and its   *)
(*   valuation restricts to the 3-adic valuation of Q                        *)
(*   (SQRT2_P3_VALUATION_RATIONAL). E has good reduction there               *)
(*   (H10Q_GOOD_REDUCTION_P3), and the number of points of the reduced       *)
(*   curve is an N3 as above (H10_N3_REDCARD, H10_N3_EXISTS).                *)
(*                                                                           *)
(* - Soundness (H10_INT_SOUND): for every m1 beyond a bound,                 *)
(*   h10_int m1 N3 b n implies b = n. The point V has v(t(V)) >= m + 1       *)
(*   (H10_INT_LEVEL), so b = n or v_3(b - n) >= m + 1 (H10_INT_LOCAL), and   *)
(*   then the height of b - n is at least 3^(m+1). But the test relation     *)
(*   bounds the height of b by 2 C^2 m^2, for a constant C with              *)
(*   h10_height_bound C (H10_HEIGHT_BOUND of H10/squaring.ml), hence that    *)
(*   of b - n by (1 + m) 2 C^2 m^2, which is smaller for large m             *)
(*   (H10_INT_BOUND).                                                        *)
(*                                                                           *)
(* - Completeness (H10_INT_COMPLETE): h10_int m1 N3 n n holds for every      *)
(*   integer n: the test relation holds at (O, h10_pt m) for the multiples   *)
(*   m of a suitable number, and the quotient Y is integral                  *)
(*   (H10_INT_QUOTIENT).                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

(* The formal group at a prime of a number field, the field Q(sqrt 2) and    *)
(* its primes above odd rational primes, integrality at a rational prime,    *)
(* heights of rationals; then the model, the bound for the heights in the    *)
(* test relation, and the completeness of the test relation.                 *)

(* The proof of the abc conjecture, which H10/squaring.ml needs for the      *)
(* height bound, is loaded first, as in H10/hilbert_tenth_over_q.ml: its     *)
(* files load the complex library whole (Multivariate/make_complex.ml),      *)
(* which cannot be read after its parts, and they leave type_invention_error *)
(* on; the files of this directory are read in the state in which HOL Light  *)
(* starts.                                                                   *)

needs "ABC/abc_app_odd_radical.ml";;
type_invention_error := false;;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/h10nonstd.ml";;
needs "Elliptic/nagell.ml";;
needs "H10/contact.ml";;
needs "H10/defs.ml";;
needs "H10/model.ml";;
needs "H10/squaring.ml";;
needs "H10/complete.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Integer multiples in the kernel of reduction, to second order. For a      *)
(* point Q of E_1 other than O, of level mu = v(t(Q)), the tree has          *)
(* t([n]Q) - n t(Q) in P^(3 mu) (SVI_FILT_ZPOW). So the quotient by t(Q)^2   *)
(* is in P^mu; and a multiplier x with t([n]Q) - x t(Q) in t(Q)^2 O_P        *)
(* satisfies (x - n) t(Q) in P^(2 mu).                                       *)
(* ------------------------------------------------------------------------- *)

let NF_EC_TCOORD_ZPOW_QUOTIENT = prove
 (`!k:A ring P a b c Q (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q
        ==> ?y. nf_pint k P y /\
                ring_sub k
                  (nf_ec_tcoord k
                    (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
                  (ring_mul k (ring_of_int k n) (nf_ec_tcoord k Q)) =
                ring_mul k (ring_pow k (nf_ec_tcoord k Q) 2) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `Q:(A#A)option = NONE` THENL
   [ASM_SMT_TAC[EC_GROUP; RING_0; GROUP_ZPOW_ID; nf_ec_tcoord; nf_pint;
      RING_MUL_RZERO; RING_OF_INT; RING_POW; RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SVI_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n:int`] SVI_FILT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `U = group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (Q:(A#A)option) n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k (Q:(A#A)option) IN ring_carrier k /\
    nf_ec_tcoord k (U:(A#A)option) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[NFF_TCOORD_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `t = nf_ec_tcoord k (Q:(A#A)option)` THEN
  ABBREV_TAC
   `D = ring_sub k (nf_ec_tcoord k (U:(A#A)option))
                   (ring_mul k (ring_of_int k n) t)` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k t 2 IN ring_carrier k /\ ~(ring_pow k t 2 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div k D (ring_pow k t 2):A` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `mu:num` THEN REWRITE_TAC[LE_0] THEN
    MATCH_MP_TAC SVI_PMULT_DIV THEN EXISTS_TAC `2 * mu` THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION_POW];
    UNDISCH_TAC `~(ring_pow k t 2 = ring_0 k:A)` THEN
    UNDISCH_TAC `ring_pow k t 2 IN ring_carrier (k:A ring)` THEN
    SPEC_TAC(`ring_pow k t 2:A`,`w:A`) THEN
    UNDISCH_TAC `(D:A) IN ring_carrier k` THEN
    UNDISCH_TAC `field(k:A ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN FIELD_TAC]);;

let NF_EC_TCOORD_ZPOW_MULTIPLIER = prove
 (`!k:A ring P a b c Q (n:int) x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE) /\
        x IN ring_carrier k /\ nf_pint k P y /\
        ring_sub k
          (nf_ec_tcoord k
            (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
          (ring_mul k x (nf_ec_tcoord k Q)) =
        ring_mul k (ring_pow k (nf_ec_tcoord k Q) 2) y
        ==> x = ring_of_int k n \/
            dedekind_valuation (ring_of_integers k,k) I P
              (nf_ec_tcoord k Q) <=
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_sub k x (ring_of_int k n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL SVI_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `n:int`] SVI_FILT_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_sub k
     (nf_ec_tcoord k
       (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
     (ring_mul k x (nf_ec_tcoord k Q)) =
    ring_mul k (ring_pow k (nf_ec_tcoord k (Q:(A#A)option)) 2) (y:A)` THEN
  ABBREV_TAC
   `U = group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
                   (Q:(A#A)option) n` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k (Q:(A#A)option) IN ring_carrier k /\
    nf_ec_tcoord k (U:(A#A)option) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[NFF_TCOORD_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o check
   ((=) `y:A` o rand o concl)) THEN
  ASM_CASES_TAC `x:A = ring_of_int k n` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * mu)
      (ring_mul k (ring_sub k x (ring_of_int k n))
                  (nf_ec_tcoord k (Q:(A#A)option)))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_sub k x (ring_of_int k n))
                 (nf_ec_tcoord k (Q:(A#A)option)) =
      ring_sub k
       (ring_sub k (nf_ec_tcoord k (U:(A#A)option))
                   (ring_mul k (ring_of_int k n) (nf_ec_tcoord k Q)))
       (ring_mul k (ring_pow k (nf_ec_tcoord k Q) 2) y)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) =
        `ring_mul k (ring_pow k (nf_ec_tcoord k (Q:(A#A)option)) 2)
                    (y:A)`)) THEN
      MP_TAC(ISPECL [`k:A ring`; `n:int`] RING_OF_INT) THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      UNDISCH_TAC `nf_ec_tcoord k (Q:(A#A)option) IN ring_carrier k` THEN
      UNDISCH_TAC `nf_ec_tcoord k (U:(A#A)option) IN ring_carrier k` THEN
      SPEC_TAC(`nf_ec_tcoord k (U:(A#A)option)`,`u:A`) THEN
      SPEC_TAC(`nf_ec_tcoord k (Q:(A#A)option)`,`t:A`) THEN
      SPEC_TAC(`ring_of_int k n:A`,`z:A`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NF_PMULT_SUB THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NF_PMULT_MONO THEN ASM_SMT_TAC[];
      SUBST1_TAC(ARITH_RULE `2 * mu = 2 * mu + 0`) THEN
      ASM_SMT_TAC[NF_PMULT_MUL; NF_PMULT_0; NF_PMULT_POW; SVA_FILT_TCOORD]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUB; RING_OF_INT; RING_SUB_EQ_0; NF_PMULT_VALUATION;
    RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    NUMBER_FIELD_VALUATION_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The prime 3 of Z[sqrt 2]. The norm x^2 - 2 y^2 of x + y sqrt 2 is         *)
(* divisible by 3 only if x and y are, because 2 is not a square modulo 3.   *)
(* ------------------------------------------------------------------------- *)

let H10I_MOD3 = prove
 (`!(m:int) (n:int).
        &3 divides (m pow 2 - &2 * n pow 2)
        ==> &3 divides m /\ &3 divides n`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x y:int. (x pow 2 - &2 * y pow 2) rem &3 = &0 /\
              (&0 <= x /\ x < &3) /\ (&0 <= y /\ y < &3)
              ==> x = &0 /\ y = &0`
   (MP_TAC o SPECL [`(m:int) rem &3`; `(n:int) rem &3`])
  THENL
   [REWRITE_TAC[INT_ARITH
     `!y:int. &0 <= y /\ y < &3 <=> y = &0 \/ y = &1 \/ y = &2`] THEN
    ASM_SMT_TAC[];
    SIMP_TAC[GSYM INT_REM_EQ_0; INT_REM_POS; INT_LT_REM;
      INT_ARITH `~(&3:int = &0)`; INT_ARITH `&0:int < &3`] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]]);;

let sqrt2_p3 = new_definition
 `sqrt2_p3 = ideal_generated (ring_of_integers sqrt2_field) {(&3,&0)}`;;

let SQRT2_P3_PRIME = prove
 (`prime_ideal (ring_of_integers sqrt2_field) sqrt2_p3 /\
   ring_of_num sqrt2_field 3 IN sqrt2_p3`,
  REWRITE_TAC[sqrt2_p3] THEN
  SUBGOAL_THEN `(&3,&0):real#real = ring_of_num sqrt2_field 3` SUBST1_TAC
  THENL [REWRITE_TAC[SQRT2_FIELD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[IN_IDEAL_GENERATED_SELF; NFV_INTEGERS] THEN
  MP_TAC(ISPECL [`sqrt2_field`; `(&0,&1):real#real`; `&2:int`; `3`]
    QUADRATIC_FIELD_ODD_PRIME) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD];
      ASM_SMT_TAC[sqrt2_field; SQO_EXTENSION_DEGREE; RATIONAL_NUM;
        QUADRATIC_RATIONAL_NONSQUARE; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
        SQUAREFREE_EXAMPLES; int_of_num_th];
      REWRITE_TAC[SQRT2_FIELD_CLAUSES; RATIONAL_NUM];
      SIMP_TAC[SQRT2_FIELD_CLAUSES; RING_POW_2; RATIONAL_NUM; int_of_num_th;
        PAIR_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; SQUAREFREE_EXAMPLES];
      CONV_TAC INT_REDUCE_CONV;
      CONV_TAC PRIME_CONV;
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`y:int`; `&1:int`] H10I_MOD3) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV]);;

let SQRT2_P3 = prove
 (`~(sqrt2_p3 = {ring_0 sqrt2_field}) /\
   ring_char(nf_residue_field sqrt2_field sqrt2_p3) = 3 /\
   ramification_index (integer_ring,ring_of_integers sqrt2_field)
     (ring_of_int sqrt2_field) sqrt2_p3 = 1 /\
   dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I sqrt2_p3
     (ring_of_num sqrt2_field 3) = &1`,
  MATCH_MP_TAC SIM_PRIME_ABOVE THEN
  REWRITE_TAC[SQRT2_P3_PRIME; ARITH_EQ] THEN CONV_TAC PRIME_CONV);;

let SQRT2_P3_IN = prove
 (`(!z. z IN sqrt2_p3 ==> z IN ring_carrier(ring_of_integers sqrt2_field)) /\
   (!m n. (real_of_int m,real_of_int n) IN sqrt2_p3 <=>
          &3 divides m /\ &3 divides n)`,
  CONJ_TAC THENL
   [REWRITE_TAC[sqrt2_p3; GSYM SUBSET; IDEAL_GENERATED_SUBSET]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN SIMP_TAC[sqrt2_p3; IN_IDEAL_GENERATED_SING_EQ;
    SWP_INTEGERS_PAIR; INTEGER_CLOSED; ring_divides; RING_OF_INTEGERS;
    EXISTS_PAIR_THM; INTEGER_REAL_OF_INT; SQRT2_FIELD_CLAUSES; PAIR_EQ;
    INTEGER_AS_REAL_OF_INT; int_divides] THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:int` SUBST1_TAC)
                               (X_CHOOSE_THEN `b:int` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`real_of_int a`; `real_of_int b`] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    CONJ_TAC THENL [MESON_TAC[]; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality at the prime in rational coordinates. If x + y sqrt 2 is      *)
(* integral there, it is a / b with a, b in Z[sqrt 2] and b outside the      *)
(* prime; multiplying by the conjugate of b gives x and y the denominator    *)
(* N(b), which 3 does not divide. The converse holds at every prime above    *)
(* an odd rational prime.                                                    *)
(* ------------------------------------------------------------------------- *)

let SQRT2_P3_PINT = prove
 (`!y1 y2. nf_pint sqrt2_field sqrt2_p3 (y1,y2) <=>
           rat_pint 3 y1 /\ rat_pint 3 y2`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`sqrt2_field`; `sqrt2_p3`; `(y1,y2):real#real`]
      NF_PINT_REPRESENTATION) THEN
    ASM_REWRITE_TAC[SQRT2_FIELD_NUMBER_FIELD; SQRT2_P3_PRIME; SQRT2_P3;
      EXISTS_PAIR_THM; SWP_INTEGERS_PAIR; SQRT2_FIELD_CLAUSES; PAIR_EQ;
      INTEGER_AS_REAL_OF_INT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:real`; `a2:real`; `b1:real`; `b2:real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A1:int`) (X_CHOOSE_TAC `A2:int`))
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `B1:int`) (X_CHOOSE_TAC `B2:int`))
        MP_TAC)) THEN
    ASM_REWRITE_TAC[SQRT2_P3_IN] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
    SUBGOAL_THEN `~(&3 divides ((B1:int) pow 2 - &2 * B2 pow 2))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[H10I_MOD3]; ALL_TAC] THEN
    SUBGOAL_THEN `~(real_of_int(B1 pow 2 - &2 * B2 pow 2) = &0)`
     (LABEL_TAC "nz")
    THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_MESON_TAC[INT_DIVIDES_0];
      ALL_TAC] THEN
    REWRITE_TAC[rat_pint] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`(A1:int) * B1 - &2 * A2 * B2`;
        `(B1:int) pow 2 - &2 * B2 pow 2`];
      MAP_EVERY EXISTS_TAC
       [`(A2:int) * B1 - A1 * B2`;
        `(B1:int) pow 2 - &2 * B2 pow 2`]] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "e1" MP_TAC THEN REMOVE_THEN "e2" MP_TAC THEN
    REMOVE_THEN "nz" MP_TAC THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN
    SUBGOAL_THEN `rational y1 /\ rational y2` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[nf_pint; SQRT2_FIELD_CLAUSES] THEN
    ASM_CASES_TAC `(y1,y2) = ((&0,&0):real#real)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SIB_PVAL_PAIR THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[SQRT2_P3_PRIME; ARITH_EQ; SQRT2_FIELD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`rat_pint 3 y1`; `rat_pint 3 y2`] THEN
    SIMP_TAC[RAT_PINT_NF; PRIME_CONV `prime 3`; nf_pint;
      RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC TAUT]);;

let SQRT2_P3_VALUATION_RATIONAL = prove
 (`!x. rational x /\ ~(x = &0)
       ==> dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field) I
             sqrt2_p3 (x,&0) =
           dedekind_valuation
             (ring_of_integers rational_field,rational_field) I
             (rat_prime 3) x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIB_PVAL_RAT THEN
  ASM_REWRITE_TAC[SQRT2_P3_PRIME; ARITH_EQ] THEN CONV_TAC PRIME_CONV);;

(* ------------------------------------------------------------------------- *)
(* The curve at this prime: integral coefficients and a discriminant that    *)
(* is a unit (its norm is 2^12 7^6).                                         *)
(* ------------------------------------------------------------------------- *)

let H10Q_GOOD_REDUCTION_P3 = prove
 (`nf_pint sqrt2_field sqrt2_p3 (&0,&0) /\
   nf_pint sqrt2_field sqrt2_p3 (-- &11243,&7950) /\
   ~(ec_disc h10q_curve = ring_0 sqrt2_field) /\
   ~nf_pmult sqrt2_field sqrt2_p3 1 (ec_disc h10q_curve)`,
  ASM_SMT_TAC[h10q_curve; SWG_DISC_NONZERO; SWG_PINT; SWG_DISC_UNIT;
    SQRT2_P3_PRIME; SQRT2_P3]);;

(* ------------------------------------------------------------------------- *)
(* The points of the model at the prime. The facts about n |-> h10_pt n      *)
(* that are used: it is injective with h10_pt 0 = O, its values lie on the   *)
(* curve, and [k](h10_pt n) = h10_pt(k n).                                   *)
(* ------------------------------------------------------------------------- *)

let H10I_PT = prove
 (`h10_pt(&0) = NONE /\
   (!m n. h10_pt m = h10_pt n ==> m = n) /\
   (!n. ec_curve h10q_curve (h10_pt n)) /\
   (!n k. group_zpow (ec_group h10q_curve) (h10_pt n) k = h10_pt(k * n))`,
  REWRITE_TAC[H10_PT_CLAUSES]);;

(* A theorem about a curve y^2 = x^3 + a x^2 + b x + c over a number field   *)
(* k at a prime P, quantified over k, P, the terms pre, a, b, c in this      *)
(* order, specialized to Q(sqrt 2), the prime above 3 and the curve E, with  *)
(* the hypotheses on the field, the prime and the coefficients discharged.   *)

let H10I_AT_P3 =
  let ths = map (REWRITE_RULE[SWG_RING_0])
                [SQRT2_P3; H10Q_GOOD_REDUCTION_P3] in
  fun pre th ->
    REWRITE_RULE (SQRT2_FIELD_NUMBER_FIELD :: SQRT2_P3_PRIME :: ths)
     (REWRITE_RULE[SWG_RING_0; GSYM h10q_curve]
       (ISPECL ([`sqrt2_field`; `sqrt2_p3`] @ pre @
                [`(&0,&0):real#real`; `(-- &11243,&7950):real#real`;
                 `(&0,&0):real#real`]) th));;

(* Every multiple of a point by the order of the reduced curve reduces to    *)
(* O.                                                                        *)

let H10_N3_REDCARD = prove
 (`0 < h10q_redcard sqrt2_p3 (-- &11243,&7950) /\
   nf_ec_filt sqrt2_field sqrt2_p3 1
     (h10_pt(&(h10q_redcard sqrt2_p3 (-- &11243,&7950))))`,
  REWRITE_TAC[LT_NZ; REWRITE_RULE[GSYM h10q_redcard]
                      (H10I_AT_P3 [] SVT_RESIDUE_GROUP)] THEN
  MP_TAC(SPECL [`h10_pt(&1)`;
                `&(h10q_redcard sqrt2_p3 (-- &11243,&7950)):int`]
   (REWRITE_RULE[GSYM h10q_redcard] (H10I_AT_P3 [] SVT_FILT_MULTIPLE))) THEN
  REWRITE_TAC[H10I_PT; INT_DIVIDES_REFL; INT_MUL_RID]);;

let H10_N3_EXISTS = prove
 (`?N3. 0 < N3 /\ nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3))`,
  MESON_TAC[H10_N3_REDCARD]);;

(* Each multiplication by 3 raises the level by one: V = [3^m]W has          *)
(* v(t(V)) = m + v(t(W)).                                                    *)

let H10_INT_LEVEL = prove
 (`!N3 m. 0 < N3 /\ nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3))
          ==> nf_ec_filt sqrt2_field sqrt2_p3 1
                (h10_pt(&(3 EXP m * N3))) /\
              ~(h10_pt(&(3 EXP m * N3)) = NONE) /\
              &(m + 1) <=
              dedekind_valuation (ring_of_integers sqrt2_field,sqrt2_field)
                I sqrt2_p3
                (nf_ec_tcoord sqrt2_field (h10_pt(&(3 EXP m * N3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `h10_pt(&N3)`]
   (H10I_AT_P3 [] SVI_TCOORD_PPOW)) THEN
  MP_TAC(SPEC `h10_pt(&N3)` (H10I_AT_P3 [] SVI_EXACT_LEVEL)) THEN
  ASM_SMT_TAC[H10I_PT; GROUP_ZPOW_POW; INT_OF_NUM_MUL]);;

(* The congruence of h10_int determines b modulo 3^(m+1).                    *)

let H10_INT_LOCAL = prove
 (`!N3 m b n y1 y2.
        0 < N3 /\ nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3)) /\
        rational b /\ rat_pint 3 y1 /\ rat_pint 3 y2 /\
        ring_sub sqrt2_field
          (nf_ec_tcoord sqrt2_field (h10_pt(n * &(3 EXP m * N3))))
          (ring_mul sqrt2_field (b,&0)
             (nf_ec_tcoord sqrt2_field (h10_pt(&(3 EXP m * N3))))) =
        ring_mul sqrt2_field
          (ring_pow sqrt2_field
             (nf_ec_tcoord sqrt2_field (h10_pt(&(3 EXP m * N3)))) 2)
          (y1,y2)
        ==> b = real_of_int n \/
            &(m + 1) <=
            dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime 3) (b - real_of_int n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h10_pt(&(3 EXP m * N3))`; `n:int`; `(b,&0):real#real`;
                `(y1,y2):real#real`]
   (H10I_AT_P3 [] NF_EC_TCOORD_ZPOW_MULTIPLIER)) THEN
  ASM_SIMP_TAC[H10I_PT; SQRT2_P3_PINT; SQRT2_FIELD_CLAUSES;
                  RATIONAL_NUM; PAIR_EQ; REAL_SUB_REFL; H10_INT_LEVEL] THEN
  ASM_SMT_TAC[SQRT2_P3_VALUATION_RATIONAL; RATIONAL_CLOSED;
    RATIONAL_REAL_OF_INT; H10_INT_LEVEL]);;

(* For b = n the congruence holds, with a quotient whose coordinates are     *)
(* integral at 3.                                                            *)

let H10_INT_QUOTIENT = prove
 (`!N3 m n.
        nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3))
        ==> ?y1 y2.
              rat_pint 3 y1 /\ rat_pint 3 y2 /\
              ring_sub sqrt2_field
                (nf_ec_tcoord sqrt2_field (h10_pt(n * &(3 EXP m * N3))))
                (ring_mul sqrt2_field (real_of_int n,&0)
                   (nf_ec_tcoord sqrt2_field (h10_pt(&(3 EXP m * N3))))) =
              ring_mul sqrt2_field
                (ring_pow sqrt2_field
                   (nf_ec_tcoord sqrt2_field (h10_pt(&(3 EXP m * N3)))) 2)
                (y1,y2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h10_pt(&N3)`; `&(3 EXP m):int`]
   (H10I_AT_P3 [`1`] SVI_FILT_ZPOW)) THEN
  ASM_REWRITE_TAC[H10I_PT; LE_REFL; INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h10_pt(&(3 EXP m * N3))`; `n:int`]
   (H10I_AT_P3 [] NF_EC_TCOORD_ZPOW_QUOTIENT)) THEN
  ASM_REWRITE_TAC[H10I_PT; SQRT2_FIELD_CLAUSES; EXISTS_PAIR_THM; SQRT2_P3_PINT;
    GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The bound: (1 + m) A m^2 < 3^(m+1) for all large m (k^4 <= 3^k from       *)
(* k = 8 on, and A <= m).                                                    *)
(* ------------------------------------------------------------------------- *)

let H10I_POW4 = prove
 (`!k. 8 <= k ==> (&k:real) pow 4 <= &3 pow k`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `8 <= k` THENL
   [REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN
    TRANS_TAC REAL_LE_TRANS `(&3:real) * &k pow 4` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&9 / &8 * &k) pow 4` THEN ASM_SMT_TAC[REAL_POW_LE2;
        REAL_POW_LE];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS]];
    SUBGOAL_THEN `k = 7` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV]);;

let H10_INT_BOUND = prove
 (`!A:real. ?M. 1 <= M /\
                !m. M <= m
                    ==> (&1 + &m) * (A * &m pow 2) < &3 pow (m + 1)`,
  GEN_TAC THEN MP_TAC(SPEC `abs(A:real)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + 8` THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `m + 1` H10I_POW4) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x:real < y ==> y <= z ==> x < z`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(&1 + &m) * (&m * (&m:real) pow 2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2];
    MP_TAC(SPEC `m:num` REAL_POS) THEN
    MP_TAC(SPEC `&m:real` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`&m:real`; `3`] REAL_POW_LE) THEN
    REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Soundness. First from any bound H(b) <= A m^2 for the test relation at    *)
(* the pair (O, h10_pt m), then from the height bound.                       *)
(* ------------------------------------------------------------------------- *)

let H10_INT_SOUND_GEN = prove
 (`!A:real.
        (!m b. ~(m = 0) /\ h10_test (NONE,h10_pt(&m)) [b]
               ==> &(rat_height b) <= A * &m pow 2)
        ==> ?M. !m1 N3 b n.
                  M <= m1 /\ 0 < N3 /\
                  nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3)) /\
                  h10_int m1 N3 b n
                  ==> b = real_of_int n`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "ht") THEN
  X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))
   (SPEC `A:real` H10_INT_BOUND) THEN
  EXISTS_TAC `M:num` THEN REPEAT GEN_TAC THEN REWRITE_TAC[h10_int] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y1:real` (X_CHOOSE_THEN `y2:real`
        STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(SPEC_ALL H10_INT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b = real_of_int n` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`b - real_of_int n`; `3`; `m + 1`]
    H10_RAT_HEIGHT_VALUATION) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; REAL_SUB_0] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`b:real`; `n:int`] H10_RAT_HEIGHT_SUB_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "ht" (MP_TAC o SPECL [`m:num`; `b:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "bd" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_NOT_LT] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_LE_MUL2]);;

let H10_INT_SOUND = prove
 (`?M. !m1 N3 b n.
         M <= m1 /\ 0 < N3 /\
         nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3)) /\
         h10_int m1 N3 b n
         ==> b = real_of_int n`,
  X_CHOOSE_TAC `C:real` H10_HEIGHT_BOUND THEN
  MATCH_MP_TAC H10_INT_SOUND_GEN THEN
  EXISTS_TAC `&2 * (C:real) pow 2` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&0:int`; `&m:int`; `[b:real]`; `b:real`] o
    MATCH_MP H10_TEST_HEIGHT) THEN
  ASM_SMT_TAC[H10I_PT; MEM]);;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

let H10_INT_COMPLETE = prove
 (`!m1 N3 n.
      nf_ec_filt sqrt2_field sqrt2_p3 1 (h10_pt(&N3))
      ==> h10_int m1 N3 (real_of_int n) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `[real_of_int n]` H10_TEST_COMPLETE) THEN
  REWRITE_TAC[MEM] THEN
  ANTS_TAC THENL [MESON_TAC[RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?k. abs(n:int) = &k` (X_CHOOSE_TAC `k:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS; INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(m1:num) + k <= N * (m1 + k)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = 1 * x`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[h10_int; RATIONAL_REAL_OF_INT] THEN
  EXISTS_TAC `(N:num) * (m1 + k)` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    SUBST1_TAC(SYM(CONJUNCT1 H10I_PT)) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC H10_INT_QUOTIENT THEN ASM_REWRITE_TAC[]]);;
