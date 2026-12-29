(* ========================================================================= *)
(* Szpiro's conjecture for elliptic curves over Q, from the abc theorem.     *)
(*                                                                           *)
(* For every e > 0 there is C such that every elliptic curve over Q, given   *)
(* by a rational Weierstrass model a with nonzero discriminant, has          *)
(* abs(Delta_min) <= C N^(6 + e), with Delta_min = ec_mindisc a the          *)
(* minimal discriminant and N = ec_conductor a the conductor of              *)
(* Extras/tate_algorithm.ml: ABC_APP_SZPIRO_SEMISTABLE (semistable curves)   *)
(* and ABC_APP_SZPIRO (all curves). The constant C is ineffective.           *)
(* Literature: L. Szpiro, Asterisque 183 (1990) 7-18; the implication from   *)
(* abc: J. Oesterle, Asterisque 161-162 (1988) 165-186; A. Granville and     *)
(* T. J. Tucker, Notices AMS 49 (2002).                                      *)
(*                                                                           *)
(* The two notions. ec_mindisc a is the discriminant of a global minimal     *)
(* model of the curve: a model b with ec_rational_model a b (a change of     *)
(* variables with rational u, r, s, t and u nonzero takes a to b) that is    *)
(* p-minimal at every prime p (ec_global_minimal; ec_pminimal p b says       *)
(* that b is p-integral and that no p-integral model of the curve has a      *)
(* discriminant of smaller valuation at p). Such models exist and have the   *)
(* same discriminant (EC_GLOBAL_MINIMAL_EXISTS, EC_MINDISC). ec_conductor a  *)
(* is the product of p^f over the primes p where the curve does not have     *)
(* good reduction (ec_good_at), with f = ec_conductor_exponent p a given by  *)
(* Ogg's formula f = v_p(Delta_min) + 1 - m, where m is the number of        *)
(* components of the Kodaira type that Tate's algorithm finds at p           *)
(* (ec_tate_kodaira, kodaira_components). ec_mindisc, ec_conductor and       *)
(* ec_conductor_exponent are defined in Extras/tate_algorithm.ml, the        *)
(* notions under them there and in Extras/tate_restored_minimal.ml and       *)
(* Extras/tate_restored_kodaira.ml.                                          *)
(*                                                                           *)
(* Proof. Take a global minimal model (EC_GLOBAL_MINIMAL_EXISTS, integral    *)
(* coefficients), so that c4^3 - c6^2 = 1728 Delta_min                       *)
(* (EC_C_RELATION_RATIONAL), and let x = abs(c4), y = abs(c6) and            *)
(* d = abs(Delta_min): then x^3 = y^2 + 1728 d, y^2 = x^3 + 1728 d or        *)
(* 1728 d = x^3 + y^2 (ABC_APP_SZPIRO_MODEL, _REL_NUM). The bad primes are   *)
(* the primes of d, with conductor exponent at least 1, at least 2 where     *)
(* the curve is not semistable (EC_CONDUCTOR_EXPONENT,                       *)
(* ABC_APP_SZPIRO_CONDUCTOR), and semistability at p means that p does not   *)
(* divide both d and x. If x and y are nonzero, abc with the gcd             *)
(* g = gcd(x^3,y^2) (ABC_APP_GCD) gives max(x^3,y^2) < K g R^(1+t) with      *)
(* R = rad(6 x y d) (ABC_APP_SZPIRO_ABC). Since x y <= max(x^3,y^2)^(5/6),   *)
(* any bound g R <= L N x y gives max(x^3,y^2) <= K' N^(6(1+t)/(1-5t))       *)
(* (ABC_APP_SZPIRO_ALGEBRA, by ABC_APP_BOUND), and t = e/(36 + 5e) makes     *)
(* the exponent 6 + e (ABC_APP_SZPIRO_EXPONENT, _CORE); finally              *)
(* d <= max(x^3,y^2).                                                        *)
(* - Semistable curves: g divides 1728 and R <= 6 x y rad(d) <= 6 x y N,     *)
(*   so L = 10368 (ABC_APP_SZPIRO_LOCAL_SEMISTABLE); if c4 = 0 or c6 = 0     *)
(*   then d = 1 (ABC_APP_SZPIRO_DEGENERATE_SEMISTABLE).                      *)
(* - All curves: L = 1296, comparing p-adic valuations (index p of           *)
(*   Library/prime.ml) prime by prime (ABC_APP_SZPIRO_LOCAL), with the       *)
(*   minimality of the model: not both p^4 | c4 and p^6 | c6 for p >= 5      *)
(*   (EC_PMINIMAL_5), not both p^8 | c4 and p^12 | c6 at every prime         *)
(*   (ABC_APP_SZPIRO_PMINIMAL_8_12: the change of variables of               *)
(*   KODSHORT_COV with u = p^2/6 would lower v_p(Delta) by 12 or 24). At     *)
(*   p >= 5 the local exponent min(3a,2b) + 1 - a - b (a = v_p(c4),          *)
(*   b = v_p(c6)) is at most the conductor exponent, at p = 2, 3 it is at    *)
(*   most 4. If c4 = 0 or c6 = 0 (j = 0 or 1728), d divides 6^22 N^6         *)
(*   (ABC_APP_SZPIRO_DEGENERATE).                                            *)
(*                                                                           *)
(* Conventions.                                                              *)
(* - ABC_APP_SZPIRO and ABC_APP_SZPIRO_SEMISTABLE are stated without the     *)
(*   antecedent abc_conjecture (it is the theorem ABC_RATIONAL_REDUCTION,    *)
(*   cited in ABC/abc_app_lib.ml) and proved from ABC/abc_basic.ml,          *)
(*   ABC/abc_app_lib.ml, Extras/abc_app_restored.ml and                      *)
(*   Extras/tate_algorithm.ml. The file loads the proof of the abc           *)
(*   conjecture (ABC/abc_conjecture.ml) first.                               *)
(* - The conductor exponent is Ogg's formula by definition, at every prime   *)
(*   (Extras/tate_algorithm.ml); the theorem of Ogg and Saito, which         *)
(*   identifies it with the exponent of the Artin conductor, is not          *)
(*   formalized. The semistable case uses only that it is at least 1 at the  *)
(*   bad primes; the general case does not use it at 2 and 3 at all (the     *)
(*   factor 1296 = 2^4 3^4 absorbs those primes).                            *)
(* - Internal lemmas, prefix ABC_APP_SZPIRO_: _PMULT_NUM and _PMULT_ABS      *)
(*   (rat_pmult and divisibility of natural numbers), _REL_NUM,              *)
(*   _INTEGER_INVARIANTS, _MODEL (the global minimal model in natural        *)
(*   numbers), _NPRODUCT_FACTOR, _CONDUCTOR, _DIVIDES_1728, _RAD6, _ABC,     *)
(*   _ALGEBRA, _EXPONENT, _CORE (abc gives d <= C N^(6+e) from any bound     *)
(*   g R <= L N x y), _RADICAL_MUL4, _LOCAL_SEMISTABLE,                      *)
(*   _DEGENERATE_SEMISTABLE, _PINT_P6, _PMINIMAL_8_12, _MINIMAL_NUM,         *)
(*   _INDEX_RADICAL, _REL_DIVIDES, _PRIME_CASES, _LOCAL, _DEGENERATE_INDEX,  *)
(*   _DEGENERATE.                                                            *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_conjecture.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
needs "Extras/tate_algorithm.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* p-adic divisibility of integers in the language of rat_pmult.             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_PMULT_NUM = prove
 (`!p k n. prime p /\ ~(n = 0)
           ==> (rat_pmult p k (&n) <=> p EXP k divides n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN
  MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(&n:real) = &p pow (index p n) * &m` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC RAT_PMULT_PPOW_NUM THEN ASM_REWRITE_TAC[]);;

let ABC_APP_SZPIRO_PMULT_ABS = prove
 (`!p k z n. prime p /\ abs z = &n
             ==> (rat_pmult p k z <=> p EXP k divides n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [SUBGOAL_THEN `z = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `abs z = &n` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[TEX_PMULT_ZERO; DIVIDES_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `z = &n \/ z = --(&n)` ASSUME_TAC THENL
   [UNDISCH_TAC `abs z = &n` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[KODPORD_PMULT_NEG_EQ; ABC_APP_SZPIRO_PMULT_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The relation c4^3 - c6^2 = 1728 Delta in natural numbers.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_REL_NUM = prove
 (`!c4 c6 D:real x y d.
        &1728 * D = c4 pow 3 - c6 pow 2 /\
        abs c4 = &x /\ abs c6 = &y /\ abs D = &d
        ==> x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
            1728 * d = x EXP 3 + y EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c6 pow 2 = &y pow 2` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
  SUBGOAL_THEN `c4 pow 3 = &x pow 3 \/ c4 pow 3 = --(&x pow 3)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `c4 = &x \/ c4 = --(&x)` MP_TAC THENL
     [UNDISCH_TAC `abs c4 = &x` THEN REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_NEG] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `D = &d \/ D = --(&d)` ASSUME_TAC THENL
   [UNDISCH_TAC `abs D = &d` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &x pow 3 /\ &0 <= &y pow 2 /\ &0 <= &d`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  UNDISCH_TAC `&1728 * D = c4 pow 3 - c6 pow 2` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `D = &d \/ D = --(&d)` THEN
  UNDISCH_TAC `c4 pow 3 = &x pow 3 \/ c4 pow 3 = --(&x pow 3)` THEN
  UNDISCH_TAC `&0 <= &x pow 3` THEN UNDISCH_TAC `&0 <= &y pow 2` THEN
  UNDISCH_TAC `&0 <= &d` THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A global minimal model, with c4, c6 and Delta in natural numbers.         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_INTEGER_INVARIANTS = prove
 (`!b1 b2 b3 b4 b6.
        integer b1 /\ integer b2 /\ integer b3 /\ integer b4 /\ integer b6
        ==> integer(ec_c4(rational_field,b1,b2,b3,b4,b6)) /\
            integer(ec_c6(rational_field,b1,b2,b3,b4,b6)) /\
            integer(ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN INTEGER_CLOSED_TAC;
    REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN INTEGER_CLOSED_TAC;
    MATCH_MP_TAC GMIN_INTEGER_DISC THEN ASM_REWRITE_TAC[]]);;

let ABC_APP_SZPIRO_MODEL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?b1 b2 b3 b4 b6 x y d.
              ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
              ec_global_minimal (b1,b2,b3,b4,b6) /\
              abs(ec_c4(rational_field,b1,b2,b3,b4,b6)) = &x /\
              abs(ec_c6(rational_field,b1,b2,b3,b4,b6)) = &y /\
              abs(ec_disc(rational_field,b1,b2,b3,b4,b6)) = &d /\
              ~(d = 0) /\
              abs(ec_mindisc(a1,a2,a3,a4,a6)) = &d /\
              (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
               1728 * d = x EXP 3 + y EXP 2) /\
              (!p. prime p
                   ==> (ec_good_at p (a1,a2,a3,a4,a6) <=> ~(p divides d))) /\
              (!p. prime p
                   ==> (ec_semistable_at p (a1,a2,a3,a4,a6) <=>
                        ~(p divides d) \/ ~(p divides x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_GLOBAL_MINIMAL_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_MINDISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] o
     CONJUNCT1))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    ABC_APP_SZPIRO_INTEGER_INVARIANTS) THEN
  ASM_REWRITE_TAC[integer] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x:num`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `y:num`) (X_CHOOSE_TAC `d:num`))) THEN
  MAP_EVERY EXISTS_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
    `x:num`; `y:num`; `d:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(ec_mindisc(a1,a2,a3,a4,a6)) = &d` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ec_mindisc(a1,a2,a3,a4,a6) = &0)` THEN
    UNDISCH_TAC `abs(ec_mindisc(a1,a2,a3,a4,a6)) = &0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_SZPIRO_REL_NUM THEN
    MAP_EVERY EXISTS_TAC
     [`ec_c4(rational_field,b1,b2,b3,b4,b6)`;
      `ec_c6(rational_field,b1,b2,b3,b4,b6)`;
      `ec_disc(rational_field,b1,b2,b3,b4,b6)`] THEN
    ASM_REWRITE_TAC[EC_C_RELATION_RATIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> (ec_good_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_semistable_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6) \/
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_PMINIMAL_REDUCTION THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_global_minimal (b1,b2,b3,b4,b6)` THEN
    REWRITE_TAC[ec_global_minimal] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
            rat_pint p b4 /\ rat_pint p b6`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PINT_INTEGER_IMP THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `prime p`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `prime p`)) THEN
  ASM_REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction] THEN
  MP_TAC(SPECL [`p:num`; `1`; `ec_disc(rational_field,b1,b2,b3,b4,b6)`;
                `d:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
  MP_TAC(SPECL [`p:num`; `1`; `ec_c4(rational_field,b1,b2,b3,b4,b6)`;
                `x:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
  ASM_REWRITE_TAC[EXP_1] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The conductor: the primes of d, with exponent 1 or at least 2.            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_NPRODUCT_FACTOR = prove
 (`!s (f:num->num) a. FINITE s /\ a IN s ==> f a divides nproduct s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divides] THEN
  EXISTS_TAC `nproduct (s DELETE a) (f:num->num)` THEN
  ASM_SIMP_TAC[NPRODUCT_DELETE]);;

let ABC_APP_SZPIRO_CONDUCTOR = prove
 (`!a1 a2 a3 a4 a6 d.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\ ~(d = 0) /\
        (!p. prime p ==> (ec_good_at p (a1,a2,a3,a4,a6) <=> ~(p divides d)))
        ==> ~(ec_conductor(a1,a2,a3,a4,a6) = 0) /\
            (!p. prime p /\ p divides d
                 ==> p divides ec_conductor(a1,a2,a3,a4,a6)) /\
            (!p. prime p /\ p divides d /\
                 ~ec_semistable_at p (a1,a2,a3,a4,a6)
                 ==> p EXP 2 divides ec_conductor(a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{p | prime p /\ ~ec_good_at p (a1,a2,a3,a4,a6)} =
                {p | prime p /\ p divides d}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides d}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..d` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[DIVIDES_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ec_conductor] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides d
        ==> p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6) divides
            nproduct {p | prime p /\ p divides d}
                     (\p. p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6)) /\
            1 <= ec_conductor_exponent p (a1,a2,a3,a4,a6) /\
            (~ec_semistable_at p (a1,a2,a3,a4,a6)
             ==> 2 <= ec_conductor_exponent p (a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`{p | prime p /\ p divides d}`;
                     `\p. p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6)`;
                     `p:num`] ABC_APP_SZPIRO_NPRODUCT_FACTOR) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_CONDUCTOR_EXPONENT) THEN
    ASM_SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; IN_ELIM_THM; EXP_EQ_0] THEN
    MESON_TAC[PRIME_0];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `1`; `ec_conductor_exponent p (a1,a2,a3,a4,a6)`]
      DIVIDES_EXP_LE) THEN
    ASM_SIMP_TAC[PRIME_GE_2; EXP_1];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `2`; `ec_conductor_exponent p (a1,a2,a3,a4,a6)`]
      DIVIDES_EXP_LE) THEN
    ASM_SIMP_TAC[PRIME_GE_2]]);;

(* ------------------------------------------------------------------------- *)
(* Radicals of the abc triple.                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_DIVIDES_1728 = prove
 (`!p. prime p ==> (p divides 1728 <=> p divides 6)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `6` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `1728` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(RAND_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC DIVIDES_CONV;
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `6` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV]);;

let ABC_APP_SZPIRO_RAD6 = prove
 (`!x y d. abc_radical(x EXP 3 * y EXP 2 * 1728 * d) =
           abc_radical(6 * x * y * d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_EQ THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ABC_APP_SZPIRO_DIVIDES_1728;
               ARITH_EQ] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* abc for c4^3 - c6^2 = 1728 Delta.                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_ABC = prove
 (`!e. &0 < e
       ==> ?K. &0 < K /\
               !x y d. ~(x = 0) /\ ~(y = 0) /\ ~(d = 0) /\
                       (x EXP 3 = y EXP 2 + 1728 * d \/
                        y EXP 2 = x EXP 3 + 1728 * d \/
                        1728 * d = x EXP 3 + y EXP 2)
                       ==> &(x EXP 3) <
                           K * &(gcd(x EXP 3,y EXP 2)) *
                           &(abc_radical(6 * x * y * d)) rpow (&1 + e) /\
                           &(y EXP 2) <
                           K * &(gcd(x EXP 3,y EXP 2)) *
                           &(abc_radical(6 * x * y * d)) rpow (&1 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c. 0 < a /\ 0 < b /\ a + b = c
            ==> &c < (abs C + &1) * &(gcd(a,b)) *
                     &(abc_radical(a * b * c)) rpow (&1 + e)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`; `c:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x < y ==> x < z`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POS; RPOW_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `0 < x EXP 3 /\ 0 < y EXP 2 /\ 0 < 1728 * d`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXP_LT_0; LT_NZ; MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  ABBREV_TAC `Z = (abs C + &1) * &(gcd(x EXP 3,y EXP 2)) *
                  &(abc_radical(6 * x * y * d)) rpow (&1 + e)` THEN
  SUBGOAL_THEN
   `?m. &m < Z /\ x EXP 3 <= m /\ y EXP 2 <= m`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&(x EXP 3) <= &m /\ &(y EXP 2) <= &m` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      UNDISCH_TAC `&m < Z` THEN REAL_ARITH_TAC]] THEN
  UNDISCH_TAC `x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
               1728 * d = x EXP 3 + y EXP 2` THEN
  STRIP_TAC THENL
   [EXISTS_TAC `x EXP 3` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y EXP 2`; `1728 * d`; `x EXP 3`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `gcd(y EXP 2,1728 * d) = gcd(x EXP 3,y EXP 2) /\
                  y EXP 2 * (1728 * d) * x EXP 3 =
                  x EXP 3 * y EXP 2 * 1728 * d`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `x EXP 3 = y EXP 2 + 1728 * d` THEN CONV_TAC NUMBER_RULE;
        ARITH_TAC];
      REWRITE_TAC[ABC_APP_SZPIRO_RAD6] THEN EXPAND_TAC "Z" THEN REWRITE_TAC[]];
    EXISTS_TAC `y EXP 2` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x EXP 3`; `1728 * d`; `y EXP 2`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `gcd(x EXP 3,1728 * d) = gcd(x EXP 3,y EXP 2) /\
                  x EXP 3 * (1728 * d) * y EXP 2 =
                  x EXP 3 * y EXP 2 * 1728 * d`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `y EXP 2 = x EXP 3 + 1728 * d` THEN CONV_TAC NUMBER_RULE;
        ARITH_TAC];
      REWRITE_TAC[ABC_APP_SZPIRO_RAD6] THEN EXPAND_TAC "Z" THEN REWRITE_TAC[]];
    EXISTS_TAC `1728 * d` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x EXP 3`; `y EXP 2`; `1728 * d`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ABC_APP_SZPIRO_RAD6] THEN EXPAND_TAC "Z" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The real algebra.                                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_ALGEBRA = prove
 (`!K L e N X Y g R:real.
        &0 < K /\ &0 < L /\ &0 < e /\ &5 * e < &1 /\ &1 <= N /\
        &1 <= X /\ &1 <= Y /\ &1 <= g /\ &1 <= R /\
        X pow 3 < K * g * R rpow (&1 + e) /\
        Y pow 2 < K * g * R rpow (&1 + e) /\
        g * R <= L * N * X * Y
        ==> max (X pow 3) (Y pow 2) <=
            (K * (L * N) rpow (&1 + e)) rpow inv(&1 - &5 * (&1 + e) / &6)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = max (X pow 3) (Y pow 2)` THEN
  SUBGOAL_THEN `&1 <= X pow 3 /\ &1 <= Y pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `X pow 3 <= M /\ Y pow 2 <= M /\ &1 <= M` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L * N * X * Y` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `g * R rpow (&1 + e) <= (L * N * X * Y) rpow (&1 + e)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_POW; REAL_POW_1] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RPOW_LE2 THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `g * R:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(X * Y) rpow (&1 + e) <= M rpow (&5 * (&1 + e) / &6)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(X * Y) pow 6 <= M pow 5` ASSUME_TAC THENL
     [SUBGOAL_THEN `(X * Y) pow 6 = (X pow 3) pow 2 * (Y pow 2) pow 3 /\
                    M pow 5 = M pow 2 * M pow 3`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
      TRY(MATCH_MP_TAC REAL_POW_LE2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(X * Y) rpow (&1 + e) = ((X * Y) pow 6) rpow ((&1 + e) / &6) /\
      M rpow (&5 * (&1 + e) / &6) = (M pow 5) rpow ((&1 + e) / &6)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN
      SUBGOAL_THEN `&0 <= X * Y /\ &0 <= M` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_RPOW]] THEN
      REPEAT CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `M < K * (L * N * X * Y) rpow (&1 + e)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[REAL_MAX_LT] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `K * g * R rpow (&1 + e)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `M <= (K * (L * N) rpow (&1 + e)) * M rpow (&5 * (&1 + e) / &6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `K * (L * N * X * Y) rpow (&1 + e)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `L * N * X * Y = (L * N) * (X * Y)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ISPECL [`L * N:real`; `X * Y:real`; `&1 + e`] RPOW_MUL] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_APP_BOUND THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The exponent and the core bound.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_EXPONENT = prove
 (`!e:real. &0 < e
            ==> &0 < e / (&36 + &5 * e) /\ &5 * e / (&36 + &5 * e) < &1 /\
                (&1 + e / (&36 + &5 * e)) *
                inv(&1 - &5 * (&1 + e / (&36 + &5 * e)) / &6) = &6 + e`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &36 + &5 * e` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 - &5 * (&1 + e / (&36 + &5 * e)) / &6 = &6 / (&36 + &5 * e)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < &36 + &5 * e` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_DIV] THEN
  UNDISCH_TAC `&0 < &36 + &5 * e` THEN CONV_TAC REAL_FIELD);;

let ABC_APP_SZPIRO_CORE = prove
 (`!L e. ~(L = 0) /\ &0 < e
         ==> ?C. &0 < C /\
                 !x y d N.
                   ~(x = 0) /\ ~(y = 0) /\ ~(d = 0) /\ ~(N = 0) /\
                   (x EXP 3 = y EXP 2 + 1728 * d \/
                    y EXP 2 = x EXP 3 + 1728 * d \/
                    1728 * d = x EXP 3 + y EXP 2) /\
                   gcd(x EXP 3,y EXP 2) * abc_radical(6 * x * y * d) <=
                   L * N * x * y
                   ==> &d <= C * &N rpow (&6 + e)`,
  MAP_EVERY X_GEN_TAC [`L:num`; `e:real`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` ABC_APP_SZPIRO_EXPONENT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d0 = e / (&36 + &5 * e)` THEN STRIP_TAC THEN
  MP_TAC(SPEC `d0:real` ABC_APP_SZPIRO_ABC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `s = inv(&1 - &5 * (&1 + d0) / &6)` THEN
  EXISTS_TAC `(K * &L rpow (&1 + d0)) rpow s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `d:num`; `N:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`; `d:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`K:real`; `&L:real`; `d0:real`; `&N:real`; `&x:real`;
                `&y:real`; `&(gcd(x EXP 3,y EXP 2)):real`;
                `&(abc_radical(6 * x * y * d)):real`]
    ABC_APP_SZPIRO_ALGEBRA) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; REAL_OF_NUM_POW;
                REAL_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[LT_NZ; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_REWRITE_TAC[GCD_ZERO; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPEC `6 * x * y * d` ABC_RADICAL_POS) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&d <= max (&x pow 3) (&y pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&1728 * &d <= &x pow 3 + &y pow 2` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD;
                  REAL_OF_NUM_LE] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= &d` MP_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(K * (&L * &N) rpow (&1 + d0)) rpow s =
    (K * &L rpow (&1 + d0)) rpow s * &N rpow (&6 + e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_MUL; REAL_MUL_ASSOC] THEN AP_TERM_TAC THEN
    SIMP_TAC[RPOW_RPOW; REAL_POS] THEN AP_TERM_TAC THEN
    EXPAND_TAC "s" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local bound for semistable curves.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_RADICAL_MUL4 = prove
 (`!a b c d. abc_radical(a * b * c * d) <=
             abc_radical a * abc_radical b * abc_radical c * abc_radical d`,
  REPEAT GEN_TAC THEN
  TRANS_TAC LE_TRANS `abc_radical a * abc_radical(b * c * d)` THEN
  REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
  TRANS_TAC LE_TRANS `abc_radical b * abc_radical(c * d)` THEN
  REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL; ABC_APP_RADICAL_MUL_LE]);;

let ABC_APP_SZPIRO_LOCAL_SEMISTABLE = prove
 (`!x y d N.
        ~(x = 0) /\ ~(y = 0) /\ ~(d = 0) /\ ~(N = 0) /\
        (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
         1728 * d = x EXP 3 + y EXP 2) /\
        (!p. prime p /\ p divides d ==> p divides N) /\
        (!p. prime p /\ p divides d ==> ~(p divides x))
        ==> gcd(x EXP 3,y EXP 2) * abc_radical(6 * x * y * d) <=
            10368 * N * x * y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `gcd(x EXP 3,y EXP 2) divides 1728` ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(x EXP 3,d)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_PRIME_EQ] THEN ASM_MESON_TAC[PRIME_DIVEXP];
      ALL_TAC] THEN
    SUBGOAL_THEN `gcd(x EXP 3,y EXP 2) divides 1728 * d` MP_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `coprime(x EXP 3,d)` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `gcd(x EXP 3,y EXP 2) <= 1728` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abc_radical(6 * x * y * d) <= 6 * x * y * N` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS
     `abc_radical 6 * abc_radical x * abc_radical y * abc_radical d` THEN
    REWRITE_TAC[ABC_APP_SZPIRO_RADICAL_MUL4] THEN
    REPEAT(MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[ABC_APP_RADICAL_LE; ARITH_EQ] THEN
    MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `1728 * (6 * x * y * N)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* Szpiro for semistable curves.                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_DEGENERATE_SEMISTABLE = prove
 (`!x y d. ~(d = 0) /\ (x = 0 \/ y = 0) /\
           (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
            1728 * d = x EXP 3 + y EXP 2) /\
           (!p. prime p /\ p divides d ==> ~(p divides x))
           ==> d = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPEC `d:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[DIVIDES_0] THEN
  SUBGOAL_THEN `x EXP 3 = 1728 * d` ASSUME_TAC THENL
   [UNDISCH_TAC `~(d = 0)` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[EXP_ZERO; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `3` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DIVIDES_LMUL]);;

let ABC_APP_SZPIRO_SEMISTABLE = prove
 (`!e. &0 < e
       ==> ?C. !a1 a2 a3 a4 a6.
                 rational a1 /\ rational a2 /\ rational a3 /\
                 rational a4 /\ rational a6 /\
                 ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
                 (!p. prime p ==> ec_semistable_at p (a1,a2,a3,a4,a6))
                 ==> abs(ec_mindisc(a1,a2,a3,a4,a6)) <=
                     C * &(ec_conductor(a1,a2,a3,a4,a6)) rpow (&6 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`10368`; `e:real`] ABC_APP_SZPIRO_CORE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C + &1` THEN
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    ABC_APP_SZPIRO_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                       `x:num`; `y:num`; `d:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`; `d:num`]
    ABC_APP_SZPIRO_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = ec_conductor(a1,a2,a3,a4,a6)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p /\ p divides d ==> ~(p divides x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &N rpow (&6 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * &N rpow (&6 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x = 0 \/ y = 0` THENL
   [SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC ABC_APP_SZPIRO_DEGENERATE_SEMISTABLE THEN
      MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`; `d:num`; `N:num`]) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_APP_SZPIRO_LOCAL_SEMISTABLE THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Minimality at every prime: not both p^8 | c4 and p^12 | c6.               *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_PINT_P6 = prove
 (`!p. prime p ==> rat_pint p (&p / &6)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `&2 / &6 = inv(&3)` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PINT_INV_NUM THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 3` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `&3 / &6 = inv(&2)` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PINT_INV_NUM THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC RAT_PINT_MUL THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RAT_PINT_NUM THEN ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MATCH_MP_TAC RAT_PINT_INV_NUM THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `6 = 2 * 3` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3]);;

let ABC_APP_SZPIRO_PMINIMAL_8_12 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_pminimal p (a1,a2,a3,a4,a6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ~(rat_pmult p 8 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
              rat_pmult p 12 (ec_c6(rational_field,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KODMIN_PMINIMAL_PINT) THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  ABBREV_TAC `D = ec_disc(rational_field,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN
   `rational((&p pow 2) / &6) /\
    rational(--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12) /\
    rational(--a1 / &2) /\
    rational((a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) /\
    ~((&p pow 2) / &6 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC;
      ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&p pow 2`] KODSHORT_COV) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_POW_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `(&p pow 2) / &6`;
                `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
                `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
                `&0`; `&0`; `&0`;
                `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) /
                 (&p pow 2) pow 4`;
                `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) /
                 (&p pow 2) pow 6`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `ec_pminimal p (a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[ec_pminimal] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(&p pow 2) / &6`; `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
    `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
    `&0`; `&0`; `&0`;
    `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / (&p pow 2) pow 4`;
    `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / (&p pow 2) pow 6`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RAT_PINT_NUM] THEN
    REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_MUL THEN
    ASM_SIMP_TAC[RAT_PINT_NEG; RAT_PINT_NUM; GSYM rat_pmult];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `D:real`; `12`] KODSHORT_PMULT_UNBOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN EXPAND_TAC "D" THEN
    MP_TAC(SPEC_ALL EC_PINT_INVARIANTS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rat_pmult] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `D / &p pow (k + 12) =
    (D / (&p pow 2 / &6) pow 12 / &p pow k) * (&p / &6) pow 12`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD] THEN UNDISCH_TAC `~(&p:real = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC RAT_PINT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RAT_PINT_POW THEN ASM_SIMP_TAC[ABC_APP_SZPIRO_PINT_P6]);;

let ABC_APP_SZPIRO_MINIMAL_NUM = prove
 (`!b1 b2 b3 b4 b6 x y.
        ec_global_minimal (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0) /\
        abs(ec_c4(rational_field,b1,b2,b3,b4,b6)) = &x /\
        abs(ec_c6(rational_field,b1,b2,b3,b4,b6)) = &y
        ==> (!p. prime p ==> ~(p EXP 8 divides x /\ p EXP 12 divides y)) /\
            (!p. prime p /\ 5 <= p
                 ==> ~(p EXP 4 divides x /\ p EXP 6 divides y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> ec_pminimal p (b1,b2,b3,b4,b6)` ASSUME_TAC
  THENL [ASM_MESON_TAC[ec_global_minimal]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `prime p`)) THENL
   [MP_TAC(SPECL [`p:num`; `8`; `ec_c4(rational_field,b1,b2,b3,b4,b6)`;
                  `x:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
    MP_TAC(SPECL [`p:num`; `12`; `ec_c6(rational_field,b1,b2,b3,b4,b6)`;
                  `y:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC ABC_APP_SZPIRO_PMINIMAL_8_12 THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`p:num`; `4`; `ec_c4(rational_field,b1,b2,b3,b4,b6)`;
                  `x:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
    MP_TAC(SPECL [`p:num`; `6`; `ec_c6(rational_field,b1,b2,b3,b4,b6)`;
                  `y:num`] ABC_APP_SZPIRO_PMULT_ABS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KODMIN_PMINIMAL_PINT) THEN
    MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                  `b6:real`] EC_PMINIMAL_5) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local bound for all curves, by p-adic valuations.                     *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_INDEX_RADICAL = prove
 (`!p n. prime p /\ ~(n = 0)
         ==> index p (abc_radical n) = if p divides n then 1 else 0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_RADICAL_ALT] THEN
  SUBGOAL_THEN `FINITE {q | prime q /\ q divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    ASM_MESON_TAC[DIVIDES_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `{q | prime q /\ q divides n}`; `\q:num. q`]
    INDEX_NPRODUCT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MESON_TAC[PRIME_IMP_NZ]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `nsum {q | prime q /\ q divides n} (\q. index p q) =
    nsum {q | prime q /\ q divides n} (\q. if q = p then 1 else 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[INDEX_PRIME];
    REWRITE_TAC[NSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

let ABC_APP_SZPIRO_REL_DIVIDES = prove
 (`!x y d p.
        prime p /\
        (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
         1728 * d = x EXP 3 + y EXP 2) /\
        p divides x /\ p divides y
        ==> p divides 6 * d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `p divides x EXP 3 /\ p divides y EXP 2` MP_TAC THENL
   [ASM_SIMP_TAC[PRIME_DIVEXP_EQ; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `(p divides x3 /\ p divides y2) /\
    (x3 = y2 + e \/ y2 = x3 + e \/ e = x3 + y2:num)
    ==> p divides e`)) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; ABC_APP_SZPIRO_DIVIDES_1728]);;

let ABC_APP_SZPIRO_PRIME_CASES = prove
 (`!p. prime p
       ==> (p = 2 \/ p = 3 \/ 5 <= p) /\ (p divides 6 <=> p = 2 \/ p = 3)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p divides 6 <=> p = 2 \/ p = 3` ASSUME_TAC THENL
   [SUBGOAL_THEN `6 = 2 * 3` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `p = 4` THENL
   [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let ABC_APP_SZPIRO_LOCAL = prove
 (`!x y d N.
        ~(x = 0) /\ ~(y = 0) /\ ~(d = 0) /\ ~(N = 0) /\
        (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
         1728 * d = x EXP 3 + y EXP 2) /\
        (!p. prime p /\ p divides d ==> p divides N) /\
        (!p. prime p /\ 5 <= p /\ p divides d /\ p divides x
             ==> p EXP 2 divides N) /\
        (!p. prime p ==> ~(p EXP 8 divides x /\ p EXP 12 divides y)) /\
        (!p. prime p /\ 5 <= p
             ==> ~(p EXP 4 divides x /\ p EXP 6 divides y))
        ==> gcd(x EXP 3,y EXP 2) * abc_radical(6 * x * y * d) <=
            1296 * N * x * y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(gcd(x EXP 3,y EXP 2) = 0) /\
                ~(abc_radical(6 * x * y * d) = 0) /\
                ~(6 * x * y * d = 0) /\ ~(1296 * N * x * y = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GCD_ZERO; EXP_EQ_0; MULT_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPEC `6 * x * y * d` ABC_RADICAL_POS) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `gcd(x EXP 3,y EXP 2) * abc_radical(6 * x * y * d) divides
                1296 * N * x * y` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[DIVIDES_INDEX; MULT_EQ_0] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[INDEX_MUL; INDEX_GCD; INDEX_EXP; ABC_APP_SZPIRO_INDEX_RADICAL;
               MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `(p divides x <=> ~(index p x = 0)) /\
                (p divides y <=> ~(index p y = 0))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INDEX_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(8 <= index p x /\ 12 <= index p y)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!p. prime p ==> ~(p EXP 8 divides x /\ p EXP 12 divides y)` THEN
    DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` ABC_APP_SZPIRO_PRIME_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `4 <= index 2 1296` MP_TAC THENL
     [REWRITE_TAC[LE_INDEX; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC DIVIDES_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `~(8 <= index 2 x /\ 12 <= index 2 y)` THEN ARITH_TAC;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `4 <= index 3 1296` MP_TAC THENL
     [REWRITE_TAC[LE_INDEX; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC DIVIDES_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `~(8 <= index 3 x /\ 12 <= index 3 y)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 2) /\ ~(p = 3)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p divides d` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `1 <= index p N` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_INDEX; EXP_1] THEN
      UNDISCH_TAC `!p. prime p /\ p divides d ==> p divides N` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `index p x = 0` THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= index p N` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= index p N /\ ~(4 <= index p x /\ 6 <= index p y)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_INDEX] THEN
        UNDISCH_TAC `!p. prime p /\ 5 <= p /\ p divides d /\ p divides x
                         ==> p EXP 2 divides N` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `!p. prime p /\ 5 <= p
                         ==> ~(p EXP 4 divides x /\ p EXP 6 divides y)` THEN
        DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
        ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX]];
      ARITH_TAC];
    SUBGOAL_THEN `index p x = 0 \/ index p y = 0` MP_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
      MP_TAC(SPECL [`x:num`; `y:num`; `d:num`; `p:num`]
        ABC_APP_SZPIRO_REL_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ];
      COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Curves with c4 = 0 or c6 = 0.                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO_DEGENERATE_INDEX = prove
 (`!z k d N p.
        prime p /\ ~(z = 0) /\ ~(d = 0) /\ ~(N = 0) /\
        z EXP k = 1728 * d /\
        k * index p z <= 22 /\
        (5 <= p /\ ~(index p d = 0)
         ==> k * index p z <= 12 /\ 2 <= index p N)
        ==> index p d <= 22 * index p 6 + 6 * index p N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `index p d <= k * index p z` ASSUME_TAC THENL
   [SUBGOAL_THEN `index p (z EXP k) = index p (1728 * d)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INDEX_EXP; INDEX_MUL; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` ABC_APP_SZPIRO_PRIME_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC)) THENL
   [SUBGOAL_THEN `1 <= index p 6` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_INDEX; ARITH_EQ; EXP_1] THEN CONV_TAC DIVIDES_CONV;
      UNDISCH_TAC `index p d <= k * index p z` THEN
      UNDISCH_TAC `k * index p z <= 22` THEN ARITH_TAC];
    SUBGOAL_THEN `1 <= index p 6` MP_TAC THENL
     [ASM_REWRITE_TAC[LE_INDEX; ARITH_EQ; EXP_1] THEN CONV_TAC DIVIDES_CONV;
      UNDISCH_TAC `index p d <= k * index p z` THEN
      UNDISCH_TAC `k * index p z <= 22` THEN ARITH_TAC];
    ASM_CASES_TAC `index p d = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
    UNDISCH_TAC `5 <= p /\ ~(index p d = 0)
                 ==> k * index p z <= 12 /\ 2 <= index p N` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `index p d <= k * index p z` THEN ARITH_TAC]);;

let ABC_APP_SZPIRO_DEGENERATE = prove
 (`!x y d N.
        ~(d = 0) /\ ~(N = 0) /\ (x = 0 \/ y = 0) /\
        (x EXP 3 = y EXP 2 + 1728 * d \/ y EXP 2 = x EXP 3 + 1728 * d \/
         1728 * d = x EXP 3 + y EXP 2) /\
        (!p. prime p /\ 5 <= p /\ p divides d /\ p divides x
             ==> p EXP 2 divides N) /\
        (!p. prime p ==> ~(p EXP 8 divides x /\ p EXP 12 divides y)) /\
        (!p. prime p /\ 5 <= p
             ==> ~(p EXP 4 divides x /\ p EXP 6 divides y))
        ==> d <= 6 EXP 22 * N EXP 6`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `d divides 6 EXP 22 * N EXP 6` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]] THEN
  ASM_REWRITE_TAC[DIVIDES_INDEX; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `(p divides d <=> ~(index p d = 0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INDEX_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (fun th -> concl th = `x = 0 \/ y = 0`)) THENL
   [SUBGOAL_THEN `y EXP 2 = 1728 * d /\ ~(y = 0)` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      UNDISCH_TAC `~(d = 0)` THEN
      REWRITE_TAC[EXP_ZERO; ARITH_EQ; ADD_CLAUSES] THEN
      ASM_CASES_TAC `y = 0` THEN
      ASM_REWRITE_TAC[EXP_ZERO; ARITH_EQ; MULT_EQ_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABC_APP_SZPIRO_DEGENERATE_INDEX THEN
    MAP_EVERY EXISTS_TAC [`y:num`; `2`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(12 <= index p y)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `!p. prime p ==> ~(p EXP 8 divides 0 /\ p EXP 12 divides y)` THEN
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[DIVIDES_0; PRIMEPOW_DIVIDES_INDEX];
      ALL_TAC] THEN
    CONJ_TAC THENL [UNDISCH_TAC `~(12 <= index p y)` THEN ARITH_TAC;
                    ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `!p. prime p /\ 5 <= p
                       ==> ~(p EXP 4 divides 0 /\ p EXP 6 divides y)` THEN
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[DIVIDES_0; PRIMEPOW_DIVIDES_INDEX] THEN ARITH_TAC;
      ASM_REWRITE_TAC[LE_INDEX] THEN
      UNDISCH_TAC `!p. prime p /\ 5 <= p /\ p divides d /\ p divides 0
                       ==> p EXP 2 divides N` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIVIDES_0]];
    SUBGOAL_THEN `x EXP 3 = 1728 * d /\ ~(x = 0)` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      UNDISCH_TAC `~(d = 0)` THEN
      REWRITE_TAC[EXP_ZERO; ARITH_EQ; ADD_CLAUSES] THEN
      ASM_CASES_TAC `x = 0` THEN
      ASM_REWRITE_TAC[EXP_ZERO; ARITH_EQ; MULT_EQ_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABC_APP_SZPIRO_DEGENERATE_INDEX THEN
    MAP_EVERY EXISTS_TAC [`x:num`; `3`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(8 <= index p x)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `!p. prime p ==> ~(p EXP 8 divides x /\ p EXP 12 divides 0)` THEN
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[DIVIDES_0; PRIMEPOW_DIVIDES_INDEX];
      ALL_TAC] THEN
    CONJ_TAC THENL [UNDISCH_TAC `~(8 <= index p x)` THEN ARITH_TAC;
                    ALL_TAC] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `!p. prime p /\ 5 <= p
                       ==> ~(p EXP 4 divides x /\ p EXP 6 divides 0)` THEN
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[DIVIDES_0; PRIMEPOW_DIVIDES_INDEX] THEN ARITH_TAC;
      ASM_REWRITE_TAC[LE_INDEX] THEN
      UNDISCH_TAC `!p. prime p /\ 5 <= p /\ p divides d /\ p divides x
                       ==> p EXP 2 divides N` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `3` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Szpiro for all curves.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SZPIRO = prove
 (`!e. &0 < e
       ==> ?C. !a1 a2 a3 a4 a6.
                 rational a1 /\ rational a2 /\ rational a3 /\
                 rational a4 /\ rational a6 /\
                 ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
                 ==> abs(ec_mindisc(a1,a2,a3,a4,a6)) <=
                     C * &(ec_conductor(a1,a2,a3,a4,a6)) rpow (&6 + e)`,
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`1296`; `e:real`] ABC_APP_SZPIRO_CORE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C + &6 pow 22` THEN
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    ABC_APP_SZPIRO_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                       `x:num`; `y:num`; `d:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)` ASSUME_TAC
  THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `abs(ec_disc(rational_field,b1,b2,b3,b4,b6)) = &d` THEN
    ASM_REWRITE_TAC[REAL_ABS_0; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `x:num`; `y:num`] ABC_APP_SZPIRO_MINIMAL_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `d:num`] ABC_APP_SZPIRO_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = ec_conductor(a1,a2,a3,a4,a6)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ 5 <= p /\ p divides d /\ p divides x
        ==> p EXP 2 divides N`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!p. prime p /\ p divides d /\ ~ec_semistable_at p (a1,a2,a3,a4,a6)
          ==> p EXP 2 divides N` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &N rpow (&6 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * &N rpow (&6 + e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x = 0 \/ y = 0` THENL
   [MP_TAC(SPECL [`x:num`; `y:num`; `d:num`; `N:num`]
      ABC_APP_SZPIRO_DEGENERATE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_POW] THEN
    SUBGOAL_THEN `&N pow 6 <= &N rpow (&6 + e)` MP_TAC THENL
     [REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &6 pow 22` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= C * &N rpow (&6 + e)` THEN
    SPEC_TAC(`&N rpow (&6 + e)`,`t:real`) THEN
    SPEC_TAC(`&N pow 6`,`s:real`) THEN
    SPEC_TAC(`&6 pow 22`,`k:real`) THEN REPEAT GEN_TAC THEN
    REPEAT DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `k * s:real` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `k * t:real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      UNDISCH_TAC `&0 <= C * t` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`; `d:num`; `N:num`]) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM] o
      check (fun th -> concl th = `~(x = 0 \/ y = 0)`)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_APP_SZPIRO_LOCAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &6 pow 22 * &N rpow (&6 + e)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
