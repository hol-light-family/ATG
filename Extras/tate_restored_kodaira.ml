(* ========================================================================= *)
(* Definitions and lemmas on the p-adic valuation of rationals, on minimal   *)
(* models of elliptic curves over Q at a prime, on reduction types and on    *)
(* the Kodaira symbols, for Tate's algorithm and Szpiro's conjecture in      *)
(* this directory.                                                           *)
(*                                                                           *)
(* They belong to Elliptic/kodaira.ml, a file that is cut down in this       *)
(* repository (the notice at its head says so): the headline theorems of the *)
(* repository do not need them. Tate's algorithm over Q, the conductor and   *)
(* Szpiro's conjecture (Extras/tate_algorithm.ml, Extras/abc_app_szpiro.ml)  *)
(* do, so they stand here, with the statements and proofs that they have in  *)
(* the full file, in the order of that file.                                 *)
(*                                                                           *)
(* - rat_pord p x is the p-adic valuation of a nonzero p-integral rational   *)
(*   (RAT_PORD, RAT_PORD_UNIQUE, RAT_PORD_MUL, RAT_PORD_NUM, ..); the lemmas *)
(*   KODPORD_* lead to it.                                                   *)
(* - The short model y^2 = x^3 - 27 c4 x - 54 c6 (KODSHORT_COV) and          *)
(*   criteria for minimality: a p-integral model with p^4 not dividing c4    *)
(*   or p^12 not dividing Delta is p-minimal (EC_PMINIMAL_C4_DISC), and at   *)
(*   p >= 5 a p-integral model is p-minimal iff not both p^4 | c4 and        *)
(*   p^6 | c6 (EC_PMINIMAL_5).                                               *)
(* - Two p-minimal models of a curve differ by a p-unit u                    *)
(*   (EC_PMINIMAL_UNIT), so they have the same reduction type                *)
(*   (KODMIN_PMINIMAL_SAME, EC_PMINIMAL_REDUCTION) and the same valuation    *)
(*   of the discriminant (EC_PMINIMAL_SAME_PORD): ec_mindisc_pord p a is     *)
(*   the valuation at p of the discriminant of any p-minimal model           *)
(*   (EC_MINDISC_PORD). A model with good or multiplicative reduction is     *)
(*   p-minimal (KODMIN_SEMISTABLE_PMINIMAL).                                 *)
(* - ec_additive_reduction (p divides Delta and c4); the three reduction     *)
(*   types partition the p-integral models (EC_REDUCTION_CASES).             *)
(* - c4, c6 and Delta of a p-integral model are p-integral                   *)
(*   (EC_PINT_INVARIANTS), and 1728 Delta = c4^3 - c6^2 over Q               *)
(*   (EC_C_RELATION_RATIONAL).                                               *)
(* - The type kodaira of the Kodaira symbols (Kodaira_I n, Kodaira_II,       *)
(*   Kodaira_III, Kodaira_IV, Kodaira_Istar n, Kodaira_IVstar,               *)
(*   Kodaira_IIIstar, Kodaira_IIstar) and the number of components of the    *)
(*   special fibre, kodaira_components, from Kodaira's table.                *)
(* Priority: real, as in that file.                                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/kodaira.ml";;
needs "Extras/tate_restored_misc.ml";;
needs "Extras/tate_restored_minimal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The p-adic valuation rat_pord of a nonzero p-integral rational: the       *)
(* largest k with rat_pmult p k x, and its basic properties.                 *)
(* ------------------------------------------------------------------------- *)

let rat_pord = new_definition
 `rat_pord p x = @k. rat_pmult p k x /\ ~rat_pmult p (k + 1) x`;;

let KODPORD_PMULT_NEG_EQ = prove
 (`!p k x. rat_pmult p k (--x) <=> rat_pmult p k x`,
  MESON_TAC[RAT_PMULT_NEG; REAL_NEG_NEG]);;

let KODPORD_PMULT_PINT = prove
 (`!p k x. prime p /\ rat_pmult p k x ==> rat_pint p x`,
  MESON_TAC[RAT_PMULT_MONO; RAT_PMULT_0; LE_0]);;

let KODPORD_EXISTS = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
         ==> ?k. rat_pmult p k x /\ ~rat_pmult p (k + 1) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_BOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[GSYM rat_pmult] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n - 1` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RAT_PMULT_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUB_ADD; LE_1] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let KODPORD_UNIQUE = prove
 (`!p j k x. prime p /\ rat_pmult p j x /\ ~rat_pmult p (j + 1) x /\
             rat_pmult p k x /\ ~rat_pmult p (k + 1) x
             ==> j = k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE
   `~((j:num) + 1 <= k) /\ ~(k + 1 <= j) ==> j = k`) THEN
  ASM_MESON_TAC[RAT_PMULT_MONO]);;

let KODPORD_PMULT_PPOW_MUL = prove
 (`!p j k x. prime p
             ==> (rat_pmult p (j + k) (&p pow j * x) <=> rat_pmult p k x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rat_pmult] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&p pow j = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_FIELD]);;

let KODPORD_DECOMP = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
         ==> ?k u. rat_pint p u /\ ~rat_pmult p 1 u /\ x = &p pow k * u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] KODPORD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN EXISTS_TAC `x / &p pow k` THEN
  SUBGOAL_THEN `~(&p pow k = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &p pow k * x / &p pow k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(&p pow k = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM rat_pmult]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  FIRST_X_ASSUM(fun th ->
   UNDISCH_TAC `~rat_pmult p (k + 1) x` THEN
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[KODPORD_PMULT_PPOW_MUL]);;

let KODPORD_UNIT_PROD = prove
 (`!p u v. prime p /\ rat_pint p u /\ ~rat_pmult p 1 u /\
           rat_pint p v /\ ~rat_pmult p 1 v
           ==> rat_pint p (u * v) /\ ~rat_pmult p 1 (u * v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RAT_PINT_MUL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `v:real`] RAT_PINT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~rat_pint p (u / &p)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `u / &p = (u * v) / &p * inv v` SUBST1_TAC THENL
   [UNDISCH_TAC `~(v = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

let KODPORD_NUM_UNIT = prove
 (`!p n. prime p /\ ~(p divides n) ==> ~rat_pmult p 1 (&n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN
  MP_TAC(SPECL [`p:num`; `&n:int`; `&1:int`] RAT_PINT_LOWEST_P) THEN
  ASM_REWRITE_TAC[INT_COPRIME_1; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[int_of_num_th; REAL_DIV_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM num_divides]);;

let RAT_PORD = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
        ==> rat_pmult p (rat_pord p x) x /\
            ~rat_pmult p (rat_pord p x + 1) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP KODPORD_EXISTS) THEN
  REWRITE_TAC[rat_pord]);;

let RAT_PORD_UNIQUE = prove
 (`!p k x. prime p /\ rat_pmult p k x /\ ~rat_pmult p (k + 1) x
          ==> rat_pord p x = k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`p:num`; `rat_pord p x`; `k:num`; `x:real`]
    KODPORD_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RAT_PORD THEN
  ASM_MESON_TAC[KODPORD_PMULT_PINT; RAT_PMULT_NONZERO; PRIME_1]);;

let RAT_PMULT_PORD = prove
 (`!p k x. prime p /\ rat_pint p x /\ ~(x = &0)
          ==> (rat_pmult p k x <=> k <= rat_pord p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_MESON_TAC[RAT_PMULT_MONO; ARITH_RULE
     `~((k:num) <= a) ==> a + 1 <= k`];
    ASM_MESON_TAC[RAT_PMULT_MONO]]);;

let RAT_PORD_EQ = prove
 (`!p x n. prime p /\ rat_pint p x /\ ~(x = &0)
           ==> (rat_pord p x = n <=>
                rat_pmult p n x /\ ~rat_pmult p (n + 1) x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RAT_PORD];
    ASM_MESON_TAC[RAT_PORD_UNIQUE]]);;

let RAT_PORD_EQ_0 = prove
 (`!p x. prime p /\ rat_pint p x /\ ~(x = &0)
        ==> (rat_pord p x = 0 <=> ~rat_pmult p 1 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `1`; `x:real`] RAT_PMULT_PORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let KODPORD_PPOW_UNIT = prove
 (`!p k u. prime p /\ rat_pint p u /\ ~rat_pmult p 1 u
           ==> rat_pord p (&p pow k * u) = k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PORD_UNIQUE THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RATOR_CONV o RAND_CONV)
   [ARITH_RULE `(k:num) = k + 0`] THEN
  ASM_SIMP_TAC[KODPORD_PMULT_PPOW_MUL; RAT_PMULT_0]);;

let RAT_PORD_MUL = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
          ~(x = &0) /\ ~(y = &0)
          ==> rat_pord p (x * y) = rat_pord p x + rat_pord p y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `y:real`] KODPORD_DECOMP) THEN
  MP_TAC(SPECL [`p:num`; `x:real`] KODPORD_DECOMP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `u:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `v:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[KODPORD_PPOW_UNIT] THEN
  SUBGOAL_THEN `(&p pow a * u) * &p pow b * v = &p pow (a + b) * (u * v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[KODPORD_PPOW_UNIT; KODPORD_UNIT_PROD]);;

let RAT_PORD_NUM = prove
 (`!p n. prime p /\ ~(p divides n) ==> rat_pord p (&n) = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_PORD_UNIQUE THEN
  ASM_SIMP_TAC[RAT_PMULT_NUM; ADD_CLAUSES; KODPORD_NUM_UNIT]);;

let RAT_PORD_PRIME_POW = prove
 (`!p k. prime p ==> rat_pord p (&p pow k) = k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `&1:real`] KODPORD_PPOW_UNIT) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; KODPORD_NUM_UNIT; DIVIDES_ONE]);;

(* Multiplying by a p-unit preserves the valuation. The hypothesis           *)
(* ~(u = &0) is needed, since inv(&0) = &0 is p-integral.                    *)

let RAT_PORD_UNIT_MUL = prove
 (`!p u x. prime p /\ rat_pint p u /\ rat_pint p (inv u) /\ ~(u = &0) /\
           rat_pint p x /\ ~(x = &0)
           ==> rat_pord p (u * x) = rat_pord p x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RAT_PORD_MUL] THEN
  MATCH_MP_TAC(ARITH_RULE `a = 0 ==> (a:num) + b = b`) THEN
  ASM_SIMP_TAC[RAT_PORD_EQ_0] THEN
  MP_TAC(SPECL [`p:num`; `1`] KODPORD_NUM_UNIT) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE; RAT_PMULT_1] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &p = u / &p * inv u` SUBST1_TAC THENL
   [UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

let RAT_PINT_DIV_PORD = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y /\
          ~(x = &0) /\ ~(y = &0)
          ==> (rat_pint p (x / y) <=> rat_pord p y <= rat_pord p x)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`p:num`; `rat_pord p y`; `x:real`] RAT_PMULT_PORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `x = x / y * y` SUBST1_TAC THENL
     [UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(k:num) = 0 + k`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_SIMP_TAC[RAT_PMULT_0; RAT_PORD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `y:real`] KODPORD_DECOMP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `v:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `rat_pmult p b x` MP_TAC THENL
   [ASM_SIMP_TAC[RAT_PMULT_PORD] THEN ASM_MESON_TAC[KODPORD_PPOW_UNIT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `v:real`] RAT_PINT_INV) THEN
  ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN
  STRIP_TAC THEN REWRITE_TAC[rat_pmult] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x / (&p pow b * v) = x / &p pow b * inv v` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[RAT_PINT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The short model y^2 = x^3 - 27 c4 x - 54 c6 of a rational curve, and      *)
(* minimality criteria: a p-integral model with p^4 not dividing c4 or       *)
(* p^12 not dividing Delta is p-minimal; for p >= 5 these conditions (or     *)
(* the same with p^6 and c6) are also necessary.                             *)
(* ------------------------------------------------------------------------- *)

let KODSHORT_RATIONAL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> rational(ec_b2(rational_field,a1,a2,a3,a4,a6)) /\
            rational(ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            rational(ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_c4; ec_c6;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  RATIONAL_TAC);;

let KODSHORT_COV = prove
 (`!a1 a2 a3 a4 a6 u.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\ rational u /\ ~(u = &0)
        ==> ec_cov(rational_field,a1,a2,a3,a4,a6)
             (u / &6,--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12,
              --a1 / &2,(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) =
            (rational_field,&0,&0,&0,
             --(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / u pow 4,
             --(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / u pow 6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_b2; ec_c4; ec_c6; ec_b4; ec_b6; PAIR_EQ;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  REPEAT CONJ_TAC THEN UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_PMINIMAL_C4_DISC = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
          rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6)))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_pminimal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PMULT_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6)))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN
     `ec_c4(rational_field,a1,a2,a3,a4,a6) =
      ec_c4(rational_field,b1,b2,b3,b4,b6) * u pow 4 /\
      ec_disc(rational_field,a1,a2,a3,a4,a6) =
      ec_disc(rational_field,b1,b2,b3,b4,b6) * u pow 12`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PMULT_MONO THENL
     [EXISTS_TAC `0 + 4 * 1`; EXISTS_TAC `0 + 12 * 1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY ARITH_TAC THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_POW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12 =
                  ec_disc(rational_field,a1,a2,a3,a4,a6) * inv u pow 12`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = k + 0`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_POW]]);;

let KODSHORT_PRIME_23 = prove
 (`!p m n. prime p /\ 5 <= p ==> ~(p divides 2 EXP m * 3 EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ] THEN
  SUBGOAL_THEN `~(p divides 2) /\ ~(p divides 3)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_ARITH_TAC);;

let KODSHORT_PRIME_NDIV = prove
 (`!p. prime p /\ 5 <= p ==> ~(p divides 1728) /\ ~(p divides 6 EXP 12)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3 /\ 6 EXP 12 = 2 EXP 12 * 3 EXP 12`
   (fun th -> ONCE_REWRITE_TAC[th])
  THENL [CONV_TAC NUM_REDUCE_CONV; ASM_SIMP_TAC[KODSHORT_PRIME_23]]);;

let KODSHORT_C6 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))
        ==> rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rat_pmult p 12 (ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`] EC_C_RELATION) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                    RATIONAL_FIELD_OPS] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (REAL_ARITH
     `a * d = c4 - c6 pow 2 ==> c6 pow 2 = c4 - a * d`)) THEN
    RAT_PMULT_TAC `0` (ASSUME `prime p`)
     [ASSUME `rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;
      ASSUME `rat_pmult p 12 (ec_disc(rational_field,a1,a2,a3,a4,a6))`];
    ALL_TAC] THEN
  REWRITE_TAC[rat_pmult] THEN
  SUBGOAL_THEN `ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2 / &p pow 12 =
                (ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6) pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV; REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`;
                `2`] RAT_PINT_POW_REV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN RATIONAL_TAC; MESON_TAC[]]);;

let KODSHORT_PMULT_DIV_POW = prove
 (`!p k n x. rat_pmult p k (x / &p pow n) <=> rat_pmult p (k + n) x`,
  REWRITE_TAC[rat_pmult; real_div; REAL_POW_ADD; REAL_INV_MUL] THEN
  REWRITE_TAC[REAL_MUL_AC]);;

let KODSHORT_PMULT_UNBOUNDED = prove
 (`!p x d. prime p /\ rat_pint p x /\ ~(x = &0) /\ ~(d = 0)
           ==> ~(!k. rat_pmult p k x ==> rat_pmult p (k + d) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. rat_pmult p n x` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `n + d:num` THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rational x` ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_BOUND) THEN
  ASM_SIMP_TAC[GSYM rat_pmult]);;

let EC_PMINIMAL_5 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ 5 <= p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (ec_pminimal p (a1,a2,a3,a4,a6) <=>
             ~(rat_pmult p 4 (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
               rat_pmult p 6 (ec_c6(rational_field,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC EC_PMINIMAL_C4_DISC THEN
    ASM_MESON_TAC[KODSHORT_C6]] THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL KODSHORT_RATIONAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rational(&p / &6) /\
    rational(--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12) /\
    rational(--a1 / &2) /\
    rational((a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24) /\
    ~(&p / &6 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC; RATIONAL_TAC;
      ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&p:real`] KODSHORT_COV) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `&p / &6`;
                `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
                `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
                `&0`; `&0`; `&0`;
                `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / &p pow 4`;
                `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ec_pminimal] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`&p / &6`; `--(ec_b2(rational_field,a1,a2,a3,a4,a6)) / &12`;
    `--a1 / &2`; `(a1 pow 3 + &4 * a1 * a2 - &12 * a3) / &24`;
    `&0`; `&0`; `&0`;
    `--(&27) * ec_c4(rational_field,a1,a2,a3,a4,a6) / &p pow 4`;
    `--(&54) * ec_c6(rational_field,a1,a2,a3,a4,a6) / &p pow 6`]) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_NUM] THEN
    CONJ_TAC THEN MATCH_MP_TAC RAT_PINT_MUL THEN
    ASM_SIMP_TAC[RAT_PINT_NEG; RAT_PINT_NUM; GSYM rat_pmult];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. rat_pmult p k
         (ec_disc(rational_field,a1,a2,a3,a4,a6) / (&p / &6) pow 12) <=>
        rat_pmult p (k + 12) (ec_disc(rational_field,a1,a2,a3,a4,a6))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ec_disc(rational_field,a1,a2,a3,a4,a6) / (&p / &6) pow 12 =
      &(6 EXP 12) * ec_disc(rational_field,a1,a2,a3,a4,a6) / &p pow 12`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
      UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[RAT_PMULT_COPRIME_MUL; KODSHORT_PRIME_NDIV;
                   KODSHORT_PMULT_DIV_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC KODSHORT_PMULT_UNBOUNDED THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of p-minimal models up to a p-unit, and the reduction type     *)
(* of a curve read off from a p-minimal model.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rational models: nonzero discriminant, symmetry, and the p-minimality     *)
(* conditions of two p-minimal models of the same curve agree.               *)
(* ------------------------------------------------------------------------- *)

let KODMIN_MODEL_DISC = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> rational b1 /\ rational b2 /\ rational b3 /\
            rational b4 /\ rational b6 /\
            ~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_model] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                rational b4 /\ rational b6`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                  `u:real`; `r:real`; `s:real`; `t:real`]
      EC_COV_RATIONAL) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0]);;

let KODMIN_MODEL_SYM = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_rational_model (b1,b2,b3,b4,b6) (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP EC_RATIONAL_MODEL_TRANS th)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EC_RATIONAL_MODEL_REFL THEN ASM_REWRITE_TAC[]);;

let KODMIN_PMINIMAL_PINT = prove
 (`!p a1 a2 a3 a4 a6.
        ec_pminimal p (a1,a2,a3,a4,a6)
        ==> rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
            rat_pint p a4 /\ rat_pint p a6`,
  SIMP_TAC[ec_pminimal]);;

let KODMIN_PMINIMAL_PMULT = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> !k. rat_pmult p k (ec_disc(rational_field,a1,a2,a3,a4,a6)) <=>
                rat_pmult p k (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    KODMIN_MODEL_SYM) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `ec_pminimal p (b1,b2,b3,b4,b6)` THEN
  UNDISCH_TAC `ec_pminimal p (a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[ec_pminimal; ec_rational_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `r:real`
   (X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u':real` (X_CHOOSE_THEN `r':real`
   (X_CHOOSE_THEN `s':real` (X_CHOOSE_THEN `t':real` STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `k:num` THEN EQ_TAC THENL
   [USE_THEN "a" (MP_TAC o SPECL
     [`u:real`; `r:real`; `s:real`; `t:real`;
      `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]);
    USE_THEN "b" (MP_TAC o SPECL
     [`u':real`; `r':real`; `s':real`; `t':real`;
      `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`])] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `k:num`)]));;

(* ------------------------------------------------------------------------- *)
(* A model with good or multiplicative reduction is p-minimal.               *)
(* ------------------------------------------------------------------------- *)

let KODMIN_SEMISTABLE_PMINIMAL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        (ec_good_reduction p (a1,a2,a3,a4,a6) \/
         ec_multiplicative_reduction p (a1,a2,a3,a4,a6))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [ALL_TAC;
    MATCH_MP_TAC EC_PMINIMAL_C4 THEN
    ASM_MESON_TAC[ec_multiplicative_reduction]] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[ec_good_reduction; ec_pminimal] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k:num = 0` THENL
   [ASM_REWRITE_TAC[RAT_PMULT_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                  `b6:real`] EC_REDUCE_DISC) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two p-minimal models differ by a p-unit u, so their reduction types       *)
(* agree, and the curve-level notions are those of any p-minimal model.      *)
(* ------------------------------------------------------------------------- *)

let EC_PMINIMAL_UNIT = prove
 (`!p a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rat_pint p u /\ rat_pint p (inv u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PMULT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `rat_pord p (ec_disc(rational_field,a1,a2,a3,a4,a6)) =
    rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rat_pord]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `u:real`; `12:num`] RAT_PINT_POW_REV) THEN
  MP_TAC(SPECL [`p:num`; `inv u:real`; `12:num`] RAT_PINT_POW_REV) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN
   `u pow 12 = ec_disc(rational_field,a1,a2,a3,a4,a6) /
               ec_disc(rational_field,b1,b2,b3,b4,b6) /\
    inv u pow 12 = ec_disc(rational_field,b1,b2,b3,b4,b6) /
                   ec_disc(rational_field,a1,a2,a3,a4,a6)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)` THEN
    UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[RAT_PINT_DIV_PORD; LE_REFL]]);;

let KODMIN_PMINIMAL_SAME = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        ec_pminimal p (a1,a2,a3,a4,a6) /\ ec_pminimal p (b1,b2,b3,b4,b6) /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_multiplicative_reduction p (a1,a2,a3,a4,a6) <=>
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PMULT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] KODMIN_PMINIMAL_PINT) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] KODMIN_PMINIMAL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  REWRITE_TAC[ec_rational_model] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_PMINIMAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ABBREV_TAC `c = ec_c4(rational_field,a1,a2,a3,a4,a6)` THEN
  GEN_REWRITE_TAC (BINOP_CONV o RATOR_CONV o RAND_CONV)
   [ARITH_RULE `(1:num) = 1 + 0`] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `c / u pow 4 = c * inv u pow 4` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC];
    SUBGOAL_THEN `c = c / u pow 4 * u pow 4` SUBST1_TAC THENL
     [UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC]] THEN
  MATCH_MP_TAC RAT_PMULT_MUL THEN
  ASM_SIMP_TAC[RAT_PMULT_0; RAT_PINT_POW] THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o REWRITE_RULE[ADD_CLAUSES]));;

let EC_PMINIMAL_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_pminimal p (b1,b2,b3,b4,b6)
        ==> (ec_good_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6)) /\
            (ec_semistable_at p (a1,a2,a3,a4,a6) <=>
             ec_good_reduction p (b1,b2,b3,b4,b6) \/
             ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    KODMIN_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c1 c2 c3 c4 c6.
      ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
      (ec_good_reduction p (c1,c2,c3,c4,c6) \/
       ec_multiplicative_reduction p (c1,c2,c3,c4,c6))
      ==> (ec_good_reduction p (c1,c2,c3,c4,c6) <=>
           ec_good_reduction p (b1,b2,b3,b4,b6)) /\
          (ec_multiplicative_reduction p (c1,c2,c3,c4,c6) <=>
           ec_multiplicative_reduction p (b1,b2,b3,b4,b6))`
  (LABEL_TAC "*") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o MATCH_MP KODMIN_SEMISTABLE_PMINIMAL o
      CONJ (ASSUME `prime p`))) THEN
    MATCH_MP_TAC KODMIN_PMINIMAL_SAME THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
        KODMIN_MODEL_DISC) THEN
      ASM_SIMP_TAC[];
      MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
        EC_RATIONAL_MODEL_TRANS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_GOOD_AT_MODEL) THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_GOOD_AT_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(ga ==> gb) /\ (sa ==> gb \/ mb)
    ==> (gb ==> gab) /\ (gb \/ mb ==> sab)
        ==> (gab <=> ga) /\ (sab <=> sa)
        ==> (ga <=> gb) /\ (sa <=> gb \/ mb)`) THEN
  REWRITE_TAC[ec_good_at; ec_semistable_at; EXISTS_PAIR_THM;
              LEFT_IMP_EXISTS_THM] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "*" (MP_TAC o SPECL
   [`c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Additive reduction: p divides Delta and c4. The three reduction types     *)
(* partition the p-integral models.                                          *)
(* ------------------------------------------------------------------------- *)

let ec_additive_reduction = new_definition
 `ec_additive_reduction p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))`;;

let EC_REDUCTION_CASES = prove
 (`!p a1 a2 a3 a4 a6.
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6) \/
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6) \/
             ec_additive_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_good_reduction p (a1,a2,a3,a4,a6) /\
              ec_multiplicative_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_good_reduction p (a1,a2,a3,a4,a6) /\
              ec_additive_reduction p (a1,a2,a3,a4,a6)) /\
            ~(ec_multiplicative_reduction p (a1,a2,a3,a4,a6) /\
              ec_additive_reduction p (a1,a2,a3,a4,a6))`,
  REWRITE_TAC[ec_good_reduction; ec_multiplicative_reduction;
              ec_additive_reduction] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The invariants c4, c6 and Delta of a p-integral model are p-integral,     *)
(* and 1728 Delta = c4^3 - c6^2.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_PINT_INVARIANTS = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> rat_pint p (ec_c4(rational_field,a1,a2,a3,a4,a6)) /\
            rat_pint p (ec_c6(rational_field,a1,a2,a3,a4,a6)) /\
            rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  RAT_PINT_TAC);;

let EC_C_RELATION_RATIONAL = prove
 (`!a1 a2 a3 a4 a6.
        &1728 * ec_disc(rational_field,a1,a2,a3,a4,a6) =
        ec_c4(rational_field,a1,a2,a3,a4,a6) pow 3 -
        ec_c6(rational_field,a1,a2,a3,a4,a6) pow 2`,
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The valuation of the minimal discriminant. All p-minimal models of a      *)
(* curve differ by a p-unit u, so they share v(Delta).                       *)
(* ------------------------------------------------------------------------- *)

let EC_PMINIMAL_SAME_PORD = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_rational_model (a1,a2,a3,a4,a6) (c1,c2,c3,c4,c6) /\
        ec_pminimal p (b1,b2,b3,b4,b6) /\ ec_pminimal p (c1,c2,c3,c4,c6)
        ==> rat_pord p (ec_disc(rational_field,c1,c2,c3,c4,c6)) =
            rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:real,c2:real,c3:real,c4:real,c6:real)`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)` THEN
  REWRITE_TAC[ec_rational_model; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real`; `r0:real`; `s0:real`; `t0:real`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                rational b4 /\ rational b6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_pminimal; RAT_PINT_RATIONAL];
                          ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u0:real`; `r0:real`; `s0:real`; `t0:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,b1,b2,b3,b4,b6) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`; `u:real`; `r:real`; `s:real`; `t:real`;
                `c1:real`; `c2:real`; `c3:real`; `c4:real`; `c6:real`]
    EC_PMINIMAL_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[real_div; GSYM REAL_POW_INV] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  MATCH_MP_TAC RAT_PORD_UNIT_MUL THEN
  ASM_SIMP_TAC[RAT_PINT_POW; GSYM REAL_POW_INV; REAL_INV_INV;
               REAL_POW_EQ_0; REAL_INV_EQ_0] THEN
  ASM_SMT_TAC[ec_pminimal; EC_PINT_INVARIANTS]);;

let ec_mindisc_pord = new_definition
 `ec_mindisc_pord p a =
        @n. ?b1 b2 b3 b4 b6.
              ec_rational_model a (b1,b2,b3,b4,b6) /\
              ec_pminimal p (b1,b2,b3,b4,b6) /\
              rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6)) = n`;;

let EC_MINDISC_PORD = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        prime p /\
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        ec_pminimal p (b1,b2,b3,b4,b6)
        ==> ec_mindisc_pord p (a1,a2,a3,a4,a6) =
            rat_pord p (ec_disc(rational_field,b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_mindisc_pord] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:num` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:real`; `c2:real`; `c3:real`; `c4:real`;
                         `c6:real`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_PMINIMAL_SAME_PORD THEN
    MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`; `a3:real`; `a4:real`;
                          `a6:real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    MAP_EVERY EXISTS_TAC [`b1:real`; `b2:real`; `b3:real`; `b4:real`;
                          `b6:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Kodaira symbols.                                                      *)
(* ------------------------------------------------------------------------- *)

let kodaira_INDUCT,kodaira_RECURSION = define_type
 "kodaira = Kodaira_I num | Kodaira_II | Kodaira_III | Kodaira_IV |
            Kodaira_Istar num | Kodaira_IVstar | Kodaira_IIIstar |
            Kodaira_IIstar";;

let KODAIRA_DISTINCT = distinctness "kodaira";;

let KODAIRA_INJ = injectivity "kodaira";;

(* Generic facts for the case analyses over the Kodaira symbols in           *)
(* Extras/tate_algorithm.ml and Extras/tate_restored_nftate.ml.              *)

let TAS_FORALL_NEQ = prove
 (`!a:num. (!n. ~(a = n)) <=> F`,
  MESON_TAC[]);;

let TNC_EVEN_ODD_CASES = prove
 (`!n. (?k. n = 2 * k) \/ (?k. n = 2 * k + 1)`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` EVEN_OR_ODD) THEN
  REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS; ADD1]);;

(* The number of components of the special fibre, from Kodaira's table.      *)

let kodaira_components = define
 `(kodaira_components (Kodaira_I n) = if n = 0 then 1 else n) /\
  (kodaira_components Kodaira_II = 1) /\
  (kodaira_components Kodaira_III = 2) /\
  (kodaira_components Kodaira_IV = 3) /\
  (kodaira_components (Kodaira_Istar n) = n + 5) /\
  (kodaira_components Kodaira_IVstar = 7) /\
  (kodaira_components Kodaira_IIIstar = 8) /\
  (kodaira_components Kodaira_IIstar = 9)`;;

(* ------------------------------------------------------------------------- *)
(* The valuation and the levels of p^k m for m prime to p.                   *)
(* ------------------------------------------------------------------------- *)

let RAT_PORD_PPOW_NUM = prove
 (`!p k m. prime p /\ ~(p divides m) ==> rat_pord p (&p pow k * &m) = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; DIVIDES_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PORD_MUL; RAT_PINT_POW; RAT_PINT_NUM; REAL_POW_EQ_0;
               REAL_OF_NUM_EQ; RAT_PORD_PRIME_POW; RAT_PORD_NUM;
               ADD_CLAUSES]);;

let RAT_PMULT_PPOW_NUM = prove
 (`!p j k m. prime p /\ ~(p divides m)
             ==> (rat_pmult p k (&p pow j * &m) <=> k <= j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1; DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `&p pow j * &m`] RAT_PMULT_PORD) THEN
  ASM_SIMP_TAC[RAT_PORD_PPOW_NUM; RAT_PINT_MUL; RAT_PINT_POW; RAT_PINT_NUM;
               REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ]);;

prioritize_real();;
prioritize_num();;
