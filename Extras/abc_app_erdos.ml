(* ========================================================================= *)
(* Two problems of Erdos from the abc conjecture.                            *)
(*                                                                           *)
(* - Three consecutive powerful numbers (Erdos 1975; A. Granville and        *)
(*   T. J. Tucker, Notices AMS 49 (2002) 1224-1231): from abc, there         *)
(*   are only finitely many n > 0 with n, n + 1 and n + 2 all powerful.      *)
(*   A number m is powerful when p^2 divides m for every prime p dividing    *)
(*   m; the predicate is written inline.                                     *)
(* - Erdos-Woods for k = 2 (M. Langevin, C. R. Acad. Sci. Paris 317          *)
(*   (1993) 441-444): from abc, there are only finitely many pairs           *)
(*   0 < x < y such that x + i and y + i have the same prime divisors for    *)
(*   i = 0, 1, 2.  (No example with x <= 2 10^6 is known.)                   *)
(*                                                                           *)
(* Exports: ABC_APP_POWERFUL_TRIPLES, ABC_APP_ERDOS_WOODS, stated without    *)
(* the antecedent abc_conjecture (it is the theorem ABC_RATIONAL_REDUCTION   *)
(* of ABC/abc_rational_deduction.ml, cited in the two proofs).               *)
(*                                                                           *)
(* Proofs.  Both use abc on 1 + n (n + 2) = (n + 1)^2.  Powerful triples:    *)
(* the radical R of n (n + 1) (n + 2) satisfies R^2 <= (n + 1)^3             *)
(* (ABC_APP_ERDOS_POWERFUL_RADICAL, by ABC_APP_RADICAL_POWERFUL), and abc    *)
(* with e = 1/4 gives (n + 1)^2 <= C R^(5/4), hence n + 1 <= C^8             *)
(* (ABC_APP_ERDOS_POWERFUL_REAL).  Erdos-Woods: every prime dividing         *)
(* y (y + 1) (y + 2) divides y - x, so R <= y - x                            *)
(* (ABC_APP_ERDOS_WOODS_RADICAL, by ABC_APP_RADICAL_LE_DIVISOR), and abc     *)
(* with e = 1/2 gives (y + 1)^2 <= C (y + 1)^(3/2), hence y + 1 <= C^2       *)
(* (ABC_APP_ERDOS_WOODS_REAL).  The constants are ineffective.               *)
(*                                                                           *)
(* Internal lemmas: ABC_APP_ERDOS_RPOW_POW (from x <= k r^s                  *)
(* with s q = p to x^q <= k^q r^p), ABC_APP_ERDOS_POWERFUL_REAL,             *)
(* ABC_APP_ERDOS_WOODS_REAL, ABC_APP_ERDOS_POWERFUL_RADICAL,                 *)
(* ABC_APP_ERDOS_WOODS_RADICAL.  Priority: num.                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "ABC/abc_basic.ml";;
needs "ABC/abc_rational_deduction.ml";;
needs "ABC/abc_app_lib.ml";;
needs "Extras/abc_app_restored.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Real powers: from the abc inequality to a polynomial one.                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ERDOS_RPOW_POW = prove
 (`!x k r s:real p q:num.
        &0 <= x /\ &0 <= k /\ &0 <= r /\ s * &q = &p /\ x <= k * r rpow s
        ==> x pow q <= k pow q * r pow p`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(k * r rpow s) pow q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_MUL; GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_REFL]]);;

let ABC_APP_ERDOS_POWERFUL_REAL = prove
 (`!x r c:real. &0 < x /\ &0 <= r /\ &0 <= c /\
                x pow 2 <= c * r rpow (&1 + &1 / &4) /\ r pow 2 <= x pow 3
                ==> x <= c pow 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(x:real) pow 2`; `c:real`; `r:real`; `&1 + &1 / &4`;
                `10`; `8`] ABC_APP_ERDOS_RPOW_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_TAC] THEN
  SUBGOAL_THEN `(x:real) * x pow 15 <= c pow 8 * x pow 15` MP_TAC THENL
   [REWRITE_TAC[REAL_RING `(x:real) * x pow 15 = (x pow 2) pow 8`] THEN
    TRANS_TAC REAL_LE_TRANS `(c:real) pow 8 * r pow 10` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN
    REWRITE_TAC[REAL_RING `(r:real) pow 10 = (r pow 2) pow 5`;
                REAL_RING `(x:real) pow 15 = (x pow 3) pow 5`] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE];
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_POW_LT]]);;

let ABC_APP_ERDOS_WOODS_REAL = prove
 (`!x r c:real. &0 < x /\ &0 <= r /\ r <= x /\ &0 <= c /\
                x pow 2 <= c * r rpow (&1 + &1 / &2)
                ==> x <= c pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(x:real) pow 2`; `c:real`; `r:real`; `&1 + &1 / &2`;
                `3`; `2`] ABC_APP_ERDOS_RPOW_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_TAC] THEN
  SUBGOAL_THEN `(x:real) * x pow 3 <= c pow 2 * x pow 3` MP_TAC THENL
   [REWRITE_TAC[REAL_RING `(x:real) * x pow 3 = (x pow 2) pow 2`] THEN
    TRANS_TAC REAL_LE_TRANS `(c:real) pow 2 * r pow 3` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_LE2];
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_POW_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Three consecutive powerful numbers.                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ERDOS_POWERFUL_RADICAL = prove
 (`!n. 0 < n /\
       (!i p. i <= 2 /\ prime p /\ p divides n + i ==> p EXP 2 divides n + i)
       ==> abc_radical(1 * (n * (n + 2)) * (n + 1) EXP 2) EXP 2
           <= (n + 1) EXP 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= 2 ==> abc_radical(n + i) EXP 2 <= n + i` MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_POWERFUL THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) THEN
                       MP_TAC(SPEC `2` th)) THEN
  REWRITE_TAC[ARITH; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `(abc_radical n * abc_radical(n + 2) * abc_radical(n + 1)) EXP 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXP_MONO_LE_IMP THEN REWRITE_TAC[MULT_CLAUSES] THEN
    TRANS_TAC LE_TRANS
     `abc_radical(n * (n + 2)) * abc_radical((n + 1) EXP 2)` THEN
    REWRITE_TAC[ABC_APP_RADICAL_MUL_LE; MULT_ASSOC] THEN
    MATCH_MP_TAC LE_MULT2 THEN
    REWRITE_TAC[ABC_APP_RADICAL_MUL_LE] THEN
    SIMP_TAC[ABC_APP_RADICAL_POW; ARITH_EQ; LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_EXP] THEN
  TRANS_TAC LE_TRANS `n * (n + 2) * (n + 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ARITH_TAC]);;

let ABC_APP_POWERFUL_TRIPLES = prove
 (`FINITE {n | 0 < n /\
               !i p. i <= 2 /\ prime p /\ p divides n + i
                     ==> p EXP 2 divides n + i}`,
  MP_TAC ABC_RATIONAL_REDUCTION THEN
  REWRITE_TAC[abc_conjecture] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &4:real`) THEN
  REWRITE_TAC[REAL_ARITH `&0:real < &1 / &4`] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `(cc:real) pow 8` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM; LE_0] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(n + 1):real <= cc pow 8` MP_TAC THENL
   [MATCH_MP_TAC ABC_APP_ERDOS_POWERFUL_REAL THEN
    EXISTS_TAC `&(abc_radical(1 * (n * (n + 2)) * (n + 1) EXP 2)):real` THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE; REAL_OF_NUM_LT;
                 ARITH_RULE `0 < n + 1`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_POW] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COPRIME_1; LT_MULT; ARITH_RULE `0 < 1`;
                      ARITH_RULE `0 < n + 2`; ARITH_RULE `0 < n + 1`;
                      LT_NZ; EXP_EQ_0; ADD_EQ_0; ARITH_EQ] THEN
      ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC ABC_APP_ERDOS_POWERFUL_RADICAL THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN SUBGOAL_THEN `n + 1 <= N` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      TRANS_TAC REAL_LE_TRANS `(cc:real) pow 8` THEN ASM_REWRITE_TAC[];
      ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Erdos-Woods for k = 2.                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ERDOS_WOODS_RADICAL = prove
 (`!x y. x < y /\
         (!i p. i <= 2 /\ prime p ==> (p divides x + i <=> p divides y + i))
         ==> abc_radical(1 * (y * (y + 2)) * (y + 1) EXP 2) <= y - x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_APP_RADICAL_LE_DIVISOR THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i. i <= 2 /\ p divides y + i` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p divides 1 * (y * (y + 2)) * (y + 1) EXP 2` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ADD_CLAUSES; LE_0];
      EXISTS_TAC `2` THEN ASM_REWRITE_TAC[LE_REFL];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p divides x + i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `y - x = (y + i) - (x + i)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]);;

let ABC_APP_ERDOS_WOODS = prove
 (`FINITE {(x,y) | x,y | 0 < x /\ x < y /\
                         !i p. i <= 2 /\ prime p
                               ==> (p divides x + i <=> p divides y + i)}`,
  MP_TAC ABC_RATIONAL_REDUCTION THEN
  REWRITE_TAC[abc_conjecture] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2:real`) THEN
  REWRITE_TAC[REAL_ARITH `&0:real < &1 / &2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `(cc:real) pow 2` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC ABC_APP_FINITE_BOX2 THEN EXISTS_TAC `N:num` THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(y + 1):real <= cc pow 2` MP_TAC THENL
   [MATCH_MP_TAC ABC_APP_ERDOS_WOODS_REAL THEN
    EXISTS_TAC `&(abc_radical(1 * (y * (y + 2)) * (y + 1) EXP 2)):real` THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE; REAL_OF_NUM_LT;
                 ARITH_RULE `0 < y + 1`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      TRANS_TAC LE_TRANS `y - x` THEN
      ASM_SIMP_TAC[ABC_APP_ERDOS_WOODS_RADICAL] THEN ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_POW] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COPRIME_1; LT_MULT; ARITH_RULE `0 < 1`;
                      ARITH_RULE `0 < y + 2`; ARITH_RULE `0 < y + 1`;
                      LT_NZ; EXP_EQ_0; ADD_EQ_0; ARITH_EQ] THEN
      ASM_ARITH_TAC];
    DISCH_TAC THEN SUBGOAL_THEN `y + 1 <= N` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      TRANS_TAC REAL_LE_TRANS `(cc:real) pow 2` THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]]);;

prioritize_real();;
prioritize_num();;
