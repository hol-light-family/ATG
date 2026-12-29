(* ========================================================================= *)
(* Rational points on the curves x^p + y^q = 1 from                          *)
(* the abc conjecture.                                                       *)
(*                                                                           *)
(* ABC_APP_FERMAT_TYPE_CURVES: there are only finitely many (x,y,p,q) with   *)
(* x, y nonzero rationals, p, q >= 2, 1/p + 1/q + 1/max(p,q) < 1 and         *)
(* x^p + y^q = 1 (all exponents at once; for p = q this also follows from    *)
(* FLT). It is stated without the antecedent abc_conjecture (it is the       *)
(* theorem ABC_RATIONAL_REDUCTION, cited in ABC/abc_app_lib.ml).             *)
(* Literature: A. Granville and T. J. Tucker, Notices AMS 49 (2002),         *)
(* section 3; H. Darmon and A. Granville, Bull. LMS 27 (1995).               *)
(*                                                                           *)
(* Proof: write abs x = P/Q and abs y = R/D in lowest terms. Clearing        *)
(* denominators gives Q^p = D^q and a relation P^p + R^q = D^q,              *)
(* R^q + D^q = P^p or P^p + D^q = R^q (signed Fermat-Catalan), where         *)
(* D^q = Z^r with (Z,r) = (Q,p) if q <= p and (D,q) otherwise, so            *)
(* r = max(p,q). ABC_APP_FC_BOUND of Extras/abc_app_fermat_catalan.ml bounds *)
(* P^p, R^q and Q^p = D^q, hence P, Q, R, D; the exponents are bounded       *)
(* unless x or y is +-1, which the equation excludes (R^q = 2 or 0).         *)
(* - Auxiliary lemmas: ABC_APP_CURVES_RATIONAL_LOWEST (lowest terms),        *)
(*   ABC_APP_CURVES_POW, ABC_APP_CURVES_EQUATION, ABC_APP_CURVES_R1,         *)
(*   ABC_APP_CURVES_R2, ABC_APP_CURVES_INTEGRAL (the integral relation),     *)
(*   ABC_APP_CURVES_COPRIME, ABC_APP_CURVES_NOT_2,                           *)
(*   ABC_APP_CURVES_FINITE_RATS (finitely many +-P/Q with P, Q <= M).        *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/abc_app_fermat_catalan.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lowest terms and the integral relation.                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_CURVES_RATIONAL_LOWEST = prove
 (`!x:real. rational x /\ ~(x = &0)
            ==> ?P Q:num. ~(P = 0) /\ ~(Q = 0) /\ coprime(P,Q) /\
                          abs x = &P / &Q`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_ALT]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:num` (X_CHOOSE_THEN `q0:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`p0:num`; `q0:num`] GCD_COPRIME_EXISTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:num`; `Q:num`] THEN
  SPEC_TAC(`gcd(p0:num,q0)`,`g:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(g = 0) /\ ~(Q = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(q0 = 0)` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs x = &P / &Q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    UNDISCH_TAC `~(g = 0)` THEN UNDISCH_TAC `~(Q = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`P:num`; `Q:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `abs x = &0 / &Q` THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_ABS_ZERO] THEN CONV_TAC TAUT);;

let ABC_APP_CURVES_POW = prove
 (`!x:real p P Q:num.
        abs x = &P / &Q
        ==> x pow p = &(P EXP p) / &(Q EXP p) \/
            x pow p = --(&(P EXP p) / &(Q EXP p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(x pow p) = &(P EXP p) / &(Q EXP p)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_POW; REAL_POW_DIV; REAL_OF_NUM_POW];
    REAL_ARITH_TAC]);;

let ABC_APP_CURVES_EQUATION = prove
 (`!(u:real) (v:real) (A:num) (U:num) (B:num) (V:num).
        ~(U = 0) /\ ~(V = 0) /\
        (u = &A / &U \/ u = --(&A / &U)) /\
        (v = &B / &V \/ v = --(&B / &V)) /\ u + v = &1
        ==> A * V + B * U = U * V \/ A * V = U * V + B * U \/
            B * U = U * V + A * V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0 < &U * &V /\ &0 <= &A * &V /\ &0 <= &B * &U`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u * &U) * &V + (v * &V) * &U = &U * &V` MP_TAC THENL
   [UNDISCH_TAC `u + v = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u * &U = &A \/ u * &U = -- &A) /\ (v * &V = &B \/ v * &V = -- &B)`
  MP_TAC THENL
   [UNDISCH_TAC `~(U = 0)` THEN UNDISCH_TAC `~(V = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    UNDISCH_TAC `u = &A / &U \/ u = --(&A / &U)` THEN
    UNDISCH_TAC `v = &B / &V \/ v = --(&B / &V)` THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_MUL_LNEG];
    ALL_TAC] THEN
  SPEC_TAC(`u * &U`,`a:real`) THEN SPEC_TAC(`v * &V`,`b:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < &U * &V` THEN UNDISCH_TAC `&0 <= &A * &V` THEN
  UNDISCH_TAC `&0 <= &B * &U` THEN REAL_ARITH_TAC);;

let ABC_APP_CURVES_R1 = prove
 (`!A B U V:num.
        coprime(A,U) /\ coprime(B,V) /\
        (A * V + B * U = U * V \/ A * V = U * V + B * U \/
         B * U = U * V + A * V)
        ==> U = V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC NUMBER_RULE);;

let ABC_APP_CURVES_R2 = prove
 (`!A B U:num.
        ~(U = 0) /\
        (A * U + B * U = U * U \/ A * U = U * U + B * U \/
         B * U = U * U + A * U)
        ==> A + B = U \/ B + U = A \/ A + U = B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM RIGHT_ADD_DISTRIB; EQ_MULT_RCANCEL]) THEN
  ASM_ARITH_TAC);;

let ABC_APP_CURVES_INTEGRAL = prove
 (`!(x:real) (y:real) p q P Q R D:num.
        ~(Q = 0) /\ ~(D = 0) /\ coprime(P,Q) /\ coprime(R,D) /\
        abs x = &P / &Q /\ abs y = &R / &D /\ x pow p + y pow q = &1
        ==> Q EXP p = D EXP q /\
            (P EXP p + R EXP q = D EXP q \/ R EXP q + D EXP q = P EXP p \/
             P EXP p + D EXP q = R EXP q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x pow p`; `y pow q`; `P EXP p`; `Q EXP p`;
                `R EXP q`; `D EXP q`] ABC_APP_CURVES_EQUATION) THEN
  ASM_SIMP_TAC[ABC_APP_CURVES_POW; EXP_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Q EXP p = D EXP q` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_APP_CURVES_R1 THEN
    MAP_EVERY EXISTS_TAC [`P EXP p`; `R EXP q`] THEN
    ASM_REWRITE_TAC[COPRIME_EXP2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_APP_CURVES_R2 THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[]);;

let ABC_APP_CURVES_COPRIME = prove
 (`!A B U:num.
        coprime(A,U) /\ (A + B = U \/ B + U = A \/ A + U = B)
        ==> coprime(A,B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  CONV_TAC NUMBER_RULE);;

let ABC_APP_CURVES_NOT_2 = prove
 (`!n k:num. 2 <= k ==> ~(n EXP k = 2)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n <= 1` THENL
   [SUBGOAL_THEN `n = 0 \/ n = 1` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN UNDISCH_TAC `n EXP k = 2` THEN
    ASM_REWRITE_TAC[EXP_ZERO; EXP_ONE] THEN
    TRY COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 2 <= n EXP k` MP_TAC THENL
   [TRANS_TAC LE_TRANS `n EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_MONO_LE] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let ABC_APP_CURVES_FINITE_RATS = prove
 (`!M:num. FINITE {x:real | ?P Q:num. P <= M /\ Q <= M /\
                                     (x = &P / &Q \/ x = --(&P / &Q))}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\z:num#num. &(FST z) / &(SND z)) ((0..M) CROSS (0..M)) UNION
    IMAGE (\z:num#num. --(&(FST z) / &(SND z))) ((0..M) CROSS (0..M))` THEN
  SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE; EXISTS_PAIR_THM;
              IN_CROSS; IN_NUMSEG; LE_0; FST; SND] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The curves x^p + y^q = 1.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_FERMAT_TYPE_CURVES = prove
 (`FINITE {(x,y,p,q) | x,y,p,q |
          rational x /\ rational y /\ ~(x = &0) /\ ~(y = &0) /\
          2 <= p /\ 2 <= q /\ inv(&p) + inv(&q) + inv(&(MAX p q)) < &1 /\
          x pow p + y pow q = &1}`,
  X_CHOOSE_TAC `M:num` ABC_APP_FC_BOUND THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x:real | ?P Q:num. P <= M /\ Q <= M /\
                        (x = &P / &Q \/ x = --(&P / &Q))} CROSS
    {x:real | ?P Q:num. P <= M /\ Q <= M /\
                        (x = &P / &Q \/ x = --(&P / &Q))} CROSS
    (0..M) CROSS (0..M)` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC) THEN
    REWRITE_TAC[FINITE_NUMSEG; ABC_APP_CURVES_FINITE_RATS];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_CROSS; IN_NUMSEG; LE_0;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`; `p:num`; `q:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `x:real` ABC_APP_CURVES_RATIONAL_LOWEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num` (X_CHOOSE_THEN `Q:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `y:real` ABC_APP_CURVES_RATIONAL_LOWEST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num` (X_CHOOSE_THEN `D:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `p:num`; `q:num`; `P:num`; `Q:num`;
                `R:num`; `D:num`] ABC_APP_CURVES_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `?Z:num. ~(Z = 0) /\ Z EXP (MAX p q) = D EXP q`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAX] THEN COND_CASES_TAC THENL
     [EXISTS_TAC `D:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `Q:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(P EXP p,D EXP q)` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME `Q EXP p = D EXP q`)] THEN
    ASM_REWRITE_TAC[COPRIME_EXP2];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(P:num,R)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P EXP p`; `R EXP q`; `D EXP q`]
      ABC_APP_CURVES_COPRIME) THEN
    ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`P:num`; `R:num`; `Z:num`; `p:num`; `q:num`; `MAX p q`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LT_NZ] THEN REWRITE_TAC[MAX] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Q EXP p <= M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:num) <= M /\ (Q:num) <= M /\ (R:num) <= M /\ (D:num) <= M`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THENL
     [EXISTS_TAC `P EXP p`; EXISTS_TAC `Q EXP p`;
      EXISTS_TAC `R EXP q`; EXISTS_TAC `D EXP q`] THEN
    ASM_SIMP_TAC[ABC_APP_FC_LE_EXP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`P:num`; `Q:num`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs x = &P / &Q` THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`R:num`; `D:num`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs y = &R / &D` THEN REAL_ARITH_TAC;
    ASM_CASES_TAC `2 <= P` THENL
     [ASM_MESON_TAC[ABC_APP_FC_EXP_BOUND]; ALL_TAC] THEN
    ASM_CASES_TAC `2 <= Q` THENL
     [ASM_MESON_TAC[ABC_APP_FC_EXP_BOUND]; ALL_TAC] THEN
    SUBGOAL_THEN `P = 1 /\ Q = 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `D EXP q = 1` ASSUME_TAC THENL
     [UNDISCH_TAC `Q EXP p = D EXP q` THEN ASM_REWRITE_TAC[EXP_ONE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `P EXP p + R EXP q = D EXP q \/ R EXP q + D EXP q = P EXP p \/
      P EXP p + D EXP q = R EXP q` THEN
    ASM_REWRITE_TAC[EXP_ONE] THEN
    MP_TAC(SPECL [`R:num`; `q:num`] ABC_APP_CURVES_NOT_2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(R EXP q = 0)` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
    ARITH_TAC;
    ASM_CASES_TAC `2 <= R` THENL
     [ASM_MESON_TAC[ABC_APP_FC_EXP_BOUND]; ALL_TAC] THEN
    ASM_CASES_TAC `2 <= D` THENL
     [ASM_MESON_TAC[ABC_APP_FC_EXP_BOUND]; ALL_TAC] THEN
    SUBGOAL_THEN `R = 1 /\ D = 1` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `P EXP p + R EXP q = D EXP q \/ R EXP q + D EXP q = P EXP p \/
      P EXP p + D EXP q = R EXP q` THEN
    ASM_REWRITE_TAC[EXP_ONE] THEN
    MP_TAC(SPECL [`P:num`; `p:num`] ABC_APP_CURVES_NOT_2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(P EXP p = 0)` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
    ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
