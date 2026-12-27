(* ========================================================================= *)
(* Dirichlet L-functions on the whole complex plane, and their functional    *)
(* equation.                                                                 *)
(*                                                                           *)
(* dirichlet_lfunction d c s (Multivariate/zeta.ml) is the L-function of a   *)
(* sequence c of period d on the whole plane, and riemann_zeta the Riemann   *)
(* zeta function (the zeta function of 100/pnt.ml and of this directory).    *)
(* This file ties dirichlet_lfunction to the series dseries c s of           *)
(* Sieve/dseries.ml and Sieve/lfun.ml, and proves the functional equation    *)
(* for primitive characters.                                                 *)
(*                                                                           *)
(*   DIRICHLET_LFUNCTION_DSERIES_ABS: for c of period d > 0 and Re s > 1,    *)
(*     dirichlet_lfunction d c s = dseries c s                               *)
(* For a nonprincipal character c mod d:                                     *)
(*   HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL: dirichlet_lfunction    *)
(*     d c is entire                                                         *)
(*   DIRICHLET_LFUNCTION_DSERIES: it equals dseries c s for Re s > 0         *)
(* For a primitive character c mod q > 0, with tau = gauss_sum q c 1:        *)
(*   DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN: if c(q - 1) = 1 then      *)
(*       Gamma((1-s)/2) (q/pi)^((1-s)/2) tau L(1-s,cnj c)                    *)
(*         = sqrt q Gamma(s/2) (q/pi)^(s/2) L(s,c)                           *)
(*     for all s other than 0, -2, -4, ... and 1, 3, 5, ...                  *)
(*   DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD: if c(q - 1) = -1 then      *)
(*       Gamma((2-s)/2) (q/pi)^((2-s)/2) (-i tau) L(1-s,cnj c)               *)
(*         = sqrt q Gamma((s+1)/2) (q/pi)^((s+1)/2) L(s,c)                   *)
(*     for all s other than -1, -3, -5, ... and 2, 4, 6, ...                 *)
(* (the excluded s are poles of a gamma factor, where cgamma is 0 in HOL     *)
(* Light; q = 1 gives the Riemann zeta function again).                      *)
(*   DIRICHLET_CHARACTER_PARITY: c(q - 1) is 1 or -1; GAUSS_SUM_NONZERO.     *)
(* For a character c mod q > 0 and a character c' mod r, r | q, that agrees  *)
(* with c at the numbers coprime to q (such as the primitive character that  *)
(* induces c, PRIMITIVE_CHARACTER_EXISTS of Sieve/characters.ml):            *)
(*   DIRICHLET_LFUNCTION_INDUCED: for s other than 1,                        *)
(*       L(s,c) = prod_{p prime, p | q} (1 - c'(p) / p^s) L(s,c')            *)
(*   DIRICHLET_LFUNCTION_PRINCIPAL: for the principal character mod q,       *)
(*       L(s,chi_0) = prod_{p prime, p | q} (1 - 1 / p^s) zeta(s)            *)
(*   DIRICHLET_LFUNCTION_INDUCED_EQ_0, DIRICHLET_LFUNCTION_PRINCIPAL_EQ_0:   *)
(*     the zeros with Re s > 0 are the same (EULER_FACTOR_NONZERO)           *)
(* More generally DIRICHLET_LFUNCTION_EULER_FACTORS: removing the multiples  *)
(* of finitely many primes from a completely multiplicative periodic         *)
(* sequence multiplies its L-function by the Euler factors.                  *)
(* The zeros of the L-function of a nonprincipal character c mod q:          *)
(*   DIRICHLET_LFUNCTION_NONZERO: none with Re s >= 1 (LFUN_NONZERO_RE_GE_1  *)
(*     of Sieve/zerofree.ml)                                                 *)
(*   PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_EVEN, _ODD: for c primitive and *)
(*     Re s <= 0 the zeros are 0, -2, -4, ... if c(q - 1) = 1 and            *)
(*     -1, -3, -5, ... if c(q - 1) = -1.                                     *)
(*                                                                           *)
(* Method. Analytic continuation from Re s > 1 (ANALYTIC_CONTINUATION). The  *)
(* functional equations are those of even and odd periodic sequences in      *)
(* Multivariate/zeta_functional_equation.ml: the Gauss sums gauss_sum q c n  *)
(* are the cosine transform plus i times the sine transform of c             *)
(* (GAUSS_SUM_COS_SIN), one of the two vanishes by parity, and               *)
(* gauss_sum q c n = cnj(c n) gauss_sum q c 1 (GAUSS_SUM_SEPARABLE of        *)
(* Sieve/gauss.ml). DIRICHLET_CHARACTER_REFLECT: c(q - n) = c(q - 1) c(n).   *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 30 theorems of this file are kept.  *)

needs "Sieve/lfun.ml";;
needs "Sieve/gauss.ml";;
needs "Sieve/zerofree.ml";;
needs "Multivariate/zeta_functional_equation.ml";;

prioritize_num(); prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The series of Sieve/dseries.ml, and nonprincipal characters.              *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_LFUNCTION_DSERIES_ABS = prove
 (`!d c s. ~(d = 0) /\ (!n. c(n + d) = c n) /\ &1 < Re s
           ==> dirichlet_lfunction d c s = dseries c s`,
  ASM_SMT_TAC[dseries; INFSUM_UNIQUE; DIRICHLET_LFUNCTION_SUMS]);;

let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL = prove
 (`!d c t. dirichlet_character d c /\ ~(c = chi_0 d)
           ==> (dirichlet_lfunction d c) holomorphic_on t`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM;
    DIRICHLET_CHARACTER_ZEROSUM;
    DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]);;

let DIRICHLET_LFUNCTION_DSERIES = prove
 (`!d c s. dirichlet_character d c /\ ~(c = chi_0 d) /\ &0 < Re s
           ==> dirichlet_lfunction d c s = dseries c s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] THEN
  STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  SPEC_TAC(`s:complex`,`s:complex`) THEN
  SUBGOAL_THEN
   `!s. s IN {s | Re s > &0}
        ==> dirichlet_lfunction d c s - dseries c s = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[IN_ELIM_THM; real_gt]] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`{s | Re s > &1}`; `Cx(&2)`] THEN
  SIMP_TAC[OPEN_HALFSPACE_RE_GT; CONVEX_CONNECTED;
           CONVEX_HALFSPACE_RE_GT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[HOLOMORPHIC_ON_SUB;
     HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL; HOLOMORPHIC_LFUN];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[INTERIOR_LIMIT_POINT; INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT;
      RE_CX];
    ASM_SMT_TAC[COMPLEX_SUB_0;
      DIRICHLET_LFUNCTION_DSERIES_ABS; DIRICHLET_CHARACTER_PERIODIC;
      DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Gauss sums as cosine and sine transforms; the parity of a character.      *)
(* ------------------------------------------------------------------------- *)

let GAUSS_SUM_COS_SIN = prove
 (`!q c n. ~(q = 0) /\ (!m. c(m + q) = c m)
           ==> gauss_sum q c n =
               vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q))) +
               ii * vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. (c:num->complex) r * expi(&r * &n / &q) =
        c r * Cx(cos(&2 * pi * &r * &n / &q)) +
        ii * c r * Cx(sin(&2 * pi * &r * &n / &q))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[expi] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `Cx x * ii = ii * Cx x`] THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN] THEN
    SUBGOAL_THEN `&2 * (&r * &n / &q) * pi = &2 * pi * &r * &n / &q`
    SUBST1_TAC THENL [REAL_ARITH_TAC; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th; gauss_sum]) THEN
  ASM_REWRITE_TAC[NUMSEG_LT] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_RIGHT; ARITH_RULE `0 < q <=> ~(q = 0)`;
               ARITH_RULE `1 <= q <=> ~(q = 0)`] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = b ==> a + v = v + b`) THEN
  SUBGOAL_THEN `(c:num->complex) q = c 0` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * pi * &0 * &n / &q = &0 /\
    &2 * pi * &q * &n / &q = &(2 * n) * pi`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN UNDISCH_TAC `~(q = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[COS_0; SIN_0; COS_NPI; SIN_NPI; REAL_POW_NEG; EVEN_MULT;
                ARITH; REAL_POW_ONE]]);;

let DIRICHLET_CHARACTER_REFLECT = prove
 (`!q c n. dirichlet_character q c /\ ~(q = 0) /\ n <= q
           ==> c(q - n) = c(q - 1) * c n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    DIRICHLET_CHARACTER_CONG)) THEN
  SUBGOAL_THEN `((q - n) + n == (q - 1) * n + n) (mod q)` MP_TAC THENL
   [ASM_SIMP_TAC[SUB_ADD] THEN
    SUBGOAL_THEN `(q - 1) * n + n = q * n` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      CONV_TAC NUMBER_RULE];
    REWRITE_TAC[CONG_ADD_RCANCEL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation for primitive characters.                         *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN = prove
 (`!q c s.
      primitive_character q c /\ ~(q = 0) /\ c(q - 1) = Cx(&1) /\
      (!n. ~(s = --Cx(&(2 * n)))) /\ (!n. ~(s = Cx(&(2 * n + 1))))
      ==> cgamma((Cx(&1) - s) / Cx(&2)) *
          Cx(&q / pi) cpow ((Cx(&1) - s) / Cx(&2)) *
          gauss_sum q c 1 *
          dirichlet_lfunction q (\n. cnj(c n)) (Cx(&1) - s) =
          Cx(sqrt(&q)) * cgamma(s / Cx(&2)) *
          Cx(&q / pi) cpow (s / Cx(&2)) * dirichlet_lfunction q c s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN
   `(!n. (c:num->complex)(n + q) = c n) /\ (!n. n <= q ==> c(q - n) = c n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_PERIODIC; DIRICHLET_CHARACTER_REFLECT;
     COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `c:num->complex`;
    `\n. vsum(1..q) (\r. (c:num->complex) r *
                         Cx(cos(&2 * pi * &r * &n / &q)))`;
    `s:complex`] DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM DIRICHLET_LFUNCTION_LMUL] THEN
  MATCH_MP_TAC DIRICHLET_LFUNCTION_EQ THEN
  X_GEN_TAC `r:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `r:num`] GAUSS_SUM_COS_SIN) THEN
  ASM_SMT_TAC[EVEN_PERIODIC_SINE_SUM; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
    GAUSS_SUM_SEPARABLE; COMPLEX_MUL_SYM]);;

let DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD = prove
 (`!q c s.
      primitive_character q c /\ ~(q = 0) /\ c(q - 1) = --Cx(&1) /\
      (!n. ~(s = --Cx(&(2 * n + 1)))) /\ (!n. ~(s = Cx(&(2 * n + 2))))
      ==> cgamma((Cx(&2) - s) / Cx(&2)) *
          Cx(&q / pi) cpow ((Cx(&2) - s) / Cx(&2)) *
          (--ii * gauss_sum q c 1) *
          dirichlet_lfunction q (\n. cnj(c n)) (Cx(&1) - s) =
          Cx(sqrt(&q)) * cgamma((s + Cx(&1)) / Cx(&2)) *
          Cx(&q / pi) cpow ((s + Cx(&1)) / Cx(&2)) *
          dirichlet_lfunction q c s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [primitive_character]) THEN
  SUBGOAL_THEN
   `(!n. (c:num->complex)(n + q) = c n) /\
    (!n. n <= q ==> c(q - n) = --(c n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL DIRICHLET_CHARACTER_REFLECT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `c:num->complex`;
    `\n. vsum(1..q) (\r. (c:num->complex) r *
                         Cx(sin(&2 * pi * &r * &n / &q)))`;
    `s:complex`] DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM DIRICHLET_LFUNCTION_LMUL] THEN
  MATCH_MP_TAC DIRICHLET_LFUNCTION_EQ THEN
  X_GEN_TAC `r:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `r:num`] GAUSS_SUM_COS_SIN) THEN
  ASM_SIMP_TAC[ODD_PERIODIC_COSINE_SUM; COMPLEX_ADD_LID] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `r:num`] GAUSS_SUM_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN
  SPEC_TAC(`vsum(1..q) (\r'. (c:num->complex) r' *
                             Cx(sin(&2 * pi * &r' * &r / &q)))`,
           `b:complex`) THEN
  SPEC_TAC(`gauss_sum q c 1`,`t:complex`) THEN
  SPEC_TAC(`cnj((c:num->complex) r)`,`x:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The parity of a character; the Gauss sum of a primitive character is not  *)
(* zero.                                                                     *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_PARITY = prove
 (`!q c. dirichlet_character q c /\ ~(q = 0)
         ==> c(q - 1) = Cx(&1) \/ c(q - 1) = --Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `x * x = Cx(&1) ==> x = Cx(&1) \/ x = --Cx(&1)`) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP DIRICHLET_CHARACTER_EQ_1 th)]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    DIRICHLET_CHARACTER_CONG)) THEN
  UNDISCH_TAC `~(q = 0)` THEN SPEC_TAC(`q:num`,`q:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[SUC_SUB1] THEN DISCH_TAC THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC NUMBER_RULE);;

let GAUSS_SUM_NONZERO = prove
 (`!q c. primitive_character q c /\ ~(q = 0)
         ==> ~(gauss_sum q c 1 = Cx(&0))`,
  ASM_SMT_TAC[GAUSS_SUM_NORM; COMPLEX_NORM_0]);;

(* ------------------------------------------------------------------------- *)
(* Removing the multiples of finitely many primes from a completely          *)
(* multiplicative periodic sequence: Euler factors.                          *)
(* ------------------------------------------------------------------------- *)

let PERIODIC_DELETE_MULTIPLES = prove
 (`!c:num->complex r P.
        FINITE P /\ (!n. c(n + r) = c n)
        ==> !n. (if ?p. p IN P /\ p divides (n + r * nproduct P (\p. p))
                 then Cx(&0) else c(n + r * nproduct P (\p. p))) =
                (if ?p. p IN P /\ p divides n then Cx(&0) else c n)`,
  MESON_TAC[DIVIDES_LMUL; DIVIDES_NPRODUCT_ELEMENT; DIVIDES_ADD;
    DIVIDES_ADD_REVL; MULT_SYM; PERIODIC_OFFSET_MULT]);;

let DIRICHLET_LFUNCTION_EULER_FACTORS = prove
 (`!r c s P.
        ~(r = 0) /\ (!n. c(n + r) = c n) /\
        (!m n. c(m * n) = c m * c n) /\ ~(s = Cx(&1)) /\
        FINITE P /\ (!p. p IN P ==> prime p)
        ==> dirichlet_lfunction (r * nproduct P (\p. p))
              (\n. if ?p. p IN P /\ p divides n then Cx(&0) else c n) s =
            cproduct P (\p. Cx(&1) - c p / Cx(&p) cpow s) *
            dirichlet_lfunction r c s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`P:num->bool`,`P:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; CPRODUCT_CLAUSES; NOT_IN_EMPTY;
                MULT_CLAUSES; COMPLEX_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `P:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(?q. q IN P /\ q divides p)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; CPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `(\n. if ?q. q IN p INSERT P /\ q divides n then Cx(&0)
         else (c:num->complex) n) =
    (\n. if p divides n then Cx(&0)
         else if ?q. q IN P /\ q divides n then Cx(&0) else c n)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r * p * nproduct P (\p. p) = p * r * nproduct P (\p. p)`
  SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r * nproduct P (\p. p)`; `p:num`;
    `\n. if ?q. q IN P /\ q divides n then Cx(&0)
         else (c:num->complex) n`;
    `s:complex`] DIRICHLET_LFUNCTION_EULER_FACTOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
      MATCH_MP_TAC PERIODIC_DELETE_MULTIPLES THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN
       `(?q. q IN P /\ q divides p * n) <=> (?q. q IN P /\ q divides n)`
      SUBST1_TAC THENL
       [ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_LMUL]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* A character and a character of smaller modulus that induces it; the       *)
(* principal character and zeta.                                             *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_LFUNCTION_INDUCED = prove
 (`!q c r c' s.
        dirichlet_character q c /\ ~(q = 0) /\
        dirichlet_character r c' /\ r divides q /\
        (!n. coprime(n,q) ==> c n = c' n) /\ ~(s = Cx(&1))
        ==> dirichlet_lfunction q c s =
            cproduct {p | prime p /\ p divides q}
                     (\p. Cx(&1) - c' p / Cx(&p) cpow s) *
            dirichlet_lfunction r c' s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `c = \n. if ?p. p IN {p | prime p /\ p divides q} /\ p divides n
            then Cx(&0) else (c':num->complex) n`
  (LABEL_TAC "ceq") THENL
   [ASM_SMT_TAC[COPRIME_PRIME_EQ;
     DIRICHLET_CHARACTER_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides q}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_DIVISORS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN {p | prime p /\ p divides q} ==> prime p`
  ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `P = {p | prime p /\ p divides q}` THEN
  SUBGOAL_THEN
   `!n. (c:num->complex)(n + r * nproduct P (\p. p)) = c n`
  ASSUME_TAC THENL
   [USE_THEN "ceq" SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC PERIODIC_DELETE_MULTIPLES THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:num`; `c':num->complex`; `s:complex`; `P:num->bool`]
    DIRICHLET_LFUNCTION_EULER_FACTORS) THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_PERIODIC; DIRICHLET_CHARACTER_MUL;
    DIRICHLET_LFUNCTION_PERIOD; MULT_EQ_0; NPRODUCT_EQ_0; PRIME_0;
      DIVIDES_ZERO]);;

let DIRICHLET_LFUNCTION_PRINCIPAL = prove
 (`!q s. ~(q = 0) /\ ~(s = Cx(&1))
         ==> dirichlet_lfunction q (chi_0 q) s =
             cproduct {p | prime p /\ p divides q}
                      (\p. Cx(&1) - inv(Cx(&p) cpow s)) *
             riemann_zeta s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `chi_0 q`; `1`; `\n:num. Cx(&1)`; `s:complex`]
    DIRICHLET_LFUNCTION_INDUCED) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0; DIVIDES_1;
                  DIRICHLET_LFUNCTION_TRIVIAL; complex_div;
                  COMPLEX_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; chi_0; COPRIME_1;
    DIRICHLET_CHARACTER_CHI_0]);;

(* ------------------------------------------------------------------------- *)
(* The Euler factors do not vanish for Re s > 0, so the L-functions of a     *)
(* character and of a character inducing it have the same zeros there.       *)
(* ------------------------------------------------------------------------- *)

let EULER_FACTOR_NONZERO = prove
 (`!a p s. norm a <= &1 /\ 2 <= p /\ &0 < Re s
           ==> ~(Cx(&1) - a / Cx(&p) cpow s = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(a / Cx(&p) cpow s) < &1` MP_TAC THENL
   [ASM_SMT_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_EXP_LT_1;
     LOG_POS_LT; COMPLEX_NORM_DIV; REAL_LT_LDIV_EQ];
    ASM_SMT_TAC[COMPLEX_SUB_0; COMPLEX_NORM_CX]]);;

let DIRICHLET_LFUNCTION_INDUCED_EQ_0 = prove
 (`!q c r c' s.
        dirichlet_character q c /\ ~(q = 0) /\
        dirichlet_character r c' /\ r divides q /\
        (!n. coprime(n,q) ==> c n = c' n) /\ &0 < Re s /\ ~(s = Cx(&1))
        ==> (dirichlet_lfunction q c s = Cx(&0) <=>
             dirichlet_lfunction r c' s = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL DIRICHLET_LFUNCTION_INDUCED) THEN
  ASM_SMT_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; EULER_FACTOR_NONZERO;
    FINITE_PRIME_FACTORS; DIRICHLET_CHARACTER_NORM_LE; PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* Zeros with Re s > 0: the principal character and zeta.                    *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_LFUNCTION_PRINCIPAL_EQ_0 = prove
 (`!q s. ~(q = 0) /\ &0 < Re s /\ ~(s = Cx(&1))
         ==> (dirichlet_lfunction q (chi_0 q) s = Cx(&0) <=>
              riemann_zeta s = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `chi_0 q`; `1`; `\n:num. Cx(&1)`; `s:complex`]
    DIRICHLET_LFUNCTION_INDUCED_EQ_0) THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_CHI_0; DIVIDES_1;
    DIRICHLET_LFUNCTION_TRIVIAL; FUN_EQ_THM; chi_0; COPRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of the L-function of a nonprincipal character outside the       *)
(* critical strip: none with Re s >= 1, and for a primitive character only   *)
(* the trivial ones with Re s <= 0.                                          *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_LFUNCTION_NONZERO = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= Re s
           ==> ~(dirichlet_lfunction q c s = Cx(&0))`,
  ASM_SMT_TAC[LFUN_NONZERO_RE_GE_1; DIRICHLET_LFUNCTION_DSERIES]);;

let PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_EVEN = prove
 (`!q c s. primitive_character q c /\ 1 < q /\ c(q - 1) = Cx(&1) /\
           Re s <= &0
           ==> (dirichlet_lfunction q c s = Cx(&0) <=>
                ?n. s = --Cx(&(2 * n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character q c /\ ~(q = 0) /\ ~(q = 1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[primitive_character]; ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= q ==> (c:num->complex)(q - n) = c n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_REFLECT; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; COMPLEX_NEG_0;
        DIRICHLET_LFUNCTION_0_EVEN] THEN
      ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_REFL; complex_div;
        COMPLEX_MUL_LZERO; COMPLEX_NEG_0];
      ASM_SMT_TAC[DIRICHLET_LFUNCTION_NEG_EVEN]]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_EVEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cgamma((Cx(&1) - s) / Cx(&2)) = Cx(&0)) /\
    ~(Cx(&q / pi) cpow ((Cx(&1) - s) / Cx(&2)) = Cx(&0)) /\
    ~(gauss_sum q c 1 = Cx(&0)) /\
    ~(dirichlet_lfunction q (\n. cnj(c n)) (Cx(&1) - s) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CGAMMA_NONZERO_RE_POS; RE_DIV_CX; RE_SUB; RE_CX];
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_DIV_EQ_0; PI_NZ;
                      REAL_OF_NUM_EQ];
      MATCH_MP_TAC GAUSS_SUM_NONZERO THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[DIRICHLET_LFUNCTION_NONZERO; RE_SUB; RE_CX;
        PRIMITIVE_CHARACTER_CNJ; primitive_character;
        PRIMITIVE_CHARACTER_NONPRINCIPAL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ENTIRE]);;

let PRIMITIVE_CHARACTER_LFUNCTION_EQ_0_LEFT_ODD = prove
 (`!q c s. primitive_character q c /\ 1 < q /\ c(q - 1) = --Cx(&1) /\
           Re s <= &0
           ==> (dirichlet_lfunction q c s = Cx(&0) <=>
                ?n. s = --Cx(&(2 * n + 1)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character q c /\ ~(q = 0) /\ ~(q = 1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[primitive_character]; ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= q ==> (c:num->complex)(q - n) = --(c n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL DIRICHLET_CHARACTER_REFLECT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[DIRICHLET_LFUNCTION_NEG_ODD;
      DIRICHLET_CHARACTER_PERIODIC]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL DIRICHLET_CHARACTER_FUNCTIONAL_EQUATION_ODD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cgamma((Cx(&2) - s) / Cx(&2)) = Cx(&0)) /\
    ~(Cx(&q / pi) cpow ((Cx(&2) - s) / Cx(&2)) = Cx(&0)) /\
    ~(--ii * gauss_sum q c 1 = Cx(&0)) /\
    ~(dirichlet_lfunction q (\n. cnj(c n)) (Cx(&1) - s) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CGAMMA_NONZERO_RE_POS; RE_DIV_CX; RE_SUB; RE_CX];
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_DIV_EQ_0; PI_NZ;
                      REAL_OF_NUM_EQ];
      ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ; GAUSS_SUM_NONZERO];
      ASM_SMT_TAC[DIRICHLET_LFUNCTION_NONZERO; RE_SUB; RE_CX;
        PRIMITIVE_CHARACTER_CNJ; primitive_character;
        PRIMITIVE_CHARACTER_NONPRINCIPAL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ENTIRE]);;
