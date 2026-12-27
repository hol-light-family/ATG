(* ========================================================================= *)
(* Beal's conjecture, signature (3,3,k): the normalized Eisenstein equation  *)
(* of a primitive solution of x^3 + y^3 = z^n, n a prime >= 5.               *)
(*                                                                           *)
(* The bound of the norm of a solution is the theorem                        *)
(* BEAL_TWOCUBES_BOUND_NORM of the bridge                                    *)
(* (Beal/beal_cyclic_twocubes_height.ml; proved there from the global        *)
(* inequality).                                                              *)
(*                                                                           *)
(* Encoding. The Eisenstein integers are imag_quadratic_integers 3, a        *)
(* subring of complex_ring (Baker/flt3.ml, Beal/pbeal_eisenstein.ml); omega  *)
(* is pbeal_zeta, the square root of -3 is pbeal_rho, the conjugation is     *)
(* cnj, the norm of al is the real number norm al pow 2, coprimality is      *)
(* ring_coprime (Bezout form: PBEAL_EIS_COPRIME), an integer s in the ring   *)
(* is Cx(real_of_int s).                                                     *)
(* - The solutions (data n, e, al, s) are given by the predicate             *)
(*   beal_twocubes_solution n e al s; membership of al in the ring is a      *)
(*   conjunct.                                                               *)
(* - X, Z, Y take the arguments they depend on: beal_twocubes_x n al,        *)
(*   beal_twocubes_z n e al, beal_twocubes_y n e al.                         *)
(* - The coordinates A, B of 2 al = A + B rho are beal_twocubes_a al =       *)
(*   2 Re al and beal_twocubes_b al = 2 Im al / sqrt 3 as integers           *)
(*   (int_of_real); they have their meaning for al in the ring               *)
(*   (BEAL_TWOCUBES_POLAR), so the lemmas on them carry that hypothesis.     *)
(* - BEAL_TWOCUBES_NEGATED, _CONJUGATE, _NORMALIZED, _EXISTS_SOLUTION keep n *)
(*   (and e) in the conclusion.                                              *)
(* - BEAL_TWOCUBES_NOT_ISUNIT takes as hypotheses on integers the four       *)
(*   conclusions of the splitting (PBEAL_TWOCUBE_SPLIT,                      *)
(*   BEAL_EISENSTEIN_SPLIT) that its proof uses, with the norm 1 put in;     *)
(*   BEAL_TWOCUBES_SEVEN takes the norm as an integer m.                     *)
(*                                                                           *)
(* The theorems: BEAL_TWOCUBES_ODD, _EQUATION, _COORDS (what A and B are),   *)
(* _POLAR, _POLAR_STAR, _CIRCLE, _OFF_DIAG (from                             *)
(* BEAL_EISENSTEIN_COPRIME_COORD), BEAL_TWOCUBES_NEGATED, _CONJUGATE,        *)
(* _NORMALIZED (from the two before it), _NOT_ISUNIT, _SEVEN,                *)
(* BEAL_TWOCUBES_EXISTS_SOLUTION (from BEAL_EISENSTEIN_SPLIT,                *)
(* BEAL_TWOCUBES_SEVEN, BEAL_TWOCUBES_NOT_ISUNIT), BEAL_TWOCUBES_PROD,       *)
(* _Q_POS, _COP_XZ.                                                          *)
(*                                                                           *)
(* The proofs (the lemmas for them have the prefix BEAL_TWOCUBES_DATA_).     *)
(* - BEAL_TWOCUBES_NEGATED, _CONJUGATE: the action on A and B comes from the *)
(*   uniqueness of the coordinates in the basis 1, rho                       *)
(*   (BEAL_TWOCUBES_DATA_AB_NEG, _AB_CNJ); the equation is a computation     *)
(*   with odd powers (BEAL_TWOCUBES_DATA_POW_NEG_ODD).                       *)
(* - BEAL_TWOCUBES_NOT_ISUNIT: the bound (x + y)^2 <= 4 (x^2 - x y + y^2) is *)
(*   used in the form BEAL_TWOCUBES_DATA_SMALL_SUM (x + y >= 4 contradicts   *)
(*   norm <= 3), which ends the case e = 1 (x + y >= 3^4) and the case       *)
(*   e = 0, s > 1 (x + y >= 2^5); for e = 0, s = 1 the argument is x y = 0.  *)
(* - BEAL_TWOCUBES_SEVEN: the coordinates u, v of al = u + v zeta are        *)
(*   coprime by BEAL_EISENSTEIN_COPRIME_COORD; then                          *)
(*   BEAL_TWOCUBES_DATA_SEVEN_INT, the 25 cases abs u, abs v <= 2.           *)
(*                                                                           *)
(* Used in Beal/beal_twocubes_factor.ml (BEAL_TWOCUBES_SPARSE),              *)
(* Beal/beal_twocubes_finite.ml (BEAL_TWOCUBES_IMPOSSIBLE),                  *)
(* Beal/beal_twocubes_main.ml (BEAL_TWOCUBES_EXCLUDE, _EXCLUDE33K) and       *)
(* Beal/beal_cyclic_twocubes_height.ml (BEAL_TWOCUBES_BOUND_NORM, from       *)
(* BEAL_TWOCUBES_EQUATION, _PROD, _Q_POS, _COP_XZ).                          *)
(* Priority: num (integer and real quantities are annotated or forced by     *)
(* the operations).                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 31 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_twocube.ml";;
needs "Beal/beal_eisenstein_twocube.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The solutions of the normalized Eisenstein equation.                      *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_solution = new_definition
 `beal_twocubes_solution (n:num) (e:num) (al:complex) (s:int) <=>
        prime n /\ 5 <= n /\ (e = 0 \/ e = 1) /\
        al IN ring_carrier(imag_quadratic_integers 3) /\
        &7 <= norm al pow 2 /\
        ring_coprime (imag_quadratic_integers 3) (al,cnj al) /\
        ~(s = &0) /\
        pbeal_rho pow e * (al pow n + (--Cx(&1)) pow e * cnj(al pow n)) =
        --(Cx(&3) pow (e * (n - 1)) * Cx(real_of_int s) pow n)`;;

(* ------------------------------------------------------------------------- *)
(* The three terms X = al^n, Z = (-1)^e cnj X, Y = X + Z and the coordinates *)
(* A, B of 2 al = A + B rho.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_x = new_definition
 `beal_twocubes_x (n:num) (al:complex) = al pow n`;;

let beal_twocubes_z = new_definition
 `beal_twocubes_z (n:num) (e:num) (al:complex) =
        (--Cx(&1)) pow e * cnj(beal_twocubes_x n al)`;;

let beal_twocubes_y = new_definition
 `beal_twocubes_y (n:num) (e:num) (al:complex) =
        beal_twocubes_x n al + beal_twocubes_z n e al`;;

let beal_twocubes_a = new_definition
 `beal_twocubes_a (al:complex) = int_of_real(&2 * Re al)`;;

let beal_twocubes_b = new_definition
 `beal_twocubes_b (al:complex) = int_of_real(&2 * Im al / sqrt(&3))`;;

(* ------------------------------------------------------------------------- *)
(* The exponent is odd; the equation in terms of Y.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_ODD = prove
 (`!n e al s. beal_twocubes_solution n e al s ==> ODD n`,
  ASM_SMT_TAC[beal_twocubes_solution; PRIME_ODD]);;

let BEAL_TWOCUBES_EQUATION = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> pbeal_rho pow e * beal_twocubes_y n e al =
            --(Cx(&3) pow (e * (n - 1)) * Cx(real_of_int s) pow n)`,
  ASM_SMT_TAC[beal_twocubes_solution; beal_twocubes_y; beal_twocubes_z;
    beal_twocubes_x]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates A and B: 2 al = A + B rho, 2 cnj al = A - B rho,          *)
(* A^2 + 3 B^2 = 4 N(al), and A is not B for a solution. The first lemma     *)
(* collects what A and B are: integers a, d with 2 al = a + d rho, trace a,  *)
(* al - cnj al = d rho, 4 N(al) = a^2 + 3 d^2 (PBEAL_EIS_COORDS).            *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_COORDS = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> ?(a:int) (d:int).
               beal_twocubes_a al = a /\ beal_twocubes_b al = d /\
               Cx(&2) * al =
               Cx(real_of_int a) + Cx(real_of_int d) * pbeal_rho /\
               al + cnj al = Cx(real_of_int a) /\
               al - cnj al = Cx(real_of_int d) * pbeal_rho /\
               &4 * norm al pow 2 = real_of_int(a pow 2 + &3 * d pow 2)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP PBEAL_EIS_COORDS) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_twocubes_a; beal_twocubes_b] THEN
  UNDISCH_TAC
   `Cx(&2) * al = Cx(real_of_int a) + Cx(real_of_int d) * pbeal_rho` THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th)) THEN
  REWRITE_TAC[PBEAL_EIS_RHO_II; RE_MUL_CX; IM_MUL_CX; RE_ADD; IM_ADD; RE_CX;
    IM_CX; RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_MUL_RZERO; REAL_ADD_RID;
    REAL_ADD_LID; REAL_ARITH `&2 * x / y = (&2 * x) / y`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(real_of_int d * sqrt(&3)) / sqrt(&3) = real_of_int d`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD `~(s = &0) ==> (x * s) / s = x`) THEN
    REWRITE_TAC[SQRT_EQ_0] THEN REAL_ARITH_TAC;
    REWRITE_TAC[int_abstr]]);;

let BEAL_TWOCUBES_POLAR = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> Cx(real_of_int(beal_twocubes_a al)) +
            Cx(real_of_int(beal_twocubes_b al)) * pbeal_rho =
            Cx(&2) * al`,
  ASM_SMT_TAC[BEAL_TWOCUBES_COORDS]);;

let BEAL_TWOCUBES_POLAR_STAR = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> Cx(real_of_int(beal_twocubes_a al)) -
            Cx(real_of_int(beal_twocubes_b al)) * pbeal_rho =
            Cx(&2) * cnj al`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_TWOCUBES_COORDS) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl))) THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_TWOCUBES_CIRCLE = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> real_of_int(beal_twocubes_a al pow 2 +
                        &3 * beal_twocubes_b al pow 2) =
            &4 * norm al pow 2`,
  ASM_SMT_TAC[BEAL_TWOCUBES_COORDS]);;

let BEAL_TWOCUBES_OFF_DIAG = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> ~(beal_twocubes_a al = beal_twocubes_b al)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_solution] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_TWOCUBES_COORDS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`al:complex`; `d:int`; `d:int`]
    BEAL_EISENSTEIN_COPRIME_COORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `Cx(&2) * al = Cx(real_of_int d) + Cx(real_of_int d) * pbeal_rho` THEN
    REWRITE_TAC[PBEAL_EIS_RHO_ZETA_ALT] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!d:int. coprime(d,d) ==> d divides &1`)) THEN
  ASM_SMT_TAC[INT_DIVIDES_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Negation and conjugation of a solution; a solution with A, B >= 0.        *)
(* ------------------------------------------------------------------------- *)

(* The action of negation and of conjugation on the coordinates A, B (from   *)
(* the uniqueness of the coordinates in the basis 1, rho), and odd powers.   *)

let BEAL_TWOCUBES_DATA_AB_NEG = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> beal_twocubes_a(--al) = --beal_twocubes_a al /\
            beal_twocubes_b(--al) = --beal_twocubes_b al`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_POLAR) THEN
  MP_TAC(SPEC `--al:complex` BEAL_TWOCUBES_POLAR) THEN
  ASM_REWRITE_TAC[PBEAL_EIS_NEG_IN] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`real_of_int(beal_twocubes_a(--al))`;
    `real_of_int(beal_twocubes_b(--al))`;
    `real_of_int(--beal_twocubes_a al)`;
    `real_of_int(--beal_twocubes_b al)`] PBEAL_EIS_RHO_COORDS) THEN
  REWRITE_TAC[GSYM int_eq] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

let BEAL_TWOCUBES_DATA_AB_CNJ = prove
 (`!al. al IN ring_carrier(imag_quadratic_integers 3)
        ==> beal_twocubes_a(cnj al) = beal_twocubes_a al /\
            beal_twocubes_b(cnj al) = --beal_twocubes_b al`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_POLAR_STAR) THEN
  MP_TAC(SPEC `cnj al` BEAL_TWOCUBES_POLAR) THEN
  ASM_REWRITE_TAC[PBEAL_EIS_CNJ_IN] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`real_of_int(beal_twocubes_a(cnj al))`;
    `real_of_int(beal_twocubes_b(cnj al))`;
    `real_of_int(beal_twocubes_a al)`;
    `real_of_int(--beal_twocubes_b al)`] PBEAL_EIS_RHO_COORDS) THEN
  REWRITE_TAC[GSYM int_eq] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_neg_th; CX_NEG] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

let BEAL_TWOCUBES_DATA_POW_NEG_ODD = prove
 (`!n (x:complex). ODD n ==> (--x) pow n = --(x pow n)`,
  SIMP_TAC[COMPLEX_POW_NEG; GSYM NOT_ODD]);;

let BEAL_TWOCUBES_NEGATED = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> beal_twocubes_solution n e (--al) (--s) /\
            beal_twocubes_a(--al) = --beal_twocubes_a al /\
            beal_twocubes_b(--al) = --beal_twocubes_b al`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_ODD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_twocubes_solution]) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_SIMP_TAC[BEAL_TWOCUBES_DATA_AB_NEG; beal_twocubes_solution;
    PBEAL_EIS_NEG_IN; NORM_NEG; CNJ_NEG; PBEAL_EIS_COPRIME_NEG; INT_NEG_EQ_0;
    BEAL_TWOCUBES_DATA_POW_NEG_ODD; int_neg_th; CX_NEG] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
   [`cnj((al:complex) pow n)`; `(al:complex) pow n`; `pbeal_rho pow e`;
    `(--Cx(&1)) pow e`; `Cx(&3) pow (e * (n - 1))`;
    `Cx(real_of_int s) pow n`] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_TWOCUBES_CONJUGATE = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> beal_twocubes_solution n e (cnj al) ((-- &1) pow e * s) /\
            beal_twocubes_a(cnj al) = beal_twocubes_a al /\
            beal_twocubes_b(cnj al) = --beal_twocubes_b al`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_ODD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_twocubes_solution]) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_SIMP_TAC[BEAL_TWOCUBES_DATA_AB_CNJ; beal_twocubes_solution;
    PBEAL_EIS_CNJ_IN; COMPLEX_NORM_CNJ; CNJ_CNJ] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[PBEAL_EIS_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[complex_pow; COMPLEX_POW_1; INT_POW; INT_POW_1; MULT_CLAUSES;
               INT_MUL_LID; INT_MUL_LNEG; COMPLEX_MUL_LID; CNJ_POW; CNJ_CNJ;
               int_neg_th; CX_NEG; BEAL_TWOCUBES_DATA_POW_NEG_ODD] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
   [`cnj al pow n`; `(al:complex) pow n`;
    `Cx(&3) pow (n - 1)`; `Cx(real_of_int s) pow n`] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_TWOCUBES_NORMALIZED = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> ?al' s'. beal_twocubes_solution n e al' s' /\
                     &0 <= beal_twocubes_a al' /\
                     &0 <= beal_twocubes_b al'`,
  ASM_SMT_TAC[BEAL_TWOCUBES_NEGATED; BEAL_TWOCUBES_CONJUGATE]);;

(* ------------------------------------------------------------------------- *)
(* The norm 1 is excluded; a norm prime to 3 and other than 1 is at least    *)
(* 7; the existence of a solution.                                           *)
(* ------------------------------------------------------------------------- *)

(* A sum x + y >= 4 is too large for the norm x^2 - x y + y^2 <= 3 (as       *)
(* (x + y)^2 <= 4 (x^2 - x y + y^2)).                                        *)

let BEAL_TWOCUBES_DATA_SMALL_SUM = prove
 (`!x y:int. &4 <= x + y /\ x pow 2 - x * y + y pow 2 <= &3 ==> F`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `x - y:int` INT_LE_SQUARE) THEN
  MP_TAC(SPEC `x + y - &4:int` INT_LE_SQUARE) THEN
  INT_ARITH_TAC);;

let BEAL_TWOCUBES_NOT_ISUNIT = prove
 (`!(x:int) (y:int) (s:int) n e.
        5 <= n /\ ~(x = &0) /\ ~(y = &0) /\ e <= 1 /\ &0 < s /\
        x + y = &3 pow (e * (n - 1)) * s pow n /\
        x pow 2 - x * y + y pow 2 = &3 pow e
        ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `e <= 1 <=> e = 0 \/ e = 1`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; INT_POW; INT_POW_1;
                              INT_MUL_LID]) THENL
   [ASM_CASES_TAC `s:int = &1` THENL
     [ASM_SMT_TAC[INT_POW_ONE; INT_ENTIRE];
      MP_TAC(SPEC_ALL BEAL_TWOCUBES_DATA_SMALL_SUM) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      TRANS_TAC INT_LE_TRANS `(&2:int) pow 5` THEN
      CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      TRANS_TAC INT_LE_TRANS `(&2:int) pow n` THEN
      ASM_SMT_TAC[INT_POW_MONO; INT_POW_LE2]];
    MP_TAC(SPEC_ALL BEAL_TWOCUBES_DATA_SMALL_SUM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    TRANS_TAC INT_LE_TRANS `(&3:int) pow 4 * &1` THEN
    CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC INT_LE_MUL2 THEN CONV_TAC INT_REDUCE_CONV THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`4`; `n - 1`; `&3:int`] INT_POW_MONO) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[INT_POW_LE_1]]]);;

(* The norm form u^2 - u v + v^2 at coprime u, v: a value prime to 3 and     *)
(* other than 1 is at least 7 (the 25 cases abs u, abs v <= 2).              *)

let BEAL_TWOCUBES_DATA_SEVEN_INT = prove
 (`!u v:int.
        coprime(u,v) /\ coprime(u pow 2 - u * v + v pow 2,&3) /\
        ~(u pow 2 - u * v + v pow 2 = &1)
        ==> &7 <= u pow 2 - u * v + v pow 2`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `&7:int <= u pow 2 - u * v + v pow 2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(u:int) <= &2 /\ abs(v:int) <= &2` MP_TAC THENL
   [REWRITE_TAC[INT_ARITH `abs(x:int) <= &2 <=> ~(abs(&3) <= abs x)`;
                INT_LE_SQUARE_ABS] THEN
    MP_TAC(SPEC `u - &2 * v:int` INT_LE_SQUARE) THEN
    MP_TAC(SPEC `v - &2 * u:int` INT_LE_SQUARE) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN
   (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (INT_ARITH
     `abs(x:int) <= &2
      ==> x = &0 \/ x = &1 \/ x = -- &1 \/ x = &2 \/ x = -- &2`))) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_COPRIME_LNEG; INT_COPRIME_RNEG; GSYM num_coprime] THEN
  CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN REWRITE_TAC[]);;

let BEAL_TWOCUBES_SEVEN = prove
 (`!al (m:int).
        al IN ring_carrier(imag_quadratic_integers 3) /\
        ring_coprime (imag_quadratic_integers 3) (al,cnj al) /\
        real_of_int m = norm al pow 2 /\
        coprime(m,&3) /\ ~(m = &1)
        ==> &7 <= m`,
  ASM_SMT_TAC[PBEAL_EIS_IN_ZETA; BEAL_EISENSTEIN_COPRIME_COORD;
    PBEAL_EIS_NORM_ZETA_INT; BEAL_TWOCUBES_DATA_SEVEN_INT]);;

let BEAL_TWOCUBES_EXISTS_SOLUTION = prove
 (`!(x:int) (y:int) (z:int) n.
        prime n /\ 5 <= n /\ ~(x = &0) /\ ~(y = &0) /\ &0 < z /\
        coprime(x,y) /\ x pow 3 + y pow 3 = z pow n
        ==> ?e al s. beal_twocubes_solution n e al s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ODD n /\ ~(3 divides n)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_ODD];
      DISCH_TAC THEN
      MP_TAC(SPECL [`3`; `n:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
      UNDISCH_TAC `5 <= n` THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_EISENSTEIN_SPLIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `b:complex`; `s:int`] THEN
  REWRITE_TAC[beal_twocubes_solution] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `e <= 1` THEN ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SMT_TAC[BEAL_TWOCUBES_SEVEN;
      BEAL_TWOCUBES_NOT_ISUNIT; INT_POW_ONE];
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `&0:int < s` THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`real_of_int x`; `real_of_int y`]
      PBEAL_EIS_TWOCUBE_TRACE) THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_POW; PBEAL_EIS_RHO_CNJ; GSYM int_add_th;
      int_mul_th; int_pow_th; int_of_num_th; CX_MUL; CX_POW;
      COMPLEX_RING `--pbeal_rho = --Cx(&1) * pbeal_rho`; COMPLEX_POW_MUL] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
     [`(b:complex) pow n`; `cnj b pow n`; `pbeal_rho pow e`;
      `(--Cx(&1)) pow e`; `Cx(&3) pow (e * (n - 1))`;
      `Cx(real_of_int s) pow n`] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The product X Z; the norm is positive; X and Z are coprime.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_PROD = prove
 (`!n e al.
        beal_twocubes_x n al * beal_twocubes_z n e al =
        Cx((-- &1) pow e * (norm al pow 2) pow n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_twocubes_x; beal_twocubes_z; CX_MUL; CX_POW; CX_NEG] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c = b * (a * c):complex`] THEN
  ASM_SMT_TAC[COMPLEX_MUL_CNJ; COMPLEX_NORM_POW; CX_POW; COMPLEX_POW_POW]);;

let BEAL_TWOCUBES_Q_POS = prove
 (`!n e al s. beal_twocubes_solution n e al s ==> &0 < norm al pow 2`,
  ASM_SMT_TAC[beal_twocubes_solution]);;

let BEAL_TWOCUBES_COP_XZ = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> ring_coprime (imag_quadratic_integers 3)
              (beal_twocubes_x n al,beal_twocubes_z n e al)`,
  ASM_SMT_TAC[beal_twocubes_solution; beal_twocubes_x; beal_twocubes_z;
    complex_pow; COMPLEX_POW_1; COMPLEX_MUL_LID; COMPLEX_MUL_LNEG;
    PBEAL_EIS_COPRIME_NEG; CNJ_POW; PBEAL_EIS_COPRIME_POW]);;
