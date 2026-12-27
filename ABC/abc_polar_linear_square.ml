(* ========================================================================= *)
(* Retraction in the square-free case: a normalized solution w of the cube   *)
(* recurrence gives a linear-form retraction with caps 2 (extend w from      *)
(* the square-free monomials by zero; ABC_POLAR_CUBE_SQUARE).                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_linear_recurrence.ml and                            *)
(*   ABC/abc_polar_retraction.ml; the integer matrix is cast into k by       *)
(*   ring_of_int.                                                            *)
(* Proof (internal definitions and lemmas of this file).                     *)
(* abc_polar_square_val k II w m is w on the 0/1 monomials over II, zero     *)
(* elsewhere, and abc_polar_square_ext k II JJ w g is the extension, the     *)
(* sum of g m * val m over the support of g. ABC_POLAR_SQUARE_EXT_LINEAR     *)
(* gives abc_polar_poly_linear (an instance of                               *)
(* ABC_POLAR_EXTEND_BASIS_LINEAR); _EXT_MONO and _VAL_HOMOG give L 1 = 1     *)
(* and the homogeneity; _VAL_EQUATION (the cube recurrence on one            *)
(* monomial) gives _EXT_LIN_MONO, and that gives _INTERTWINE, since two      *)
(* linear maps that agree on the monomials of the support agree              *)
(* (ABC_POLAR_EXTEND_LINEAR_EQ);                                             *)
(* ABC_POLAR_SQUARE_KILL_SUPPORT gives the killing of the squares of the     *)
(* variables. Further helpers: ABC_POLAR_MONO_MUL_VAR,                       *)
(* ABC_POLAR_POLY_MUL_0R, ABC_POLAR_POLY_CONST_1_MUL,                        *)
(* ABC_POLAR_RING_OF_INT_POLY, ABC_POLAR_SQUARE_EXT_SUPERSET, _VAL_IN,       *)
(* _WEIGHT_01, _COND_SUCC.                                                   *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_linear_recurrence.ml";;
needs "ABC/abc_polar_retraction.ml";;
needs "ABC/abc_polar_retraction_api.ml";;
needs "ABC/abc_polar_retraction_extend.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal definitions.                                                     *)
(* ------------------------------------------------------------------------- *)

let abc_polar_square_val = new_definition
 `abc_polar_square_val (k:K ring) (II:A->bool) (w:(A->bool)->(B->num)->K)
                       (m:A->num) =
        if (!i. m i <= 1) /\ monomial_vars m SUBSET II
        then w (monomial_vars m) else poly_0 k`;;

let abc_polar_square_ext = new_definition
 `abc_polar_square_ext (k:K ring) (II:A->bool) (JJ:B->bool)
                       (w:(A->bool)->(B->num)->K) (g:(A->num)->K) =
        ring_sum (poly_ring k JJ) {m | ~(g m = ring_0 k)}
          (\m. poly_mul k (poly_const k (g m)) (abc_polar_square_val k II w m))`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_SQUARE_VAL_IN = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) w m.
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring k JJ))
        ==> abc_polar_square_val k II w m IN ring_carrier(poly_ring k JJ)`,
  ASM_SMT_TAC[abc_polar_square_val; ABC_POLAR_POLY_CLOSED]);;

let ABC_POLAR_SQUARE_EXT_SUPERSET = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) w g TS.
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring k JJ)) /\
        (!m. ~(g m = ring_0 k) ==> m IN TS)
        ==> abc_polar_square_ext k II JJ w g =
            ring_sum (poly_ring k JJ) TS
              (\m. poly_mul k (poly_const k (g m))
                     (abc_polar_square_val k II w m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_square_ext] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
  ASM_SMT_TAC[RING_MUL_LZERO; ABC_POLAR_SQUARE_VAL_IN;
    ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0; poly_0]);;

let ABC_POLAR_SQUARE_EXT_MONO = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) w n a.
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring k JJ)) /\
        a IN ring_carrier k
        ==> abc_polar_square_ext k II JJ w (tr_mv_polynomial_monomial k n a) =
            poly_mul k (poly_const k a) (abc_polar_square_val k II w n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `II:A->bool`; `JJ:B->bool`;
                 `w:(A->bool)->(B->num)->K`;
                 `tr_mv_polynomial_monomial (k:K ring) (n:A->num) a`;
                 `{n:A->num}`] ABC_POLAR_SQUARE_EXT_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; IN_SING] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY;
    ABC_POLAR_POLY_CLOSED; ABC_POLAR_SQUARE_VAL_IN]);;

let ABC_POLAR_SQUARE_EXT_LINEAR = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) w.
        (!s. s SUBSET II ==> w s IN ring_carrier(poly_ring k JJ))
        ==> abc_polar_poly_linear k II JJ (abc_polar_square_ext k II JJ w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `II:A->bool`; `JJ:B->bool`;
                 `abc_polar_square_val (k:K ring) (II:A->bool)
                    (w:(A->bool)->(B->num)->K)`]
    ABC_POLAR_EXTEND_BASIS_LINEAR) THEN
  ASM_SIMP_TAC[ABC_POLAR_SQUARE_VAL_IN; GSYM abc_polar_square_ext; ETA_AX]);;

let ABC_POLAR_SQUARE_WEIGHT_01 = prove
 (`!m:A->num.
        (!i. m i <= 1) /\ FINITE(monomial_vars m)
        ==> abc_homogeneous_weight (\i. 1) m = CARD(monomial_vars m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_homogeneous_weight; MULT_CLAUSES] THEN
  TRANS_TAC EQ_TRANS `nsum (monomial_vars (m:A->num)) (\i. 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
    ASM_MESON_TAC[ARITH_RULE `m <= 1 /\ ~(m = 0) ==> m = 1`];
    ASM_SIMP_TAC[NSUM_CONST; MULT_CLAUSES]]);;

let ABC_POLAR_SQUARE_VAL_HOMOG = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w m.
        FINITE II /\ abc_polar_cube_solves k II JJ A D w
        ==> abc_is_weighted_homogeneous k (\j. 1)
              (abc_polar_square_val k II w m)
              (abc_homogeneous_weight (\i. 1) m)`,
  ASM_SMT_TAC[abc_polar_cube_solves; abc_polar_square_val;
    ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO; FINITE_SUBSET; ABC_POLAR_SQUARE_WEIGHT_01]);;

let ABC_POLAR_MONO_MUL_VAR = prove
 (`!(k:K ring) (m:V->num) i.
        FINITE(monomial_vars m)
        ==> poly_mul k (poly_var k i)
              (tr_mv_polynomial_monomial k m (ring_1 k)) =
            tr_mv_polynomial_monomial k (monomial_mul m (monomial_var i))
              (ring_1 k)`,
  MATCH_ACCEPT_TAC ABC_POLAR_RETRACTION_MONO_VAR);;

let ABC_POLAR_SQUARE_COND_SUCC = prove
 (`!(m:A->num) i.
        (!l. m l <= 1)
        ==> ((!l. monomial_mul m (monomial_var i) l <= 1) <=>
             ~(i IN monomial_vars m))`,
  REWRITE_TAC[monomial_mul; monomial_var; monomial_vars; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let ABC_POLAR_POLY_MUL_0R = prove
 (`!(k:K ring) (s:V->bool) x.
        x IN ring_carrier(poly_ring k s) ==> poly_mul k x (poly_0 k) = poly_0 k`,
  MATCH_ACCEPT_TAC ABC_POLAR_RETRACTION_MUL_0R);;

let ABC_POLAR_RING_OF_INT_POLY = prove
 (`!(k:K ring) (s:V->bool) n.
        ring_of_int (poly_ring k s) n = poly_const k (ring_of_int k n)`,
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (SPEC_ALL RING_HOMOMORPHISM_POLY_CONST)]);;

let ABC_POLAR_SQUARE_KILL_SUPPORT = prove
 (`!(k:K ring) (vs:V->bool) i g n.
        i IN vs /\ g IN ring_carrier(poly_ring k vs) /\
        ~(poly_mul k (ring_pow (poly_ring k vs) (poly_var k i) 2) g n =
          ring_0 k)
        ==> 2 <= n i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `poly_mul (k:K ring) (poly_var k (i:V)) g IN ring_carrier(poly_ring k vs)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2; POLY_VAR; ABC_POLAR_POLY_RING_MUL;
               GSYM POLY_MUL_ASSOC; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_IMP_POWERSERIES; POLY_RING_IMP_POLYNOMIAL;
               TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY] THEN
  ASM_SMT_TAC[monomial_div; monomial_var]);;

let ABC_POLAR_SQUARE_VAL_EQUATION = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w j m.
        FINITE II /\ abc_polar_cube_solves k II JJ A D w /\ j IN JJ /\
        abc_homogeneous_weight (\i. 1) m < D
        ==> ring_sum (poly_ring k JJ) II
              (\i. poly_mul k (poly_const k (ring_of_int k (A i j)))
                     (abc_polar_square_val k II w
                        (monomial_mul m (monomial_var i)))) =
            poly_mul k (poly_var k j) (abc_polar_square_val k II w m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[abc_polar_cube_solves] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wh") (LABEL_TAC "weq")) THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->K) s IN ring_carrier(poly_ring k JJ)`
  (LABEL_TAC "wc") THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(!i. (m:A->num) i <= 1) /\ monomial_vars m SUBSET II` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "m01") (LABEL_TAC "mII")) THEN
    SUBGOAL_THEN
     `!i. i IN II
          ==> abc_polar_square_val k II (w:(A->bool)->(B->num)->K)
                (monomial_mul m (monomial_var i)) =
              abc_polar_cube_lower (poly_ring k JJ) i w (monomial_vars m)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:A` THEN DISCH_TAC THEN
      REWRITE_TAC[abc_polar_square_val; ABC_POLAR_CUBE_LOWER_APPLY;
                  MONOMIAL_VARS_MUL; MONOMIAL_VARS_VAR; ABC_POLAR_POLY_RING_0] THEN
      USE_THEN "m01" (fun th ->
        REWRITE_TAC[MATCH_MP ABC_POLAR_SQUARE_COND_SUCC th]) THEN
      ASM_CASES_TAC `(i:A) IN monomial_vars m` THEN ASM_SIMP_TAC[UNION_SUBSET;
        SING_SUBSET] THEN
      AP_TERM_TAC THEN SET_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `abc_polar_cube_down (poly_ring k JJ) II (A:A->B->int) j
        (w:(A->bool)->(B->num)->K) (monomial_vars m)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ABC_POLAR_CUBE_DOWN_APPLY] THEN
      ASM_SMT_TAC[RING_SUM_EQ; ABC_POLAR_RING_OF_INT_POLY; ABC_POLAR_POLY_RING_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[abc_polar_square_val; ABC_POLAR_SQUARE_WEIGHT_01; FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:A->num. ~((!l. n l <= 1) /\ monomial_vars n SUBSET II)
               ==> abc_polar_square_val k II (w:(A->bool)->(B->num)->K) n =
                   poly_0 k`
  (LABEL_TAC "v0") THENL
   [SIMP_TAC[abc_polar_square_val]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:A. ~((!l. monomial_mul m (monomial_var i) l <= 1) /\
            monomial_vars (monomial_mul m (monomial_var i)) SUBSET II)`
  (LABEL_TAC "nc") THENL
   [ASM_SMT_TAC[MONOMIAL_VARS_MUL; monomial_mul];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `poly_mul k (poly_var k (j:B)) (poly_0 k) = poly_0 (k:K ring)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_POLY_MUL_0R THEN EXISTS_TAC `JJ:B->bool` THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_MUL_0R; ABC_POLAR_POLY_CLOSED; RING_OF_INT;
    ABC_POLAR_POLY_RING_0; RING_SUM_EQ_0]);;

let ABC_POLAR_POLY_CONST_1_MUL = prove
 (`!(k:K ring) (s:V->bool) x.
        x IN ring_carrier(poly_ring k s)
        ==> poly_mul k (poly_const k (ring_1 k)) x = x`,
  MESON_TAC[RING_MUL_LID; poly_1; ABC_POLAR_POLY_RING_MUL;
            ABC_POLAR_POLY_RING_1]);;

let ABC_POLAR_SQUARE_EXT_LIN_MONO = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w j m.
        FINITE II /\ abc_polar_cube_solves k II JJ A D w /\ j IN JJ /\
        monomial II m /\ abc_homogeneous_weight (\i. 1) m < D
        ==> abc_polar_square_ext k II JJ w
              (poly_mul k
                 (abc_polar_lin_form k II (\i j. ring_of_int k (A i j)) j)
                 (tr_mv_polynomial_monomial k m (ring_1 k))) =
            poly_mul k (poly_var k j) (abc_polar_square_val k II w m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->K) s IN ring_carrier(poly_ring k JJ)`
  ASSUME_TAC THENL [ASM_MESON_TAC[abc_polar_cube_solves]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_POLAR_SQUARE_EXT_LINEAR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_poly_linear]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  SUBGOAL_THEN
   `(!i. i IN II
         ==> tr_mv_polynomial_monomial k (monomial_mul m (monomial_var i))
               (ring_1 k) IN ring_carrier(poly_ring (k:K ring) (II:A->bool))) /\
    tr_mv_polynomial_monomial k (m:A->num) (ring_1 k) IN
    ring_carrier(poly_ring (k:K ring) (II:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1; MONOMIAL_VARS_MUL;
     MONOMIAL_VARS_VAR; FINITE_UNION; FINITE_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (k:K ring)
      (abc_polar_lin_form k II (\i j. ring_of_int k ((A:A->B->int) i j)) j)
      (tr_mv_polynomial_monomial k (m:A->num) (ring_1 k)) =
    ring_sum (poly_ring k II) II
      (\i. poly_mul k (poly_const k (ring_of_int k (A i j)))
             (tr_mv_polynomial_monomial k (monomial_mul m (monomial_var i))
                (ring_1 k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_polar_lin_form; GSYM(ISPECL [`k:K ring`;
      `II:A->bool`] ABC_POLAR_POLY_RING_MUL)] THEN
    ASM_SMT_TAC[RING_SUM_RMUL; RING_OF_INT; ABC_POLAR_POLY_CLOSED;
      RING_SUM_EQ; RING_MUL_ASSOC; ABC_POLAR_POLY_RING_MUL;
      ABC_POLAR_MONO_MUL_VAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_LINEAR_SUM; ABC_POLAR_POLY_CLOSED; RING_OF_INT;
    GSYM ABC_POLAR_SQUARE_VAL_EQUATION] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT; ABC_POLAR_SQUARE_EXT_MONO; RING_1] THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CONST_1_MUL; ABC_POLAR_SQUARE_VAL_IN]);;

let ABC_POLAR_SQUARE_INTERTWINE = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w j g d.
        FINITE II /\ abc_polar_cube_solves k II JJ A D w /\
        j IN JJ /\ g IN ring_carrier(poly_ring k II) /\
        abc_is_weighted_homogeneous k (\i. 1) g d /\ 1 + d <= D
        ==> abc_polar_square_ext k II JJ w
              (poly_mul k
                 (abc_polar_lin_form k II (\i j. ring_of_int k (A i j)) j) g) =
            poly_mul k (poly_var k j) (abc_polar_square_ext k II JJ w g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->K) s IN ring_carrier(poly_ring k JJ)`
  ASSUME_TAC THENL [ASM_MESON_TAC[abc_polar_cube_solves]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_POLAR_SQUARE_EXT_LINEAR) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `II:A->bool`; `JJ:B->bool`;
    `\g. abc_polar_square_ext (k:K ring) (II:A->bool) (JJ:B->bool) w
           (poly_mul k
              (abc_polar_lin_form k II
                 (\i j. ring_of_int k ((A:A->B->int) i j)) j) g)`;
    `\g. poly_mul (k:K ring) (poly_var k (j:B))
           (abc_polar_square_ext k (II:A->bool) JJ w g)`;
    `g:(A->num)->K`] ABC_POLAR_EXTEND_LINEAR_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_EXTEND_LINEAR_PRE_LMUL; abc_polar_lin_form;
      RING_SUM];
    ASM_SIMP_TAC[ABC_POLAR_EXTEND_LINEAR_POST_LMUL; ETA_AX; POLY_VAR];
    ALL_TAC] THEN
  X_GEN_TAC `m:A->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_SQUARE_EXT_MONO; RING_1] THEN
  ASM_SMT_TAC[ABC_POLAR_POLY_CONST_1_MUL; ABC_POLAR_SQUARE_VAL_IN;
    ABC_POLAR_SQUARE_EXT_LIN_MONO; ABC_POLAR_POLY_SUPPORT_MONOMIAL;
    abc_is_weighted_homogeneous]);;

let ABC_POLAR_CUBE_SQUARE = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->int) D w.
        FINITE II /\ abc_polar_cube_solves k II JJ A D w /\ w {} = poly_1 k
        ==> ?L. abc_polar_line_retraction k II JJ
                  (\i j. ring_of_int k (A i j)) D 2 L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s SUBSET II
        ==> (w:(A->bool)->(B->num)->K) s IN ring_carrier(poly_ring k JJ)`
  ASSUME_TAC THENL [ASM_MESON_TAC[abc_polar_cube_solves]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_POLAR_SQUARE_EXT_LINEAR) THEN
  EXISTS_TAC `abc_polar_square_ext (k:K ring) (II:A->bool) (JJ:B->bool) w` THEN
  ASM_REWRITE_TAC[abc_polar_line_retraction; abc_polar_retraction] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ABC_POLAR_EXTEND_MONO_ONE] THEN
    ASM_SIMP_TAC[ABC_POLAR_SQUARE_EXT_MONO; RING_1; abc_polar_square_val;
      MONOMIAL_VARS_1; EMPTY_SUBSET; monomial_1; LE_0; ABC_POLAR_POLY_CONST_1_MUL;
      ABC_POLAR_POLY_CLOSED];
    ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; abc_polar_square_ext;
      ABC_IS_WEIGHTED_HOMOGENEOUS_SUM; ABC_POLAR_POLY_CLOSED;
      ABC_POLAR_SQUARE_VAL_IN; ABC_HOMOGENEOUS_SMUL; abc_is_weighted_homogeneous;
      ABC_POLAR_SQUARE_VAL_HOMOG];
    ASM_SIMP_TAC[ABC_POLAR_SQUARE_INTERTWINE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[abc_polar_square_ext] THEN
    ABBREV_TAC `h = poly_mul k (ring_pow (poly_ring k II) (poly_var k i) 2)
                      (g:(A->num)->K)` THEN
    SUBGOAL_THEN `(h:(A->num)->K) IN ring_carrier(poly_ring k II)` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; RING_POW];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `JJ:B->bool`] ABC_POLAR_POLY_RING_0)] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `n:A->num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `abc_polar_square_val k II (w:(A->bool)->(B->num)->K) n =
      ring_0 (poly_ring k JJ)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[abc_polar_square_val; ABC_POLAR_POLY_RING_0;
       ABC_POLAR_SQUARE_KILL_SUPPORT];
      ASM_SIMP_TAC[ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_MUL_0R;
        ABC_POLAR_POLY_CLOSED; POLY_MONOMIAL_IN_CARRIER]]]);;
