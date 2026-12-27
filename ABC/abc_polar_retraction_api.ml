(* ========================================================================= *)
(* Using a retraction: the module identity                                   *)
(*   L (f(E) times g) = f times L g for                                      *)
(* homogeneous f, g through degree D (ABC_POLAR_RETRACTION_AEVAL_MUL),       *)
(* vanishing on monomials outside the box of caps                            *)
(* (ABC_POLAR_RETRACTION_KILL_SUPPORT), and for a triangular retraction the  *)
(* vanishing above the channel bound s * q * p EXP (s - 1)                   *)
(* (ABC_POLAR_TRI_RETRACTION_KILL_CHANNEL).                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_retraction.ml; f(E), the evaluation of f at the     *)
(*   family E, is poly_extend (k,poly_ring k vI) (poly_const k) E f          *)
(*   (as in ABC/abc_homogeneous.ml). The typing of E, f, g (polynomials on   *)
(*   the right variables) is explicit.                                       *)
(* - ABC_POLAR_TRI_RETRACTION_KILL_CHANNEL: the channel sum is the nsum      *)
(*   over h < s, the multi-index d of the support is any d with              *)
(*   ~(g d = &0) (the zero of integer_mod_ring p is &0).                     *)
(* Proofs. ABC_POLAR_RETRACTION_AEVAL_MUL is by                              *)
(* ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X on f (the step f = p X i uses the    *)
(* intertwining condition of abc_polar_retraction at E i and g);             *)
(* ABC_POLAR_RETRACTION_KILL_SUPPORT expands L g in the monomial basis       *)
(* (ABC_POLAR_EXTEND_LINEAR_EXPAND) and writes each                          *)
(* monomial with cap i <= d i as X i ^ cap i times a monomial                *)
(* (ABC_POLAR_RETRACTION_MONO_POW, _MONO_VAR, _POW_INDEP);                   *)
(* ABC_POLAR_TRI_RETRACTION_KILL_CHANNEL is                                  *)
(* ABC_POLAR_RETRACTION_KILL_SUPPORT with a bound on the channel sum.        *)
(* Helper: ABC_POLAR_RETRACTION_MUL_0R.                                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_retraction.ml";;
needs "ABC/abc_split_factor.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_POLAR_RETRACTION_POW_INDEP = prove
 (`!(k:K ring) (s:V->bool) t x n.
        ring_pow (poly_ring k s) x n = ring_pow (poly_ring k t) x n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; ABC_POLAR_POLY_RING_1; ABC_POLAR_POLY_RING_MUL]);;

let ABC_POLAR_RETRACTION_MONO_VAR = prove
 (`!(k:K ring) (m:V->num) i.
        FINITE(monomial_vars m)
        ==> poly_mul k (poly_var k i)
              (tr_mv_polynomial_monomial k m (ring_1 k)) =
            tr_mv_polynomial_monomial k (monomial_mul m (monomial_var i))
              (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_var k (i:V) =
    tr_mv_polynomial_monomial (k:K ring) (monomial_var i) (ring_1 k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_var; tr_mv_polynomial_monomial]; ALL_TAC] THEN
  SIMP_TAC[ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA; RING_1; RING_MUL_LID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MONOMIAL_MUL_SYM);;

let ABC_POLAR_RETRACTION_MONO_POW = prove
 (`!(k:K ring) (m:V->num) i c.
        FINITE(monomial_vars m)
        ==> poly_mul k (ring_pow (poly_ring k (:V)) (poly_var k i) c)
              (tr_mv_polynomial_monomial k m (ring_1 k)) =
            tr_mv_polynomial_monomial k (\j. m j + (if j = i then c else 0))
              (ring_1 k)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[POLY_RING_VAR_POW; GSYM tr_mv_polynomial_monomial;
    ABC_SPLIT_FACTOR_MONOMIAL_MUL_LEMMA; RING_1; RING_MUL_LID] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; monomial_mul] THEN ARITH_TAC);;

let ABC_POLAR_RETRACTION_MUL_0R = prove
 (`!(k:K ring) (s:V->bool) x.
        x IN ring_carrier(poly_ring k s) ==> poly_mul k x (poly_0 k) = poly_0 k`,
  ASM_SMT_TAC[RING_MUL_RZERO; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_RETRACTION_AEVAL_MUL = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) wI wJ E D cap L f g m n.
        abc_polar_retraction k vI vJ wI wJ E D cap L /\
        (!j. j IN vJ
             ==> E j IN ring_carrier(poly_ring k vI) /\
                 abc_is_weighted_homogeneous k wI (E j) (wJ j)) /\
        f IN ring_carrier(poly_ring k vJ) /\
        abc_is_weighted_homogeneous k wJ f m /\
        g IN ring_carrier(poly_ring k vI) /\
        abc_is_weighted_homogeneous k wI g n /\
        m + n <= D
        ==> L (poly_mul k
                 (poly_extend (k,poly_ring k vI) (poly_const k) E f) g) =
            poly_mul k f (L g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_retraction] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "lin") (CONJUNCTS_THEN2 (LABEL_TAC "one")
     (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "int")
       (LABEL_TAC "kill")))))
   (CONJUNCTS_THEN2 (LABEL_TAC "E") STRIP_ASSUME_TAC)) THEN
  USE_THEN "lin" (STRIP_ASSUME_TAC o REWRITE_RULE[abc_polar_poly_linear]) THEN
  ABBREV_TAC `ev = poly_extend (k,poly_ring k vI) (poly_const k)
                     (E:B->(A->num)->K)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k vJ,poly_ring (k:K ring) (vI:A->bool))
                      (ev:((B->num)->K)->((A->num)->K)) /\
    (!a. a IN ring_carrier k ==> ev (poly_const k a) = poly_const k a) /\
    (!i. i IN vJ ==> ev (poly_var k i) = E i)`
  MP_TAC THENL
   [EXPAND_TAC "ev" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST;
                 POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
              ABC_POLAR_POLY_RING_0; ABC_POLAR_POLY_RING_1;
              ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_MUL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `vJ:B->bool`; `wJ:B->num`;
    `\m (f:(B->num)->K). !n g.
        g IN ring_carrier(poly_ring k vI) /\
        abc_is_weighted_homogeneous k (wI:A->num) g n /\ m + n <= D
        ==> (L:((A->num)->K)->((B->num)->K))
              (poly_mul k ((ev:((B->num)->K)->((A->num)->K)) f) g) =
            poly_mul k f (L g)`] ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MUL_0; POLY_RING_IMP_POLYNOMIAL; ABC_POLAR_POLY_LINEAR_0];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:num`; `p:(B->num)->K`; `q:(B->num)->K`] THEN
    STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM(ISPECL [`k:K ring`; `vI:A->bool`] ABC_POLAR_POLY_RING_MUL);
      GSYM(ISPECL [`k:K ring`; `vI:A->bool`] ABC_POLAR_POLY_RING_ADD)] THEN
    ASM_SMT_TAC[RING_ADD_RDISTRIB; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_POLY_RING_ADD;
      ABC_POLAR_POLY_CLOSED];
    MAP_EVERY X_GEN_TAC [`d:num`; `p:(B->num)->K`; `i:B`] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ev:((B->num)->K)->((A->num)->K)) p IN ring_carrier(poly_ring k vI) /\
      (E:B->(A->num)->K) i IN ring_carrier(poly_ring k vI) /\
      (L:((A->num)->K)->((B->num)->K)) g' IN ring_carrier(poly_ring k vJ) /\
      abc_is_weighted_homogeneous k wI (poly_mul k (E i) g') (wJ i + n') /\
      d + (wJ i + n') <= D /\ wJ i + n' <= D`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM POLY_MUL_ASSOC; POLY_RING_IMP_POLYNOMIAL;
                 RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR;
                 ABC_POLAR_POLY_CLOSED]]);;

let ABC_POLAR_RETRACTION_KILL_SUPPORT = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) wI wJ E D cap L g.
        abc_polar_retraction k vI vJ wI wJ E D cap L /\
        g IN ring_carrier(poly_ring k vI) /\
        (!d. ~(g d = ring_0 k) ==> ?i. i IN vI /\ cap i <= d i)
        ==> L g = poly_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_retraction] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "lin") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "kill")))))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))) THEN
  USE_THEN "lin" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP
    (MATCH_MP (REWRITE_RULE[IMP_CONJ] ABC_POLAR_EXTEND_LINEAR_EXPAND) th))) THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vJ:B->bool`] ABC_POLAR_POLY_RING_0)] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `d:A->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(L:((A->num)->K)->((B->num)->K))
      (tr_mv_polynomial_monomial (k:K ring) (d:A->num) (ring_1 k)) =
    poly_0 k`
  SUBST1_TAC THENL
   [REMOVE_THEN "sup" (MP_TAC o SPEC `d:A->num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `monomial vI (d:A->num)` MP_TAC THENL
     [ASM_MESON_TAC[ABC_POLAR_POLY_SUPPORT_MONOMIAL];
      REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
    ABBREV_TAC
     `d' = \j:A. (d:A->num) j - (if j = i then (cap:A->num) i else 0)` THEN
    SUBGOAL_THEN `monomial_vars (d':A->num) SUBSET monomial_vars d`
    ASSUME_TAC THENL
     [EXPAND_TAC "d'" THEN REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_monomial (k:K ring) (d:A->num) (ring_1 k) =
      poly_mul k (ring_pow (poly_ring k vI) (poly_var k i) (cap i))
        (tr_mv_polynomial_monomial k d' (ring_1 k))`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ISPECL [`k:K ring`; `vI:A->bool`; `(:A)`]
        ABC_POLAR_RETRACTION_POW_INDEP] THEN
      ASM_SIMP_TAC[ABC_POLAR_RETRACTION_MONO_POW; FINITE_SUBSET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABC_POLAR_MONO_IN; monomial; FINITE_SUBSET];
    ASM_SMT_TAC[ABC_POLAR_POLY_RING_0; ABC_POLAR_RETRACTION_MUL_0R;
      POLY_CONST; POLY_MONOMIAL_IN_CARRIER]]);;

let ABC_POLAR_TRI_RETRACTION_KILL_CHANNEL = prove
 (`!(II:A->bool) (JJ:B->bool) p s E D q L i g.
        abc_polar_tri_retraction II JJ p s E D q L /\ i IN II /\
        g IN ring_carrier(poly_ring (integer_mod_ring p)
                                    (II CROSS {h | h < s})) /\
        (!d. ~(g d = &0)
             ==> s * q * p EXP (s - 1) <
                 nsum {h | h < s} (\h. d (i,h) * p EXP h))
        ==> L g = poly_0 (integer_mod_ring p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_tri_retraction] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hg")))) THEN
  MATCH_MP_TAC ABC_POLAR_RETRACTION_KILL_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`(II:A->bool) CROSS {h:num | h < s}`; `(JJ:B->bool) CROSS {h:num | h < s}`;
    `abc_polar_gen_weight p:A#num->num`; `abc_polar_gen_weight p:B#num->num`;
    `E:B#num->((A#num)->num)->int`; `D:num`; `abc_polar_gen_cap s p q:A#num->num`] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  X_GEN_TAC `d:A#num->num` THEN DISCH_TAC THEN
  REMOVE_THEN "hg" (MP_TAC o SPEC `d:A#num->num`) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_LT; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  TRANS_TAC LE_TRANS `nsum {h:num | h < s} (\h. q * p EXP (s - 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:A`; `h:num`]) THEN
    ASM_REWRITE_TAC[abc_polar_gen_cap; NOT_LE] THEN ASM_SMT_TAC[LE_MULT2;
      MULT_ASSOC; EXP_ADD];
    ASM_SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]);;
