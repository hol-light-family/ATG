(* ========================================================================= *)
(* Pushing distributions along the encoding: the transpose of the pullback   *)
(* on the test distributions, abc_polar_image k p s II JJ A x (the           *)
(* distribution on the channel variables representing f |-> coefficient of   *)
(* abc_polar_tests p x in abc_polar_pull k p s JJ A f), its homogeneity, its *)
(* linear part (the encoding matrix), and the substitution formula           *)
(* pair u (pull f) = pair u' f, u' the polynomial u with the images          *)
(* substituted for its variables (ABC_POLAR_PAIR_PULL).                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_dual_witt_action.ml and ABC/abc_polar_dual_pull.ml: *)
(*   the channel variables are II CROSS (h < s), II:A->bool, the source      *)
(*   variables JJ CROSS (h < s), JJ:B->bool (hypotheses FINITE II, FINITE JJ *)
(*   where needed).                                                          *)
(* - In the formulas of this comment wlower II is abc_polar_wlower k p s II, *)
(*   pair its pairing abc_polar_action_pair (for II or JJ, as the types      *)
(*   say), pull is abc_polar_pull k p s JJ A, tests is abc_polar_tests p,    *)
(*   wt p is abc_witt_wt p, and (h < s) is the set {h | h < s}.              *)
(* - abc_polar_additive k p x is the power X (i,0) ^ (p ^ h) of a variable,  *)
(*   where x = (i,h) (poly_pow).                                             *)
(* - abc_polar_image k p s II JJ A x, a response of the flipped pairing (a   *)
(*   choice), is abc_polar_perfect_on_response of the pairing \y u. pair u y *)
(*   on the range of weights <= wt p x and the functional                    *)
(*   f |-> pull f (tests x). That it is a polynomial on II CROSS (h < s) is  *)
(*   ABC_POLAR_IMAGE_IN. The substitution of the images for the variables of *)
(*   u is poly_extend into poly_ring k (II CROSS (h < s)).                   *)
(* - The hypotheses on k, p and s are those of                               *)
(*   ABC/abc_polar_dual_witt_action.ml (field k, ring_char k = p, prime p,   *)
(*   ~(p = 2), ~(s = 0)); multi-indices and slots range over the variable    *)
(*   sets.                                                                   *)
(* - Lemmas, reusable: ABC_POLAR_PUSH_POLY_INDUCT (induction over            *)
(*   poly_ring k vs by constants, sums and products with a variable),        *)
(*   ABC_POLAR_PUSH_BILINEAR_FLIP, ABC_POLAR_PUSH_FLIP_FACTS (the flipped    *)
(*   wlower pairing is perfect, bilinear and graded through d below p^s),    *)
(*   ABC_POLAR_PUSH_FUNCTIONAL (f to a coefficient of pull f),               *)
(*   ABC_POLAR_PUSH_PULL_OPS, ABC_POLAR_PUSH_WT_LT,                          *)
(*   ABC_POLAR_ADDITIVE_EQ, ABC_POLAR_ADDITIVE_IN, ABC_POLAR_IMAGE_THROUGH,  *)
(*   ABC_POLAR_PUSH_FROB_SUM and ABC_POLAR_PUSH_FROB_INT (Frobenius powers   *)
(*   of sums and integers), ABC_POLAR_PUSH_ENCODE_BASE; for                  *)
(*   ABC_POLAR_PAIR_PULL: the chain rules ABC_POLAR_PUSH_CHAIN_IMAGE and     *)
(*   ABC_POLAR_PUSH_CHAIN_POLY                                               *)
(*   (pull (wlower II u' f) = wlower JJ u (pull f), u' as above); the        *)
(*   substitution of the images as a ring homomorphism                       *)
(*   (ABC_POLAR_PUSH_AEVAL_HOM) and as an action through wlower              *)
(*   (ABC_POLAR_PUSH_AEVAL_ACTION); ABC_POLAR_PUSH_PULL_LINEAR.              *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_polar_dual_pull.ml";;
needs "ABC/abc_polar_dual_witt_action.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linear coefficient extraction by primitives.                              *)
(* ------------------------------------------------------------------------- *)

let abc_polar_additive = new_definition
 `abc_polar_additive (k:K ring) (p:num) (x:A#num) =
        poly_pow k (poly_var k (FST x,0)) (p EXP (SND x))`;;

let ABC_POLAR_TESTS_INJECTIVE = prove
 (`!p (x:A#num) y.
        prime p /\ abc_polar_tests p x = abc_polar_tests p y ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_tests] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C AP_THM `(FST(x:A#num),0)`) THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[PAIR_EQ; EQ_EXP] THEN
  ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_1]);;

let ABC_POLAR_ADDITIVE_EQ = prove
 (`!(k:K ring) p (x:A#num).
        abc_polar_additive k p x =
        \m. if m = abc_polar_tests p x then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_polar_additive; abc_polar_tests] THEN
  MP_TAC(ISPECL [`k:K ring`; `(:A#num)`; `(FST(x:A#num),0)`; `p EXP SND(x:A#num)`]
         POLY_RING_VAR_POW) THEN
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_POLAR_COEFF_TESTS_ADDITIVE = prove
 (`!(k:K ring) p (x:A#num) y.
        prime p
        ==> abc_polar_additive k p x (abc_polar_tests p y) =
            if x = y then ring_1 k else ring_0 k`,
  ASM_SMT_TAC[ABC_POLAR_ADDITIVE_EQ; ABC_POLAR_TESTS_INJECTIVE]);;

let ABC_POLAR_PUSH_POLY_INDUCT = prove
 (`!(r:A ring) (s:V->bool) (P:((V->num)->A)->bool).
        P (poly_0 r) /\
        (!a. a IN ring_carrier r ==> P (poly_const r a)) /\
        (!p q. p IN ring_carrier(poly_ring r s) /\
               q IN ring_carrier(poly_ring r s) /\ P p /\ P q
               ==> P (poly_add r p q)) /\
        (!p i. p IN ring_carrier(poly_ring r s) /\ i IN s /\ P p
               ==> P (poly_mul r p (poly_var r i)))
        ==> !f. f IN ring_carrier(poly_ring r s) ==> P f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `(\i. 0):V->num`;
                 `\n:num. (P:((V->num)->A)->bool)`]
         ABC_HOMOGENEOUS_INDUCTION_ON_C_ADD_X) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `f:(V->num)->A`]) THEN
  ASM_REWRITE_TAC[abc_is_weighted_homogeneous; abc_homogeneous_weight;
                  MULT_CLAUSES; NSUM_0]);;

let ABC_POLAR_PUSH_MUL_VAR_COEFF_1 = prove
 (`!(k:K ring) (vs:V->bool) q i.
        q IN ring_carrier(poly_ring k vs)
        ==> poly_mul k q (poly_var k i) monomial_1 = ring_0 k`,
  ASM_SMT_TAC[POLY_MUL_SYM; RING_POWERSERIES_VAR; POLY_RING_IMP_POLYNOMIAL; ring_polynomial;
    TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY; monomial_1]);;

let ABC_POLAR_PAIR_UNIT = prove
 (`!(k:K ring) p s (II:A->bool) u.
        field k /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_action_pair (abc_polar_wlower k p s II) u (poly_1 k) =
            u monomial_1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WLOWER_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_action]) THEN
  UNDISCH_TAC `u IN ring_carrier(poly_ring (k:K ring)
                                  ((II:A->bool) CROSS {h:num | h < s}))` THEN
  SPEC_TAC(`u:(A#num->num)->K`,`u:(A#num->num)->K`) THEN
  MATCH_MP_TAC ABC_POLAR_PUSH_POLY_INDUCT THEN
  REWRITE_TAC[abc_polar_action_pair] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[poly_0; RING_0; ABC_POLAR_POLY_CLOSED; TR_MV_POLYNOMIAL_COEFF_C_APPLY;
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; RING_MUL_LZERO; TR_MV_POLYNOMIAL_COEFF_ONE_APPLY;
      RING_1];
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; TR_MV_POLYNOMIAL_COEFF_C_APPLY;
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; TR_MV_POLYNOMIAL_COEFF_ONE_APPLY; RING_MUL_RID];
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; TR_MV_POLYNOMIAL_COEFF_ADD_APPLY];
    MAP_EVERY X_GEN_TAC [`q:(A#num->num)->K`; `i:A#num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_PUSH_MUL_VAR_COEFF_1; ABC_POLAR_WLOWER_X;
      poly_1; ABC_WITT_INV_DERIV_C; RING_1; ABC_POLAR_TESTS_NE_ZERO] THEN
    ASM_SMT_TAC[ABC_POLAR_POLY_LINEAR_0; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY]]);;

let ABC_POLAR_ADDITIVE_IN = prove
 (`!(k:K ring) p s (II:A->bool) x.
        ~(s = 0) /\ x IN II CROSS {h | h < s}
        ==> abc_polar_additive k p x IN
            ring_carrier(poly_ring k (II CROSS {h | h < s}))`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:K ring`; `p:num`; `s:num`; `II:A->bool`; `i:A`; `h:num`] THEN
  STRIP_TAC THEN REWRITE_TAC[abc_polar_additive] THEN
  SUBGOAL_THEN `poly_pow (k:K ring):((A#num->num)->K)->num->((A#num->num)->K) =
                ring_pow (poly_ring k ((II:A->bool) CROSS {h:num | h < s}))`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_POW; POLY_VAR; IN_CROSS]);;

let ABC_POLAR_PUSH_NESTED_VAR0 = prove
 (`!p s (k:K ring) (i:A).
        prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> abc_witt_waeval (k,poly_ring (poly_ring k (:A#num)) (:A#num))
              (poly_const (poly_ring k (:A#num)) o poly_const k)
              (\i. ring_add (abc_witt_w p s
                               (poly_ring (poly_ring k (:A#num)) (:A#num)))
                     (abc_witt_wx (poly_ring k (:A#num)) s i)
                     (poly_const (poly_ring k (:A#num)) o abc_witt_wx k s i))
              (poly_var k (i,0)) =
            ring_add (poly_ring (poly_ring k (:A#num)) (:A#num))
              (poly_var (poly_ring k (:A#num)) (i,0))
              (poly_const (poly_ring k (:A#num)) (poly_var k (i,0)))`,
  ASM_SMT_TAC[ABC_WITT_WAEVAL_X; ABC_POLAR_PULL_HOM_CC; ABC_WITT_W_SLOT_IN_CARRIER; RING_ADD;
    ABC_POLAR_PULL_NESTED_CARRIERS; ABC_WITT_W_BASE; RING_HOMOMORPHISM_ADD; ABC_WITT_BASE_WX;
    o_THM]);;

let ABC_POLAR_WLOWER_X_ADDITIVE = prove
 (`!(k:K ring) p s (II:A->bool) x y.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        x IN II CROSS {h | h < s} /\ y IN II CROSS {h | h < s}
        ==> abc_polar_wlower k p s II (poly_var k y)
              (abc_polar_additive k p x) =
            if x = y then poly_1 k else poly_0 k`,
  (REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_X; ABC_POLAR_ADDITIVE_IN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_PULL_INV_DERIV_NESTED o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[abc_witt_wp] THEN MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC `(II:A->bool) CROSS {h:num | h < s}` THEN
    ASM_SIMP_TAC[ABC_POLAR_ADDITIVE_IN; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC]) THEN
  (SUBGOAL_THEN
   `ring_homomorphism(poly_ring (k:K ring) (:A#num),
                      poly_ring (poly_ring k (:A#num)) (:A#num))
     (abc_witt_waeval (k,poly_ring (poly_ring k (:A#num)) (:A#num))
       (poly_const (poly_ring k (:A#num)) o poly_const k)
       (\i. ring_add (abc_witt_w p s (poly_ring (poly_ring k (:A#num)) (:A#num)))
              (abc_witt_wx (poly_ring k (:A#num)) s i)
              (poly_const (poly_ring k (:A#num)) o abc_witt_wx k s i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_WITT_RING_HOMOMORPHISM_WAEVAL THEN
    REWRITE_TAC[ABC_POLAR_PULL_HOM_CC] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RING_ADD; ABC_POLAR_PULL_NESTED_CARRIERS];
    ALL_TAC] THEN
  REWRITE_TAC[abc_polar_additive] THEN
  SUBGOAL_THEN `poly_pow (k:K ring):((A#num->num)->K)->num->((A#num->num)->K) =
                ring_pow (poly_ring k (:A#num))`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_POW th) o rator o lhand o snd)) THEN
  REWRITE_TAC[POLY_VAR; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_NESTED_VAR0]) THEN
  (MP_TAC(ISPECL [`poly_ring (poly_ring (k:K ring) (:A#num)) (:A#num)`;
                 `SND(x:A#num)`;
                 `poly_var (poly_ring (k:K ring) (:A#num)) (FST(x:A#num),0)`;
                 `poly_const (poly_ring (k:K ring) (:A#num))
                    (poly_var k (FST(x:A#num),0)):(A#num->num)->(A#num->num)->K`]
         FROBENIUS_ADD_POWER) THEN
  ASM_REWRITE_TAC[RING_CHAR_POLY_RING] THEN ANTS_TAC THENL
   [REWRITE_TAC[POLY_VAR; POLY_CONST; IN_UNIV]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (:A#num)`; `(:A#num)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var (k:K ring) (FST(x:A#num),0)`; `p EXP SND(x:A#num)`] o
             MATCH_MP RING_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[POLY_VAR; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[POLY_RING_VAR_POW] THEN
  REWRITE_TAC(tl(CONJUNCTS POLY_RING_CLAUSES)) THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY; TR_MV_POLYNOMIAL_COEFF_C_APPLY] THEN
  SUBGOAL_THEN `(\j. if j = (FST(x:A#num),0) then p EXP SND x else 0) =
                abc_polar_tests p x` SUBST1_TAC THENL
   [REWRITE_TAC[abc_polar_tests]; ALL_TAC] THEN
  SUBGOAL_THEN `~(monomial_1 = abc_polar_tests p (y:A#num))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[ABC_POLAR_TESTS_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `abc_polar_tests p (y:A#num) = abc_polar_tests p x <=> x = y`
   SUBST1_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_TESTS_INJECTIVE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `(:A#num)`] ABC_POLAR_POLY_RING_1);
              GSYM(ISPECL [`k:K ring`; `(:A#num)`] ABC_POLAR_POLY_RING_0)] THEN
  COND_CASES_TAC THEN SIMP_TAC[RING_ADD_RZERO; RING_1; RING_0]));;

let ABC_POLAR_PUSH_MUL_VAR_COEFF_VAR = prove
 (`!(k:K ring) (vs:V->bool) q i x.
        q IN ring_carrier(poly_ring k vs)
        ==> poly_mul k q (poly_var k i) (monomial_var x) =
            if x = i then q monomial_1 else ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `q:(V->num)->K`; `poly_var (k:K ring) (i:V)`]
         POLY_MUL_SYM) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_POWERSERIES_VAR; POLY_RING_IMP_POLYNOMIAL;
                  ring_polynomial];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_X_MUL_APPLY; monomial_var] THEN
  ASM_CASES_TAC `(x:V) = i` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  AP_TERM_TAC THEN REWRITE_TAC[monomial_div; monomial_1; FUN_EQ_THM] THEN
  ARITH_TAC);;

let ABC_POLAR_PAIR_ADDITIVE = prove
 (`!(k:K ring) p s (II:A->bool) u x.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        u IN ring_carrier(poly_ring k (II CROSS {h | h < s})) /\
        x IN II CROSS {h | h < s}
        ==> abc_polar_action_pair (abc_polar_wlower k p s II) u
              (abc_polar_additive k p x) =
            u (monomial_var x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WLOWER_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_polar_action]) THEN
  SUBGOAL_THEN `abc_polar_additive (k:K ring) p (x:A#num) IN
                ring_carrier(poly_ring k ((II:A->bool) CROSS {h:num | h < s}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_POLAR_ADDITIVE_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `abc_polar_additive (k:K ring) p (x:A#num) monomial_1 = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_POLAR_ADDITIVE_EQ; ABC_POLAR_TESTS_NE_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(monomial_1 = monomial_var(x:A#num))` ASSUME_TAC THENL
   [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A#num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `u IN ring_carrier(poly_ring (k:K ring)
                                  ((II:A->bool) CROSS {h:num | h < s}))` THEN
  SPEC_TAC(`u:(A#num->num)->K`,`u:(A#num->num)->K`) THEN
  MATCH_MP_TAC ABC_POLAR_PUSH_POLY_INDUCT THEN
  REWRITE_TAC[abc_polar_action_pair] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[poly_0; RING_0; TR_MV_POLYNOMIAL_COEFF_C_APPLY;
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; RING_MUL_LZERO];
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_C_APPLY;
      TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; RING_MUL_RZERO];
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY];
    MAP_EVERY X_GEN_TAC [`q:(A#num->num)->K`; `i:A#num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_PUSH_MUL_VAR_COEFF_VAR;
      ABC_POLAR_WLOWER_X_ADDITIVE] THEN
    ASM_SMT_TAC[abc_polar_action_pair; ABC_POLAR_PAIR_UNIT; ABC_POLAR_POLY_LINEAR_0;
      TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY]]);;

let ABC_POLAR_PUSH_ENCODE_BASE = prove
 (`!p s (r:R ring) (JJ:B->bool) (A:A->B->int) x i.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE JJ /\
        (!j. j IN JJ ==> x j IN ring_carrier(abc_witt_w p s r))
        ==> abc_polar_encode (abc_witt_w p s r) JJ A x i 0 =
            ring_sum r JJ (\j. ring_mul r (ring_of_int r (A i j)) (x j 0))`,
  ASM_SMT_TAC[ABC_POLAR_MAP_ENCODE; ABC_WITT_W_BASE; ABC_POLAR_ENCODE_APPLY]);;

let ABC_POLAR_PUSH_FROB_SUM = prove
 (`!(r:R ring) e (JJ:I->bool) g.
        prime(ring_char r) /\ FINITE JJ /\
        (!j. j IN JJ ==> g j IN ring_carrier r)
        ==> ring_pow r (ring_sum r JJ g) (ring_char r EXP e) =
            ring_sum r JJ (\j. ring_pow r (g j) (ring_char r EXP e))`,
  ASM_SMT_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE; ring_endomorphism; RING_HOMOMORPHISM_SUM;
    o_DEF]);;

let ABC_POLAR_PUSH_FROB_INT = prove
 (`!(r:R ring) e n.
        prime(ring_char r)
        ==> ring_pow r (ring_of_int r n) (ring_char r EXP e) = ring_of_int r n`,
  ASM_SMT_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE; ring_endomorphism;
    RING_HOMOMORPHISM_RING_OF_INT]);;

let ABC_POLAR_PULL_ADDITIVE = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int) (x:A#num).
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE JJ /\ SND x < s
        ==> abc_polar_pull k p s JJ A (abc_polar_additive k p x) =
            ring_sum (poly_ring k (JJ CROSS {h | h < s})) JJ
              (\j. poly_mul k (poly_const k (ring_of_int k (A (FST x) j)))
                              (abc_polar_additive k p (j,SND x)))`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PULL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var (k:K ring) (FST(x:A#num),0)`;
                             `p EXP SND(x:A#num)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[abc_witt_wp; POLY_VAR; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES; GSYM abc_polar_additive] THEN
  DISCH_THEN SUBST1_TAC) THEN
  (SUBGOAL_THEN
   `abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int)
       (poly_var k (FST(x:A#num),0)) =
    ring_sum (poly_ring k (:B#num)) JJ
      (\j. ring_mul (poly_ring k (:B#num))
             (ring_of_int (poly_ring k (:B#num)) (A (FST x) j))
             (poly_var k (j,0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_polar_pull] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_WAEVAL_X o lhand o snd) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN ANTS_TAC THENL
     [MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
      ASM_REWRITE_TAC[ABC_POLAR_ENCODE_IN];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABC_POLAR_PUSH_ENCODE_BASE; ABC_WITT_WX_IN_CARRIER;
                 ABC_WITT_BASE_WX];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `poly_pow (k:K ring):((B#num->num)->K)->num->((B#num->num)->K) =
                ring_pow (poly_ring k (:B#num))`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `p = ring_char(poly_ring (k:K ring) (:B#num))` MP_TAC THENL
   [ASM_REWRITE_TAC[RING_CHAR_POLY_RING]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_POLAR_PUSH_FROB_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR_POLY_RING; RING_MUL; RING_OF_INT; POLY_VAR; IN_UNIV];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
  W(MP_TAC o INST [`(:B#num)`,`TT:B#num->bool`] o
    PART_MATCH (lhand o rand) ABC_POLAR_PULL_RING_SUM_SUBSET o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_UNIV; ABC_POLAR_POLY_CLOSED; RING_OF_INT; ABC_POLAR_ADDITIVE_IN;
      IN_CROSS; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC]) THEN
  (MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_OF_INT; POLY_VAR; IN_UNIV; ABC_POLAR_PUSH_FROB_INT;
    RING_CHAR_POLY_RING] THEN
  MP_TAC(ISPECL [`k:K ring`; `(:B#num)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(MP_TAC o SPEC `(A:A->B->int) (FST(x:A#num)) j` o
             MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[abc_polar_additive; POLY_RING_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* Pushforward as polynomial substitution (abc_polar_image).                 *)
(* ------------------------------------------------------------------------- *)

let abc_polar_image = new_definition
 `abc_polar_image (k:K ring) (p:num) (s:num) (II:A->bool) (JJ:B->bool)
                  (A:A->B->int) (x:B#num) =
        abc_polar_perfect_on_response
          (\y u. abc_polar_action_pair (abc_polar_wlower k p s II) u y)
          (abc_polar_through k (II CROSS {h | h < s}) (abc_witt_wt p)
                             (abc_witt_wt p x))
          (\f. abc_polar_pull k p s JJ A f (abc_polar_tests p x))`;;

let ABC_POLAR_PUSH_WT_LT = prove
 (`!p s (JJ:B->bool) x.
        prime p /\ x IN JJ CROSS {h | h < s} ==> abc_witt_wt p x < &p pow s`,
  ASM_SMT_TAC[IN_CROSS; abc_witt_wt; REAL_POW_MONO_LT; PRIME_GE_2]);;

let ABC_POLAR_PUSH_PULL_OPS = prove
 (`!(k:K ring) p s (JJ:B->bool) (A:A->B->int).
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> abc_polar_pull k p s JJ A (poly_0 k) = poly_0 k /\
            (!f g. f IN ring_carrier(abc_witt_wp k s) /\
                   g IN ring_carrier(abc_witt_wp k s)
                   ==> abc_polar_pull k p s JJ A (poly_add k f g) =
                       poly_add k (abc_polar_pull k p s JJ A f)
                                  (abc_polar_pull k p s JJ A g)) /\
            (!f g. f IN ring_carrier(abc_witt_wp k s) /\
                   g IN ring_carrier(abc_witt_wp k s)
                   ==> abc_polar_pull k p s JJ A (poly_mul k f g) =
                       poly_mul k (abc_polar_pull k p s JJ A f)
                                  (abc_polar_pull k p s JJ A g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PULL_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[ring_homomorphism; abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_POLAR_PUSH_FUNCTIONAL = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) (m:B#num->num).
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> abc_polar_poly_functional k (II CROSS {h | h < s})
              (\f. abc_polar_pull k p s JJ A f m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[abc_polar_poly_functional] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_PUSH_PULL_OPS) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_WITT_ACTION_VS_WP; ABC_POLAR_POLY_CLOSED] THENL
   [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_PULL_IN; ABC_POLAR_WITT_ACTION_VS_WP];
    REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_ADD_APPLY];
    MP_TAC(SPEC_ALL ABC_POLAR_PULL_HOMOMORPHISM) THEN
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY; ABC_POLAR_PULL_IN;
      ABC_POLAR_WITT_ACTION_VS_WP]]);;

let ABC_POLAR_PUSH_BILINEAR_FLIP = prove
 (`!(k:K ring) (vs:V->bool) b.
        abc_polar_poly_bilinear k vs b
        ==> abc_polar_poly_bilinear k vs (\x y. b y x)`,
  REWRITE_TAC[abc_polar_poly_bilinear; ETA_AX] THEN MESON_TAC[]);;

let ABC_POLAR_PUSH_FLIP_FACTS = prove
 (`!(k:K ring) p s (II:A->bool) d.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ d < &p pow s
        ==> abc_polar_perfect_on k (II CROSS {h | h < s})
              (\y u. abc_polar_action_pair (abc_polar_wlower k p s II) u y)
              (abc_polar_through k (II CROSS {h | h < s}) (abc_witt_wt p) d) /\
            abc_polar_poly_bilinear k (II CROSS {h | h < s})
              (\y u. abc_polar_action_pair (abc_polar_wlower k p s II) u y) /\
            abc_polar_graded_pair k (II CROSS {h | h < s})
              (\y u. abc_polar_action_pair (abc_polar_wlower k p s II) u y)
              (abc_witt_wt p)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_PERFECT_ON_FLIP; ETA_AX; ABC_POLAR_WLOWER_PERFECT];
    ASM_SMT_TAC[ABC_POLAR_PUSH_BILINEAR_FLIP; ABC_POLAR_ACTION_PAIR_BILINEAR;
      ABC_POLAR_WLOWER_ACTION];
    ASM_SMT_TAC[ABC_POLAR_GRADED_PAIR_FLIP; ABC_POLAR_ACTION_LOWERS_GRADED;
      ABC_POLAR_WLOWER_ACTION; ABC_POLAR_WLOWER_LOWERS]]);;

let ABC_POLAR_IMAGE_IN = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ x IN JJ CROSS {h | h < s}
        ==> abc_polar_image k p s II JJ A x IN
            ring_carrier(poly_ring k (II CROSS {h | h < s}))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_image] THEN
  W(MP_TAC o INST [`(II:A->bool) CROSS {h:num | h < s}`,`vs:A#num->bool`] o
    PART_MATCH (lhand o rand) ABC_POLAR_PERFECT_ON_MEM_RESPONSE o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_FUNCTIONAL; ABC_POLAR_PUSH_FLIP_FACTS; ABC_POLAR_PUSH_WT_LT;
    abc_polar_through; abc_polar_restrict_support; IN_ELIM_THM]);;

let ABC_POLAR_PUSH_PULL_MONO_TESTS = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x m.
        prime p /\ ~(p = 2) /\ FINITE JJ /\
        monomial (II CROSS {h | h < s}) m /\
        ~(abc_witt_weight (abc_witt_wt p) m = abc_witt_wt p x)
        ==> abc_polar_pull k p s JJ A (tr_mv_polynomial_monomial k m (ring_1 k))
              (abc_polar_tests p x) = ring_0 k`,
  ASM_SMT_TAC[ABC_WITT_HOMOG_COEFF_EQ_ZERO; ABC_POLAR_WT_TESTS; ABC_POLAR_PULL_HOMOG;
    ABC_WITT_HOMOG_MONOMIAL; ABC_POLAR_WITT_ACTION_VS_WP; ABC_POLAR_MONO_IN]);;

let ABC_POLAR_PAIR_IMAGE = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x f.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ x IN JJ CROSS {h | h < s} /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_action_pair (abc_polar_wlower k p s II)
              (abc_polar_image k p s II JJ A x) f =
            abc_polar_pull k p s JJ A f (abc_polar_tests p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `s:num`; `II:A->bool`;
                 `abc_witt_wt p (x:B#num)`] ABC_POLAR_PUSH_FLIP_FACTS) THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_WT_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`;
                 `\y u. abc_polar_action_pair
                          (abc_polar_wlower (k:K ring) p s (II:A->bool)) u y`;
                 `abc_witt_wt p:A#num->real`; `abc_witt_wt p (x:B#num)`;
                 `\f. abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int) f
                        (abc_polar_tests p (x:B#num))`;
                 `f:(A#num->num)->K`]
         ABC_POLAR_GRADED_PAIR_APPLY_RESPONSE_ALL) THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_FUNCTIONAL; GSYM abc_polar_image] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_PUSH_PULL_MONO_TESTS THEN
    EXISTS_TAC `II:A->bool` THEN ASM_SMT_TAC[];
    REWRITE_TAC[]]);;

let ABC_POLAR_IMAGE_THROUGH = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ x IN JJ CROSS {h | h < s}
        ==> abc_polar_image k p s II JJ A x IN
            abc_polar_through k (II CROSS {h | h < s}) (abc_witt_wt p)
                              (abc_witt_wt p x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_polar_image] THEN
  W(MP_TAC o INST [`(II:A->bool) CROSS {h:num | h < s}`,`vs:A#num->bool`] o
    PART_MATCH (lhand o rand) ABC_POLAR_PERFECT_ON_MEM_RESPONSE o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_FUNCTIONAL; ABC_POLAR_PUSH_FLIP_FACTS; ABC_POLAR_PUSH_WT_LT]);;

let ABC_POLAR_IMAGE_HOMOG = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ x IN JJ CROSS {h | h < s}
        ==> abc_witt_homog k (abc_witt_wt p) (abc_witt_wt p x)
              (abc_polar_image k p s II JJ A x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_homog; abc_witt_on_supp] THEN
  X_GEN_TAC `m:A#num->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `s:num`; `II:A->bool`;
                 `abc_witt_wt p (x:B#num)`] ABC_POLAR_PUSH_FLIP_FACTS) THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_WT_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `(II:A->bool) CROSS {h:num | h < s}`;
                 `\y u. abc_polar_action_pair
                          (abc_polar_wlower (k:K ring) p s (II:A->bool)) u y`;
                 `abc_witt_wt p:A#num->real`;
                 `{m:A#num->num | abc_witt_weight (abc_witt_wt p) m <=
                                  abc_witt_wt p (x:B#num)}`;
                 `abc_polar_image (k:K ring) p s (II:A->bool) (JJ:B->bool)
                                  (A:A->B->int) x`;
                 `m:A#num->num`] ABC_POLAR_GRADED_PAIR_DETECT_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_polar_through; ABC_POLAR_IMAGE_THROUGH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A#num->num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[ABC_POLAR_PAIR_IMAGE; ABC_POLAR_MONO_IN] THEN
  ASM_MESON_TAC[ABC_POLAR_PUSH_PULL_MONO_TESTS]);;

let ABC_POLAR_IMAGE_COEFF = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) i j h.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ i IN II /\ j IN JJ /\ h < s
        ==> abc_polar_image k p s II JJ A (j,h) (monomial_var (i,h)) =
            ring_of_int k (A i j)`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `s:num`; `II:A->bool`;
                 `abc_polar_image (k:K ring) p s (II:A->bool) (JJ:B->bool)
                                  (A:A->B->int) (j,h)`;
                 `(i:A,h:num)`] ABC_POLAR_PAIR_ADDITIVE) THEN
  ASM_SIMP_TAC[ABC_POLAR_IMAGE_IN; IN_CROSS; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABC_POLAR_PAIR_IMAGE; ABC_POLAR_ADDITIVE_IN; IN_CROSS; IN_ELIM_THM;
    ABC_POLAR_PULL_ADDITIVE]) THEN
  (W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; RING_OF_INT; ABC_POLAR_ADDITIVE_IN; IN_CROSS;
      IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:K ring) (JJ:B->bool) (\a. if a = j then ring_of_int k
    ((A:A->B->int) i j) else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `(JJ:B->bool) CROSS {h:num | h < s}`;
                   `ring_of_int (k:K ring) ((A:A->B->int) i a)`;
                   `abc_polar_additive (k:K ring) p ((a:B),(h:num))`;
                   `abc_polar_tests p ((j:B),(h:num))`]
           TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY) THEN
    ASM_SIMP_TAC[RING_OF_INT; ABC_POLAR_ADDITIVE_IN; IN_CROSS; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_COEFF_TESTS_ADDITIVE; PAIR_EQ] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_OF_INT];
    ASM_REWRITE_TAC[RING_SUM_DELTA; RING_OF_INT]]));;

let ABC_POLAR_PUSH_CHAIN_IMAGE = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) x f.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\ x IN JJ CROSS {h | h < s} /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_pull k p s JJ A
              (abc_polar_wlower k p s II (abc_polar_image k p s II JJ A x) f) =
            abc_polar_wlower k p s JJ (poly_var k x)
              (abc_polar_pull k p s JJ A f)`,
  (REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_WLOWER_X; ABC_POLAR_PULL_IN; ABC_POLAR_WITT_ACTION_VS_WP;
    ABC_POLAR_INV_DERIV_PULL] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:A#num->num` THEN
  ASM_SIMP_TAC[ABC_POLAR_COEFF_WLOWER; ABC_POLAR_IMAGE_IN; ABC_POLAR_PAIR_IMAGE;
    ABC_POLAR_WITT_ACTION_INV_DERIV_IN]) THEN
  (REWRITE_TAC[abc_witt_wp] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM abc_witt_wp; ABC_WITT_FINITE_INV_SUPPORT;
      ABC_POLAR_WITT_ACTION_VS_WP] THEN
    X_GEN_TAC `n:A#num->num` THEN DISCH_TAC THEN
    REWRITE_TAC[abc_witt_wp] THEN
    MATCH_MP_TAC TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_PULL_IN; ABC_WITT_INV_DERIV_WP;
        ABC_POLAR_WITT_ACTION_VS_WP];
      ASM_SMT_TAC[ABC_POLAR_PULL_INV_SUPPORT_MONOMIAL; ABC_POLAR_WITT_ACTION_VS_WP]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  ASM_CASES_TAC `(m:A#num->num) IN abc_witt_inv_support p s (k:K ring) f` THENL
   [SUBGOAL_THEN `abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int)
                    (abc_witt_inv_deriv p s k m f) (abc_polar_tests p (x:B#num)) IN
                  ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER; ABC_POLAR_PULL_IN; ABC_WITT_INV_DERIV_WP;
       ABC_POLAR_WITT_ACTION_VS_WP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
      [ABC_WITT_MEM_INV_SUPPORT_IFF]) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_PUSH_PULL_OPS o
      CONJ (ASSUME `prime p`) o CONJ (ASSUME `~(p = 2)`)) THEN
    ASM_SMT_TAC[TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY; RING_SUM_EQ_0]]));;

let ABC_POLAR_PUSH_AEVAL_HOM = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int).
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ
        ==> ring_homomorphism
              (poly_ring k (JJ CROSS {h | h < s}),
               poly_ring k (II CROSS {h | h < s}))
              (poly_extend (k,poly_ring k (II CROSS {h | h < s})) (poly_const k)
                 (abc_polar_image k p s II JJ A))`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST;
    ABC_POLAR_IMAGE_IN]);;

let ABC_POLAR_PUSH_AEVAL_ACTION = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int).
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ
        ==> abc_polar_action k (JJ CROSS {h | h < s}) (II CROSS {h | h < s})
              (\u. abc_polar_wlower k p s II
                     (poly_extend (k,poly_ring k (II CROSS {h | h < s}))
                        (poly_const k) (abc_polar_image k p s II JJ A) u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_WLOWER_ACTION) THEN
  ASM_REWRITE_TAC[abc_polar_action] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_PUSH_AEVAL_HOM) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; POLY_RING_CLAUSES; POLY_EXTEND_CONST;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_PUSH_PULL_LINEAR = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int).
        prime p /\ ~(p = 2) /\ FINITE JJ
        ==> abc_polar_poly_linear k (II CROSS {h | h < s}) (JJ CROSS {h | h < s})
              (abc_polar_pull k p s JJ A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[abc_polar_poly_linear] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_PUSH_PULL_OPS) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_PULL_IN; ABC_POLAR_WITT_ACTION_VS_WP;
               ABC_POLAR_POLY_CLOSED; ABC_POLAR_PULL_HOMOMORPHISM] THEN
  SUBGOAL_THEN `(poly_const (k:K ring) (c:K):(A#num->num)->K) IN
                ring_carrier(abc_witt_wp k s)`
    (fun th -> ASM_SIMP_TAC[th; ABC_POLAR_WITT_ACTION_VS_WP; ABC_POLAR_PULL_HOMOMORPHISM]) THEN
  REWRITE_TAC[abc_witt_wp; POLY_CONST] THEN ASM_SIMP_TAC[ABC_POLAR_PULL_HOMOMORPHISM]);;

let ABC_POLAR_PUSH_CHAIN_POLY = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) u f.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\
        u IN ring_carrier(poly_ring k (JJ CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_pull k p s JJ A
              (abc_polar_wlower k p s II
                 (poly_extend (k,poly_ring k (II CROSS {h | h < s}))
                    (poly_const k) (abc_polar_image k p s II JJ A) u) f) =
            abc_polar_wlower k p s JJ u (abc_polar_pull k p s JJ A f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:K ring`; `(JJ:B->bool) CROSS {h:num | h < s}`;
    `(II:A->bool) CROSS {h:num | h < s}`; `(JJ:B->bool) CROSS {h:num | h < s}`;
    `\u. abc_polar_wlower (k:K ring) p s (II:A->bool)
           (poly_extend (k,poly_ring k (II CROSS {h:num | h < s}))
              (poly_const k)
              (abc_polar_image k p s II (JJ:B->bool) (A:A->B->int)) u)`;
    `abc_polar_wlower (k:K ring) p s (JJ:B->bool)`;
    `abc_polar_pull (k:K ring) p s (JJ:B->bool) (A:A->B->int)`;
    `u:(B#num->num)->K`; `f:(A#num->num)->K`] ABC_POLAR_INTERTWINE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_PUSH_AEVAL_ACTION; ABC_POLAR_WLOWER_ACTION;
               ABC_POLAR_PUSH_PULL_LINEAR] THEN
  ASM_SMT_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; ABC_POLAR_IMAGE_IN;
    ABC_POLAR_PUSH_CHAIN_IMAGE]);;

let ABC_POLAR_PAIR_PULL = prove
 (`!(k:K ring) p s (II:A->bool) (JJ:B->bool) (A:A->B->int) u f.
        field k /\ ring_char k = p /\ prime p /\ ~(p = 2) /\ ~(s = 0) /\
        FINITE II /\ FINITE JJ /\
        u IN ring_carrier(poly_ring k (JJ CROSS {h | h < s})) /\
        f IN ring_carrier(poly_ring k (II CROSS {h | h < s}))
        ==> abc_polar_action_pair (abc_polar_wlower k p s JJ) u
              (abc_polar_pull k p s JJ A f) =
            abc_polar_action_pair (abc_polar_wlower k p s II)
              (poly_extend (k,poly_ring k (II CROSS {h | h < s})) (poly_const k)
                 (abc_polar_image k p s II JJ A) u)
              f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_polar_action_pair; GSYM ABC_POLAR_PUSH_CHAIN_POLY] THEN
  MATCH_MP_TAC ABC_POLAR_CONSTANT_COEFF_PULL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_POLAR_WITT_ACTION_VS_WP THEN EXISTS_TAC `II:A->bool` THEN
  ASM_SMT_TAC[ABC_POLAR_PUSH_AEVAL_ACTION; abc_polar_action; abc_polar_poly_linear]);;
