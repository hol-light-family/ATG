(* ========================================================================= *)
(* Beal's conjecture, the bridge: peeling a power. From jet bounds for       *)
(* x^n - y^n to jet bounds for x - y, and the two factors of a difference    *)
(* of squares.                                                               *)
(*                                                                           *)
(* Representation: Beal/beal_cyclic_jets.ml. The algebraic numbers x, y of   *)
(* BEAL_JEXACT_PEEL_SQ are members of the carrier by the hypotheses          *)
(* (x^2 - y^2 and y are, so x is).                                           *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_jets_valuation.ml, _algebra.ml, _cast.ml.        *)
(* Proofs: the identity of the derivatives in BEAL_JET_PROXY_POW_SUB_ONE is  *)
(* BEAL_CYCLIC_JETS_ALGEBRA_POW_STEP of the algebra file.                    *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;
needs "Beal/beal_cyclic_jets_algebra.ml";;
needs "Beal/beal_cyclic_jets_cast.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_JET_PROXY_POW_SUB_ONE = prove
 (`!p f dd x dx h n.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd (x - Cx(&1)) dx h /\ &0 <= h
        ==> beal_jet_proxy p f dd (x pow n - Cx(&1))
                           (Cx(&n) * x pow (n - 1) * dx) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_jet_proxy p f dd x dx (&0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `x = (x - Cx(&1)) + Cx(&1) /\ dx = dx + Cx(&0)`
     (CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o
                                                  RAND_CONV) [th])
                      (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
                                                 [th]))
    THENL [CONJ_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_JET_PROXY_ADD; BEAL_JET_PROXY_ONE; BEAL_JET_PROXY_MONO];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[complex_pow; COMPLEX_MUL_LZERO; COMPLEX_SUB_REFL] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x pow (SUC n) - Cx(&1) = (x pow n - Cx(&1)) * x + (x - Cx(&1)) /\
    Cx(&(SUC n)) * x pow (SUC n - 1) * dx =
    ((x pow n - Cx(&1)) * dx + x * (Cx(&n) * x pow (n - 1) * dx)) + dx`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[BEAL_CYCLIC_JETS_ALGEBRA_POW_STEP; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JET_PROXY_ADD THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `h = h + &0` (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JET_PROXY_MUL THEN ASM_REWRITE_TAC[]);;

let BEAL_JBOUND_PEEL_ONE = prove
 (`!p f x m w n.
        beal_pabs p f /\
        beal_jbound p f (x pow n - Cx(&1)) m (m - &1) /\
        beal_vexact p f (Cx(&n)) w /\ w <= &1 /\
        beal_vbound p f (x - Cx(&1)) (m - w) /\ w < m
        ==> beal_jbound p f (x - Cx(&1)) (m - w) (m - w - &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vexact p f x (&0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `x = Cx(&1) + (x - Cx(&1))` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VEXACT_ADD_OF_LT THEN ASM_SMT_TAC[BEAL_VEXACT_ONE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jbound]) THEN
  ASM_REWRITE_TAC[beal_jbound] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`Cx(&n) * (x:complex) pow (n - 1)`; `w + &(n - 1) * &0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_MUL; BEAL_VEXACT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w + &(n - 1) * &0) + m - w - &1 = m - &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `dd:complex->complex`;
    `(x:complex) pow n - Cx(&1)`;
    `Cx(&n) * (x:complex) pow (n - 1) *
     (dd:complex->complex) (x - Cx(&1))`;
    `m - w:real`; `m - &1:real`] BEAL_JET_PROXY_DER_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JET_PROXY_POW_SUB_ONE THEN ASM_SMT_TAC[BEAL_JET_PROXY];
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;

let BEAL_JBOUND_PEEL = prove
 (`!p f x y m w n.
        beal_pabs p f /\
        beal_jbound p f (x pow n - y pow n) m (m - &1) /\
        beal_jexact p f y (&0) (&0 - &1) /\
        beal_vexact p f (Cx(&n)) w /\ w <= &1 /\
        beal_vbound p f (x - y) (m - w) /\ w < m
        ==> beal_jbound p f (x - y) (m - w) (m - w - &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vexact p f y (&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_jexact]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_VEXACT_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jbound p f ((x / y) pow n - Cx(&1)) m (m - &1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x / y) pow n - Cx(&1) = (x pow n - y pow n) / y pow n /\
      m = m - &n * &0`
     (CONJUNCTS_THEN2 SUBST1_TAC
       (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th] THEN
                  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]))
    THENL
     [CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_DIV] THEN
      SUBGOAL_THEN `~((y:complex) pow n = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_JBOUND_DIV_LOSS; BEAL_JEXACT_POW_LOSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vbound p f (x / y - Cx(&1)) (m - w)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `x / y - Cx(&1) = (x - y) / y /\ m - w = (m - w) - &0`
     (CONJUNCTS_THEN2 SUBST1_TAC
       (fun th -> GEN_REWRITE_TAC RAND_CONV [th]))
    THENL
     [CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      UNDISCH_TAC `~(y = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `x / y - Cx(&1)`; `y:complex`;
                `m - w:real`; `&0`; `&1`] BEAL_JBOUND_MUL_LOSS) THEN
  ASM_SIMP_TAC[BEAL_JEXACT_BOUND; BEAL_JBOUND_PEEL_ONE] THEN
  SUBGOAL_THEN `(x / y - Cx(&1)) * y = x - y` SUBST1_TAC THENL
   [UNDISCH_TAC `~(y = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ARITH `a + &0 - b = a - b`]);;

let BEAL_VEXACT_TWO = prove
 (`!p f. beal_pabs p f
         ==> beal_vexact p f (Cx(&2)) (if p = 2 then &1 else &0)`,
  SIMP_TAC[BEAL_VEXACT_PRIME; PRIME_2]);;

let BEAL_VEXACT_TWO_LE = prove
 (`!p f w. beal_pabs p f /\ beal_vexact p f (Cx(&2)) w ==> w <= &1`,
  ASM_SMT_TAC[BEAL_VEXACT_UNIQUE; BEAL_VEXACT_TWO]);;

let BEAL_JEXACT_TWO_OF = prove
 (`!p f w. beal_pabs p f /\ beal_vexact p f (Cx(&2)) w
           ==> beal_jexact p f (Cx(&2)) w (w - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `&0` THEN ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_NATCAST;
    BEAL_VEXACT_TWO_LE]);;

let BEAL_JEXACT_PEEL_SQ_AUX = prove
 (`!p f x y m w.
        beal_pabs p f /\
        beal_jexact p f (x pow 2 - y pow 2) m (m - &1) /\
        beal_jexact p f y (&0) (&0 - &1) /\
        beal_vexact p f (Cx(&2)) w /\ w < m /\ w <= m - w /\
        f(x - y) <= f(x + y)
        ==> beal_jexact p f (x - y) (m - w) (m - w - &1) /\
            beal_jexact p f (x + y) w (w - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `y IN ring_carrier algebraic_numbers /\
    x pow 2 - y pow 2 IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_jexact; beal_vexact]; ALL_TAC] THEN
  SUBGOAL_THEN `x IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [MATCH_MP_TAC PBEAL_M3_ALG_OF_POW THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN `(x:complex) pow 2 = (x pow 2 - y pow 2) + y pow 2`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; PBEAL_M3_ALG_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x + y IN ring_carrier algebraic_numbers /\
    x - y IN ring_carrier algebraic_numbers /\
    Cx(&2) * y IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `beal_jexact p f (Cx(&2) * y) w (w - &1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&2)`; `y:complex`;
                  `w:real`; `&0`; `&1`] BEAL_JEXACT_MUL_LOSS) THEN
    ASM_SIMP_TAC[BEAL_JEXACT_TWO_OF; REAL_ADD_RID;
      REAL_ARITH `a + &0 - b = a - b`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_vexact p f (Cx(&2) * y) w /\
    beal_vexact p f (x pow 2 - y pow 2) m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[beal_jexact]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->real)(Cx(&2) * y) <= f(x + y)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Cx(&2) * y = (x + y) - (x - y)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `x + y:complex`;
                  `x - y:complex`; `(f:complex->real)(x + y)`]
      PBEAL_M3_PABS_ULTRA) THEN
    ASM_SIMP_TAC[BEAL_PABS_PBEAL; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vbound p f (x - y) (m - w)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
    MAP_EVERY EXISTS_TAC [`Cx(&2) * y`; `w:real`] THEN
    ASM_REWRITE_TAC[REAL_ARITH `w + m - w:real = m`] THEN
    MATCH_MP_TAC BEAL_VBOUND_OF_NORM_LE THEN
    EXISTS_TAC `(x:complex) pow 2 - y pow 2` THEN
    ASM_SIMP_TAC[BEAL_VEXACT_BOUND] THEN
    CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:complex) pow 2 - y pow 2 = (x + y) * (x - y)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PABS_CLAUSES; REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jbound p f (x - y) (m - w) (m - w - &1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JBOUND_PEEL; BEAL_JEXACT_BOUND; BEAL_VEXACT_TWO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jbound p f (x + y) w (w - &1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `x + y = Cx(&2) * y + (x - y)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JBOUND_ADD THEN ASM_SIMP_TAC[BEAL_JEXACT_BOUND] THEN
    MATCH_MP_TAC BEAL_JBOUND_MONO THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f (x + y) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jbound; beal_vbound; beal_vexact];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_vexact p f (x - y) (m - w)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(x:complex) - y = (x pow 2 - y pow 2) / (x + y)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~(x + y = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[BEAL_VEXACT_NE];
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC BEAL_VEXACT_DIV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JBOUND_EXACT]);;

let BEAL_JEXACT_PEEL_SQ = prove
 (`!p f x y m w.
        beal_pabs p f /\
        beal_jexact p f (x pow 2 - y pow 2) m (m - &1) /\
        beal_jexact p f y (&0) (&0 - &1) /\
        beal_vexact p f (Cx(&2)) w /\ w < m /\ w <= m - w
        ==> beal_jexact p f (x - y) (m - w) (m - w - &1) /\
            beal_jexact p f (x + y) w (w - &1) \/
            beal_jexact p f (x + y) (m - w) (m - w - &1) /\
            beal_jexact p f (x - y) w (w - &1)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL
   [`(f:complex->real)(x - y)`; `(f:complex->real)(x + y)`]
   REAL_LE_TOTAL)
  THENL
   [ASM_SMT_TAC[BEAL_JEXACT_PEEL_SQ_AUX];
    DISJ2_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:complex`; `--y:complex`;
                  `m:real`; `w:real`] BEAL_JEXACT_PEEL_SQ_AUX) THEN
    ASM_SIMP_TAC[BEAL_JEXACT_NEG; COMPLEX_RING `x - --y:complex = x + y`;
      COMPLEX_RING `x + --y:complex = x - y`; COMPLEX_POW_NEG; ARITH]]);;

let BEAL_JEXACT_PEEL_SQ_ONE = prove
 (`!p f x m w.
        beal_pabs p f /\
        beal_jexact p f (x pow 2 - Cx(&1)) m (m - &1) /\
        beal_vexact p f (Cx(&2)) w /\ w < m /\ w <= m - w
        ==> beal_jexact p f (x - Cx(&1)) (m - w) (m - w - &1) /\
            beal_jexact p f (x + Cx(&1)) w (w - &1) \/
            beal_jexact p f (x + Cx(&1)) (m - w) (m - w - &1) /\
            beal_jexact p f (x - Cx(&1)) w (w - &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JEXACT_PEEL_SQ THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE] THEN
  MATCH_MP_TAC BEAL_JEXACT_MONO THEN ASM_SMT_TAC[BEAL_JEXACT_ONE]);;
