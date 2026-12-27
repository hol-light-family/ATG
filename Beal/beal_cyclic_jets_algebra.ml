(* ========================================================================= *)
(* Beal's conjecture, the bridge: the algebra of jets. For one jet, the      *)
(* rules of the linear proxy; for all jets, the rules of the uniform bounds  *)
(* beal_jbound and beal_jexact.                                              *)
(*                                                                           *)
(* The theorems: for one jet BEAL_JET_D_ZERO, _D_ONE, _ADD_ERR, _MUL_ERR     *)
(* and the proxy rules BEAL_JET_PROXY, BEAL_JET_PROXY_MONO, _ZERO, _ONE,     *)
(* _ADD, _NEG, _SUB, _MUL, _DER_IFF, _POW, _INV; for all jets the rules      *)
(* BEAL_JBOUND_... and BEAL_JEXACT_... (conversions, monotonicity, zero and  *)
(* one, sums and differences, products, inverses, quotients, powers and      *)
(* roots).                                                                   *)
(*                                                                           *)
(* Representation: Beal/beal_cyclic_jets.ml. A jet dd has algebraic values,  *)
(* so no statement needs a map into the completion. BEAL_JET_ID says that    *)
(* the identity is a jet (used in the proof of BEAL_JBOUND_DER_VAL).         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_JET_PROXY_POW: the proxy of x pow n is Cx(&n) * x pow (n - 1) *    *)
(*   dx, with the truncated n - 1 of the natural numbers.                    *)
(* - BEAL_JET_PROXY_INV: the proxy of inv x is (--(inv x pow 2)) * dx.       *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_jets_valuation.ml.                               *)
(* Proofs. BEAL_JET_PROXY_POW: induction with the proxy product rule; the    *)
(* identity of the derivatives is BEAL_CYCLIC_JETS_ALGEBRA_POW_STEP.         *)
(* BEAL_JET_PROXY_INV: the product rule for x * inv x and cancellation of    *)
(* x. BEAL_JEXACT_OF_POW: cancellation of n x^(n-1).                         *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 52 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_jets_valuation.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tools: typing lemmas, and a tactic that unfolds the jet among the         *)
(* assumptions (variables named f and dd), so that PBEAL_M3_ALG_TAC proves   *)
(* memberships under dd.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_VBOUND_ALG = prove
 (`!(p:num) (f:complex->real) (x:complex) a. beal_vbound p f x a
                     ==> x IN ring_carrier algebraic_numbers`,
  SIMP_TAC[beal_vbound]);;

let BEAL_VEXACT_ALG = prove
 (`!(p:num) (f:complex->real) (x:complex) a. beal_vexact p f x a
                     ==> x IN ring_carrier algebraic_numbers`,
  SIMP_TAC[beal_vexact]);;

let BEAL_JET_UNFOLD_TAC : tactic =
  SUBGOAL_THEN `beal_jet f dd`
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jet])
  THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* One jet: values at 0 and 1, the two error terms, the proxy rules.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_JET_ID = prove
 (`!p f. beal_pabs p f ==> beal_jet f (\x. x)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PABS_CLAUSES) THEN
  REWRITE_TAC[beal_jet] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[COMPLEX_RING `((x:complex) + y) - x - y = Cx(&0)`] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[COMPLEX_RING `(x:complex) * y - x * y - y * x = --(x * y)`] THEN
    SUBGOAL_THEN `(x:complex) * y IN ring_carrier algebraic_numbers`
    ASSUME_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_REFL]]);;

let BEAL_JET_D_ZERO = prove
 (`!p f dd. beal_pabs p f /\ beal_jet f dd ==> dd(Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN BEAL_JET_UNFOLD_TAC THEN
  SUBGOAL_THEN `dd(Cx(&0)) IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:complex->real) (dd(Cx(&0) + Cx(&0)) - dd(Cx(&0)) - dd(Cx(&0))) <=
    max ((f:complex->real) (Cx(&0))) ((f:complex->real) (Cx(&0)))`
  MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID; COMPLEX_RING `(a:complex) - a - a = --a`;
    REAL_ARITH `max (&0) (&0) = &0`] THEN
  ASM_MESON_TAC[REAL_LE_ANTISYM]);;

let BEAL_JET_D_ONE = prove
 (`!p f dd. beal_pabs p f /\ beal_jet f dd
            ==> beal_vbound p f (dd(Cx(&1))) (&0)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_TAC THEN BEAL_JET_UNFOLD_TAC THEN
  SUBGOAL_THEN `dd(Cx(&1)) IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_vbound; REAL_NEG_0; RPOW_0] THEN
  SUBGOAL_THEN
   `(f:complex->real) (dd(Cx(&1) * Cx(&1)) - Cx(&1) * dd(Cx(&1)) -
                  Cx(&1) * dd(Cx(&1))) <=
    (f:complex->real) (Cx(&1)) * (f:complex->real) (Cx(&1))`
  MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID; COMPLEX_RING `(a:complex) - a - a = --a`; REAL_MUL_LID]);;

let BEAL_JET_ADD_ERR = prove
 (`!p f dd x y a.
        beal_pabs p f /\ beal_jet f dd /\
        beal_vbound p f x a /\ beal_vbound p f y a
        ==> beal_vbound p f (dd(x + y) - dd x - dd y) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JET_UNFOLD_TAC THEN CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_JET_MUL_ERR = prove
 (`!p f dd x y a b.
        beal_pabs p f /\ beal_jet f dd /\
        beal_vbound p f x a /\ beal_vbound p f y b
        ==> beal_vbound p f (dd(x * y) - x * dd y - y * dd x) (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  BEAL_JETS_TAC THEN BEAL_JET_UNFOLD_TAC THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(f:complex->real) (x:complex) * (f:complex->real) (y:complex)` THEN
  ASM_SMT_TAC[REAL_NEG_ADD; RPOW_ADD; REAL_LE_MUL2]);;

let BEAL_JET_PROXY = prove
 (`!p f dd x a.
        beal_pabs p f /\ beal_jet f dd /\ beal_vbound p f x a
        ==> beal_jet_proxy p f dd x (dd x) a`,
  SIMP_TAC[beal_jet_proxy; COMPLEX_SUB_REFL; BEAL_VBOUND_ZERO]);;

let BEAL_JET_PROXY_MONO = prove
 (`!p f dd x dx a b.
        beal_pabs p f /\ beal_jet_proxy p f dd x dx a /\ b <= a
        ==> beal_jet_proxy p f dd x dx b`,
  REWRITE_TAC[beal_jet_proxy] THEN MESON_TAC[BEAL_VBOUND_MONO]);;

let BEAL_JET_PROXY_ZERO = prove
 (`!p f dd a.
        beal_pabs p f /\ beal_jet f dd
        ==> beal_jet_proxy p f dd (Cx(&0)) (Cx(&0)) a`,
  SIMP_TAC[beal_jet_proxy; BEAL_JET_D_ZERO; COMPLEX_SUB_REFL;
           BEAL_VBOUND_ZERO]);;

let BEAL_JET_PROXY_ONE = prove
 (`!p f dd.
        beal_pabs p f /\ beal_jet f dd
        ==> beal_jet_proxy p f dd (Cx(&1)) (Cx(&0)) (&0)`,
  SIMP_TAC[beal_jet_proxy; COMPLEX_SUB_RZERO; BEAL_JET_D_ONE;
           BEAL_VEXACT_ONE; BEAL_VEXACT_BOUND]);;

let BEAL_JET_PROXY_ADD = prove
 (`!p f dd x y dx dy a.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd x dx a /\ beal_jet_proxy p f dd y dy a
        ==> beal_jet_proxy p f dd (x + y) (dx + dy) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jet_proxy] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_VBOUND_ADD] THEN
  SUBGOAL_THEN
   `(dd:complex->complex)(x + y) - (dx + dy) =
    ((dd(x + y) - dd x - dd y) + (dd x - dx)) + (dd y - dy)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_VBOUND_ADD; BEAL_JET_ADD_ERR]);;

let BEAL_JET_PROXY_NEG = prove
 (`!p f dd x dx a.
        beal_pabs p f /\ beal_jet f dd /\ beal_jet_proxy p f dd x dx a
        ==> beal_jet_proxy p f dd (--x) (--dx) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jet_proxy] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_VBOUND_NEG] THEN
  SUBGOAL_THEN
   `(dd:complex->complex)(--x) - --dx =
    --((Cx(&0) - dd(--x) - dd x) + (dd x - dx))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_VBOUND_NEG; BEAL_VBOUND_ADD; BEAL_JET_ADD_ERR; COMPLEX_ADD_LINV;
    BEAL_JET_D_ZERO]);;

let BEAL_JET_PROXY_SUB = prove
 (`!p f dd x y dx dy a.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd x dx a /\ beal_jet_proxy p f dd y dy a
        ==> beal_jet_proxy p f dd (x - y) (dx - dy) a`,
  ASM_SMT_TAC[complex_sub; BEAL_JET_PROXY_ADD; BEAL_JET_PROXY_NEG]);;

let BEAL_JET_PROXY_MUL = prove
 (`!p f dd x y dx dy a b.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd x dx a /\ beal_jet_proxy p f dd y dy b
        ==> beal_jet_proxy p f dd (x * y) (x * dy + y * dx) (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jet_proxy] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_VBOUND_MUL] THEN
  SUBGOAL_THEN
   `(dd:complex->complex)(x * y) - (x * dy + y * dx) =
    ((dd(x * y) - x * dd y - y * dd x) + x * (dd y - dy)) + (dd x - dx) * y`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_VBOUND_ADD; BEAL_VBOUND_MUL; BEAL_JET_MUL_ERR]);;

let BEAL_JET_PROXY_DER_IFF = prove
 (`!p f dd x dx a b.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd x dx a /\ b <= a
        ==> (beal_vbound p f (dd x) b <=> beal_vbound p f dx b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jet_proxy] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `dx = (dd:complex->complex) x - (dd x - dx)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_SUB THEN ASM_SIMP_TAC[BEAL_VBOUND_MONO];
    SUBGOAL_THEN `(dd:complex->complex) x = (dd x - dx) + dx` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_VBOUND_ADD THEN ASM_SIMP_TAC[BEAL_VBOUND_MONO]]);;

let BEAL_CYCLIC_JETS_ALGEBRA_POW_STEP = prove
 (`!(x:complex) dx n.
        Cx(&(SUC n)) * x pow (SUC n - 1) * dx =
        x * (Cx(&n) * x pow (n - 1) * dx) + x pow n * dx`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[SUC_SUB1; complex_pow; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_JET_PROXY_POW = prove
 (`!p f dd x dx a n.
        beal_pabs p f /\ beal_jet f dd /\ beal_jet_proxy p f dd x dx a
        ==> beal_jet_proxy p f dd (x pow n)
                           (Cx(&n) * x pow (n - 1) * dx) (&n * a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[complex_pow; COMPLEX_MUL_LZERO; BEAL_JET_PROXY_ONE];
    REWRITE_TAC[BEAL_CYCLIC_JETS_ALGEBRA_POW_STEP; complex_pow; GSYM REAL_OF_NUM_SUC;
      REAL_ARITH `(n + &1) * a = a + n * a`] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_MUL THEN ASM_REWRITE_TAC[]]);;

let BEAL_JET_PROXY_INV = prove
 (`!p f dd x dx a.
        beal_pabs p f /\ beal_jet f dd /\
        beal_jet_proxy p f dd x dx a /\ beal_vexact p f x a
        ==> beal_jet_proxy p f dd (inv x) (--(inv x pow 2) * dx) (--a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(x = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_VEXACT_NE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jet_proxy; BEAL_VEXACT_BOUND; BEAL_VEXACT_INV] THEN
  MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
  MAP_EVERY EXISTS_TAC [`x:complex`; `a:real`] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `x * ((dd:complex->complex) (inv x) - --(inv x pow 2) * dx) =
    x * dd (inv x) + inv x * dx`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(x = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RINV] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `dd:complex->complex`; `x:complex`;
    `inv x:complex`; `dx:complex`; `(dd:complex->complex) (inv x)`;
    `a:real`; `--a:real`] BEAL_JET_PROXY_MUL) THEN
  ASM_SMT_TAC[BEAL_JET_PROXY; COMPLEX_MUL_RINV; BEAL_JET_PROXY_DER_IFF;
    BEAL_JET_D_ONE; BEAL_VEXACT_BOUND; BEAL_VEXACT_INV]);;

(* ------------------------------------------------------------------------- *)
(* All jets: conversions between the two kinds of bounds, monotonicity.      *)
(* ------------------------------------------------------------------------- *)

let BEAL_JEXACT_BOUND = prove
 (`!p (f:complex->real) x a d.
        beal_jexact p f x a d ==> beal_jbound p f x a d`,
  SIMP_TAC[beal_jexact; beal_jbound; BEAL_VEXACT_BOUND]);;

let BEAL_JBOUND_TIGHTEN = prove
 (`!p (f:complex->real) x a b d.
        beal_jbound p f x a d /\ beal_vbound p f x b
        ==> beal_jbound p f x b d`,
  SIMP_TAC[beal_jbound]);;

let BEAL_JBOUND_EXACT = prove
 (`!p (f:complex->real) x a b d.
        beal_jbound p f x a d /\ beal_vexact p f x b
        ==> beal_jexact p f x b d`,
  SIMP_TAC[beal_jbound; beal_jexact]);;

let BEAL_JBOUND_MONO = prove
 (`!p f x a b d e.
        beal_pabs p f /\ beal_jbound p f x a d /\ b <= a /\ e <= d
        ==> beal_jbound p f x b e`,
  REWRITE_TAC[beal_jbound] THEN MESON_TAC[BEAL_VBOUND_MONO]);;

let BEAL_JEXACT_MONO = prove
 (`!p f x a d e.
        beal_pabs p f /\ beal_jexact p f x a d /\ e <= d
        ==> beal_jexact p f x a e`,
  REWRITE_TAC[beal_jexact] THEN MESON_TAC[BEAL_VBOUND_MONO]);;

let BEAL_JBOUND_DER_VAL = prove
 (`!p f x a d.
        beal_pabs p f /\ beal_jbound p f x a d ==> beal_vbound p f x d`,
  ASM_SMT_TAC[beal_jbound; BEAL_JET_ID]);;

let BEAL_JEXACT_LE = prove
 (`!p f x a d. beal_pabs p f /\ beal_jexact p f x a d ==> d <= a`,
  ASM_SMT_TAC[BEAL_VEXACT_BOUND_IFF; beal_jexact; BEAL_JBOUND_DER_VAL; BEAL_JEXACT_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* All jets: zero, one, sums and differences.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_JBOUND_ZERO = prove
 (`!p f a d. beal_pabs p f ==> beal_jbound p f (Cx(&0)) a d`,
  SIMP_TAC[beal_jbound; BEAL_VBOUND_ZERO; BEAL_JET_D_ZERO]);;

let BEAL_JEXACT_ONE = prove
 (`!p f. beal_pabs p f ==> beal_jexact p f (Cx(&1)) (&0) (&0)`,
  SIMP_TAC[beal_jexact; BEAL_VEXACT_ONE; BEAL_JET_D_ONE]);;

let BEAL_JBOUND_ADD = prove
 (`!p f x y a d.
        beal_pabs p f /\ beal_jbound p f x a d /\ beal_jbound p f y a d
        ==> beal_jbound p f (x + y) a d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vbound p f (x:complex) d /\ beal_vbound p f (y:complex) d`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_DER_VAL]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jbound])) THEN
  ASM_SIMP_TAC[beal_jbound; BEAL_VBOUND_ADD] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `dd:complex->complex`; `x + y:complex`;
                `(dd:complex->complex) x + dd y`; `d:real`; `d:real`]
    BEAL_JET_PROXY_DER_IFF) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; BEAL_JET_PROXY_ADD; BEAL_JET_PROXY;
               BEAL_VBOUND_ADD]);;

let BEAL_JBOUND_ADD_MIN = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jbound p f x a d /\ beal_jbound p f y b e
        ==> beal_jbound p f (x + y) (min a b) (min d e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_ADD THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC BEAL_JBOUND_MONO THENL
   [MAP_EVERY EXISTS_TAC [`a:real`; `d:real`];
    MAP_EVERY EXISTS_TAC [`b:real`; `e:real`]] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_JBOUND_NEG = prove
 (`!p f x a d.
        beal_pabs p f /\ beal_jbound p f x a d
        ==> beal_jbound p f (--x) a d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vbound p f (x:complex) d` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_DER_VAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jbound]) THEN
  ASM_SIMP_TAC[beal_jbound; BEAL_VBOUND_NEG] THEN
  ASM_SMT_TAC[BEAL_JET_PROXY_DER_IFF; REAL_LE_REFL; BEAL_JET_PROXY_NEG; BEAL_JET_PROXY;
    BEAL_VBOUND_NEG]);;

let BEAL_JEXACT_NEG = prove
 (`!p f x a d.
        beal_pabs p f /\ beal_jexact p f x a d
        ==> beal_jexact p f (--x) a d`,
  ASM_SMT_TAC[BEAL_JBOUND_EXACT; BEAL_JBOUND_NEG; BEAL_JEXACT_BOUND; BEAL_VEXACT_NEG;
    beal_jexact]);;

let BEAL_JBOUND_SUB = prove
 (`!p f x y a d.
        beal_pabs p f /\ beal_jbound p f x a d /\ beal_jbound p f y a d
        ==> beal_jbound p f (x - y) a d`,
  ASM_SIMP_TAC[complex_sub; BEAL_JBOUND_ADD; BEAL_JBOUND_NEG]);;

let BEAL_JEXACT_ADD_OF_LT = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jexact p f x a d /\ beal_jbound p f y b e /\
        a < b
        ==> beal_jexact p f (x + y) a (min d e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_EXACT THEN
  EXISTS_TAC `min a b:real` THEN ASM_SMT_TAC[BEAL_JBOUND_ADD_MIN; BEAL_JEXACT_BOUND;
    BEAL_VEXACT_ADD_OF_LT; beal_jexact; beal_jbound]);;

(* ------------------------------------------------------------------------- *)
(* All jets: products, inverses, quotients, powers, roots.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_JBOUND_MUL = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jbound p f x a d /\ beal_jbound p f y b e
        ==> beal_jbound p f (x * y) (a + b) (min (a + e) (b + d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_vbound p f (y:complex) e` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JBOUND_DER_VAL]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jbound])) THEN
  ASM_SIMP_TAC[beal_jbound; BEAL_VBOUND_MUL] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `dd:complex->complex`; `x * y:complex`;
                `x * (dd:complex->complex) y + y * dd x`; `a + e:real`;
                `min (a + e) (b + d):real`]
    BEAL_JET_PROXY_DER_IFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `min x y <= x`; BEAL_JET_PROXY_MUL; BEAL_JET_PROXY];
    ASM_SIMP_TAC[BEAL_VBOUND_ADD_MIN; BEAL_VBOUND_MUL]]);;

let BEAL_JEXACT_MUL = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jexact p f x a d /\ beal_jexact p f y b e
        ==> beal_jexact p f (x * y) (a + b) (min (a + e) (b + d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_EXACT THEN
  EXISTS_TAC `a + b:real` THEN ASM_SMT_TAC[BEAL_JBOUND_MUL; BEAL_JEXACT_BOUND;
    BEAL_VEXACT_MUL; beal_jexact]);;

let BEAL_JEXACT_INV = prove
 (`!p f x a d.
        beal_pabs p f /\ beal_jexact p f x a d
        ==> beal_jexact p f (inv x) (--a) (d - &2 * a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(d:real) <= a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JEXACT_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jexact]) THEN
  ASM_SIMP_TAC[beal_jexact; BEAL_VEXACT_INV] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `dd:complex->complex`; `inv x:complex`;
    `--(inv x pow 2) * (dd:complex->complex) x`; `--a:real`;
    `d - &2 * a:real`] BEAL_JET_PROXY_DER_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JET_PROXY_INV THEN ASM_SMT_TAC[BEAL_JET_PROXY; BEAL_VEXACT_BOUND];
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `d - &2 * a = &2 * --a + d` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_VBOUND_MUL THEN ASM_SMT_TAC[BEAL_VBOUND_NEG; BEAL_VBOUND_POW;
    BEAL_VEXACT_BOUND; BEAL_VEXACT_INV]);;

let BEAL_JBOUND_DIV = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jbound p f x a d /\ beal_jexact p f y b e
        ==> beal_jbound p f (x / y) (a - b)
                        (min (a + (e - &2 * b)) (--b + d))`,
  ASM_SMT_TAC[complex_div; real_sub; BEAL_JBOUND_MUL; BEAL_JEXACT_BOUND; BEAL_JEXACT_INV]);;

let BEAL_JBOUND_MUL_LOSS = prove
 (`!p f x y a b d.
        beal_pabs p f /\
        beal_jbound p f x a (a - d) /\ beal_jbound p f y b (b - d)
        ==> beal_jbound p f (x * y) (a + b) (a + b - d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`a + b:real`; `min (a + (b - d)) (b + (a - d)):real`] THEN
  ASM_SIMP_TAC[BEAL_JBOUND_MUL; REAL_LE_REFL] THEN REAL_ARITH_TAC);;

let BEAL_JBOUND_DIV_LOSS = prove
 (`!p f x y a b d.
        beal_pabs p f /\
        beal_jbound p f x a (a - d) /\ beal_jexact p f y b (b - d)
        ==> beal_jbound p f (x / y) (a - b) (a - b - d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`a - b:real`; `min (a + ((b - d) - &2 * b)) (--b + (a - d)):real`] THEN
  ASM_SIMP_TAC[BEAL_JBOUND_DIV; REAL_LE_REFL] THEN REAL_ARITH_TAC);;

let BEAL_JEXACT_DIV = prove
 (`!p f x y a b d e.
        beal_pabs p f /\ beal_jexact p f x a d /\ beal_jexact p f y b e
        ==> beal_jexact p f (x / y) (a - b)
                        (min (a + (e - &2 * b)) (--b + d))`,
  ASM_SMT_TAC[complex_div; real_sub; BEAL_JEXACT_MUL; BEAL_JEXACT_INV]);;

let BEAL_JEXACT_MUL_LOSS = prove
 (`!p f x y a b d.
        beal_pabs p f /\
        beal_jexact p f x a (a - d) /\ beal_jexact p f y b (b - d)
        ==> beal_jexact p f (x * y) (a + b) (a + b - d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `min (a + (b - d)) (b + (a - d)):real` THEN
  ASM_SIMP_TAC[BEAL_JEXACT_MUL] THEN REAL_ARITH_TAC);;

let BEAL_JEXACT_DIV_LOSS = prove
 (`!p f x y a b d.
        beal_pabs p f /\
        beal_jexact p f x a (a - d) /\ beal_jexact p f y b (b - d)
        ==> beal_jexact p f (x / y) (a - b) (a - b - d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JEXACT_MONO THEN
  EXISTS_TAC `min (a + ((b - d) - &2 * b)) (--b + (a - d)):real` THEN
  ASM_SIMP_TAC[BEAL_JEXACT_DIV] THEN REAL_ARITH_TAC);;

let BEAL_JEXACT_POW_LOSS = prove
 (`!p f x a d n.
        beal_pabs p f /\ beal_jexact p f x a (a - d)
        ==> beal_jexact p f (x pow n) (&n * a) (&n * a - d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[complex_pow; BEAL_JEXACT_MONO; BEAL_JEXACT_ONE;
      BEAL_JEXACT_LE];
    ASM_SMT_TAC[complex_pow; BEAL_JEXACT_MUL_LOSS]]);;

let BEAL_JEXACT_OF_POW = prove
 (`!p f x a b d n.
        beal_pabs p f /\ beal_jexact p f (x pow n) a (a - d) /\
        beal_vexact p f (Cx(&n)) b
        ==> beal_jexact p f x (a / &n) (a / &n - d - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&n = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:real) - d <= a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JEXACT_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_jexact]) THEN
  SUBGOAL_THEN `beal_vexact p f x (a / &n)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_VEXACT_OF_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_jexact] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_VEXACT_CANCEL_LEFT THEN
  MAP_EVERY EXISTS_TAC
   [`Cx(&n) * (x:complex) pow (n - 1)`; `b + &(n - 1) * (a / &n)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_VEXACT_MUL; BEAL_VEXACT_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b + &(n - 1) * a / &n) + a / &n - d - b = a - d`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
    UNDISCH_TAC `~(&n = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`; `dd:complex->complex`; `(x:complex) pow n`;
    `Cx(&n) * (x:complex) pow (n - 1) * (dd:complex->complex) x`; `a:real`;
    `a - d:real`] BEAL_JET_PROXY_DER_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a = &n * a / &n` (fun th ->
      GEN_REWRITE_TAC RAND_CONV [th])
    THENL
     [UNDISCH_TAC `~(&n = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JET_PROXY_POW THEN ASM_SMT_TAC[BEAL_JET_PROXY; BEAL_VEXACT_BOUND];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;
