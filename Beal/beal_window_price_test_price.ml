(* ========================================================================= *)
(* Price oracles: the price of a test is a single number; affine             *)
(* expressions in prices; transfer of affine inequalities from a family of   *)
(* oracles to an oracle; agreement on the tests without windows.             *)
(*                                                                           *)
(*   :beal_wp_test_price           the type of the oracles:                  *)
(*                                 beal_env->beal_wp_test->real              *)
(*   b A t                         the price of the test t on A              *)
(*   beal_wp_test_price_aff k f    f is an affine expression in prices       *)
(*   BEAL_WP_TEST_PRICE_AFF_CONST, _AFF_COST, _AFF_ADD, _AFF_CONST_MUL       *)
(*                                 its rules                                 *)
(*   BEAL_WP_TEST_PRICE_AFF_NEG, _AFF_SUB, _AFF_MUL_CONST, _AFF_DIV_CONST,   *)
(*   _AFF_SUM                      further closure properties                *)
(*   beal_wp_test_price_transfer k b s                                       *)
(*                                 the oracle b can be simulated, for        *)
(*                                 affine inequalities, by the oracles of    *)
(*                                 the set s                                 *)
(*   BEAL_WP_TEST_PRICE_TRANSFER_LE, _TRANSFER_EQ, _TRANSFER_NONEMPTY,       *)
(*   _TRANSFER_OF_MEM, _TRANSFER_TRANS, _TRANSFER_MONO                       *)
(*                                 its laws                                  *)
(*   beal_wp_test_price_same_taps k b b'                                     *)
(*                                 b and b' agree on all windowless tests    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A test price is ANY function b:beal_env->beal_wp_test->real; the price  *)
(*   of a test t on A is b A t. Only the values at the VALID arguments       *)
(*   (FINITE and nonempty carrier of A, beal_wp_test k A t) count.           *)
(* - beal_wp_test_price_aff is an inductive predicate on functionals of      *)
(*   test prices; its rule _AFF_COST is for valid arguments only, so an      *)
(*   affine functional takes equal values at oracles that agree at the       *)
(*   valid arguments.                                                        *)
(* - A family of oracles c i (indexed by the scaled models, by some of       *)
(*   them, by an index type) enters beal_wp_test_price_transfer only         *)
(*   through its range: it is the SET s of the oracles c i. That P (c i)     *)
(*   holds for all i is !c. c IN s ==> P c; for s = {c i | i IN J} or        *)
(*   IMAGE c J rewrite with FORALL_IN_GSPEC, FORALL_IN_IMAGE. That the       *)
(*   family is not empty is ~(s = {}).                                       *)
(* - Finite sums are sum s with FINITE s (BEAL_WP_TEST_PRICE_AFF_SUM is      *)
(*   false for infinite s: the support of the summands depends on b).        *)
(* - BEAL_WP_TEST_PRICE_TRANSFER_OF_MEM is for b IN s,                       *)
(*   BEAL_WP_TEST_PRICE_TRANSFER_MONO for s SUBSET s'.                       *)
(* Inputs: Beal/beal_window_price_test.ml (tests, beal_wp_test_taps).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 31 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_test.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Test prices: an oracle telling the total price of any test (on any        *)
(* environment with finite nonempty carrier).                                *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_test_price",`:beal_env->beal_wp_test->real`);;

(* ------------------------------------------------------------------------- *)
(* Affine expressions in prices.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PRICE_AFF_RULES,BEAL_WP_TEST_PRICE_AFF_INDUCT,
    BEAL_WP_TEST_PRICE_AFF_CASES = new_inductive_definition
 `(!c. beal_wp_test_price_aff (k:K ring) (\b:beal_wp_test_price. c)) /\
  (!A t. FINITE (beal_cone_env_carrier A) /\
         ~(beal_cone_env_carrier A = {}) /\ beal_wp_test k A t
         ==> beal_wp_test_price_aff k (\b:beal_wp_test_price. b A t)) /\
  (!f g. beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g
         ==> beal_wp_test_price_aff k (\b. f b + g b)) /\
  (!c f. beal_wp_test_price_aff k f
         ==> beal_wp_test_price_aff k (\b. c * f b))`;;

let BEAL_WP_TEST_PRICE_AFF_CONST = prove
 (`!(k:K ring) c. beal_wp_test_price_aff k (\b. c)`,
  REWRITE_TAC[BEAL_WP_TEST_PRICE_AFF_RULES]);;

let BEAL_WP_TEST_PRICE_AFF_COST = prove
 (`!(k:K ring) A t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\ beal_wp_test k A t
        ==> beal_wp_test_price_aff k (\b. b A t)`,
  REWRITE_TAC[BEAL_WP_TEST_PRICE_AFF_RULES]);;

let BEAL_WP_TEST_PRICE_AFF_ADD = prove
 (`!(k:K ring) f g.
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g
        ==> beal_wp_test_price_aff k (\b. f b + g b)`,
  REWRITE_TAC[BEAL_WP_TEST_PRICE_AFF_RULES]);;

let BEAL_WP_TEST_PRICE_AFF_CONST_MUL = prove
 (`!(k:K ring) c f.
        beal_wp_test_price_aff k f
        ==> beal_wp_test_price_aff k (\b. c * f b)`,
  REWRITE_TAC[BEAL_WP_TEST_PRICE_AFF_RULES]);;

(* ------------------------------------------------------------------------- *)
(* Transfer: the oracle b can be simulated, for affine inequalities, by the  *)
(* oracles of the set s.                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_wp_test_price_transfer = new_definition
 `beal_wp_test_price_transfer (k:K ring) (b:beal_wp_test_price)
                              (s:beal_wp_test_price->bool) <=>
    !f g. beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g /\
          (!c. c IN s ==> f c <= g c)
          ==> f b <= g b`;;

let BEAL_WP_TEST_PRICE_TRANSFER_LE = prove
 (`!(k:K ring) b s f g.
        beal_wp_test_price_transfer k b s /\
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g /\
        (!c. c IN s ==> f c <= g c)
        ==> f b <= g b`,
  REWRITE_TAC[beal_wp_test_price_transfer] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Laws of affine expressions and of transfer.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PRICE_AFF_NEG = prove
 (`!(k:K ring) f.
        beal_wp_test_price_aff k f ==> beal_wp_test_price_aff k (\b. --(f b))`,
  ONCE_REWRITE_TAC[REAL_NEG_MINUS1] THEN
  SIMP_TAC[BEAL_WP_TEST_PRICE_AFF_CONST_MUL]);;

let BEAL_WP_TEST_PRICE_AFF_SUB = prove
 (`!(k:K ring) f g.
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g
        ==> beal_wp_test_price_aff k (\b. f b - g b)`,
  SIMP_TAC[real_sub; BEAL_WP_TEST_PRICE_AFF_ADD; BEAL_WP_TEST_PRICE_AFF_NEG]);;

let BEAL_WP_TEST_PRICE_AFF_MUL_CONST = prove
 (`!(k:K ring) f c.
        beal_wp_test_price_aff k f ==> beal_wp_test_price_aff k (\b. f b * c)`,
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  SIMP_TAC[BEAL_WP_TEST_PRICE_AFF_CONST_MUL]);;

let BEAL_WP_TEST_PRICE_AFF_DIV_CONST = prove
 (`!(k:K ring) f c.
        beal_wp_test_price_aff k f ==> beal_wp_test_price_aff k (\b. f b / c)`,
  SIMP_TAC[real_div; BEAL_WP_TEST_PRICE_AFF_MUL_CONST]);;

let BEAL_WP_TEST_PRICE_AFF_SUM = prove
 (`!(k:K ring) (s:I->bool) f.
        FINITE s /\ (!i. i IN s ==> beal_wp_test_price_aff k (\b. f b i))
        ==> beal_wp_test_price_aff k (\b. sum s (\i. f b i))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AFF_CONST; BEAL_WP_TEST_PRICE_AFF_ADD]);;

let BEAL_WP_TEST_PRICE_TRANSFER_EQ = prove
 (`!(k:K ring) b s f g.
        beal_wp_test_price_transfer k b s /\
        beal_wp_test_price_aff k f /\ beal_wp_test_price_aff k g /\
        (!c. c IN s ==> f c = g c)
        ==> f b = g b`,
  ASM_SMT_TAC[beal_wp_test_price_transfer]);;

let BEAL_WP_TEST_PRICE_TRANSFER_NONEMPTY = prove
 (`!(k:K ring) b s. beal_wp_test_price_transfer k b s ==> ~(s = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test_price_transfer] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\b:beal_wp_test_price. &1`; `\b:beal_wp_test_price. &0`]) THEN
  REWRITE_TAC[BEAL_WP_TEST_PRICE_AFF_CONST; NOT_IN_EMPTY] THEN
  REAL_ARITH_TAC);;

(* An oracle of the family *)
let BEAL_WP_TEST_PRICE_TRANSFER_OF_MEM = prove
 (`!(k:K ring) b s. b IN s ==> beal_wp_test_price_transfer k b s`,
  REWRITE_TAC[beal_wp_test_price_transfer] THEN MESON_TAC[]);;

let BEAL_WP_TEST_PRICE_TRANSFER_TRANS = prove
 (`!(k:K ring) b s s'.
        beal_wp_test_price_transfer k b s /\
        (!c. c IN s ==> beal_wp_test_price_transfer k c s')
        ==> beal_wp_test_price_transfer k b s'`,
  REWRITE_TAC[beal_wp_test_price_transfer] THEN MESON_TAC[]);;

(* A larger family *)
let BEAL_WP_TEST_PRICE_TRANSFER_MONO = prove
 (`!(k:K ring) b s s'.
        beal_wp_test_price_transfer k b s /\ s SUBSET s'
        ==> beal_wp_test_price_transfer k b s'`,
  REWRITE_TAC[beal_wp_test_price_transfer; SUBSET] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Agreement on all windowless tests.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_wp_test_price_same_taps = new_definition
 `beal_wp_test_price_same_taps (k:K ring) (b:beal_wp_test_price)
                               (b':beal_wp_test_price) <=>
    !A t. FINITE (beal_cone_env_carrier A) /\
          ~(beal_cone_env_carrier A = {}) /\ beal_wp_test k A t /\
          beal_wp_test_taps t
          ==> b A t = b' A t`;;

type_invention_error := false;;
