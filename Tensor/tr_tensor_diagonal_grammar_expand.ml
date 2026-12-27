(* ------------------------------------------------------------------------- *)
(* The catalog of a compression round (patch width 2w): parts touching a     *)
(* terminal or with positive heat cool by one degree (exponent 0), the other *)
(* parts use the patch expansion with heat on the alternatives near the ends *)
(* of the exponent window. Four new charges (volume, negated old exponent,   *)
(* scaled low count, new exponent) extend the gate, which on accepted inputs *)
(* of bounded volume implements the filter tr_tensor_diagonal_clip           *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM). Local bounds of the       *)
(* alternatives (tr_tensor_diagonal_grammar_params_alt_bounds), the catalog  *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG), the invariant                *)
(* tr_tensor_diagonal_grammar_well of the output kit                         *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_WELL), factor bounds, and the  *)
(* joint numerical and expense estimates                                     *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_VALUE, _PARAMS_JOINT_SHRINK).    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_grammar_replace.ml,    *)
(* Tensor/tr_tensor_diagonal_grammar_reset.ml,                               *)
(* Tensor/tr_tensor_diagonal_grammar_knit.ml and                             *)
(* Tensor/tr_tensor_diagonal_clip.ml):                                       *)
(* - The parameters (a, K, M) are a define_type record of type               *)
(*   tr_tensor_diagonal_grammar_params with validity                         *)
(*   tr_tensor_diagonal_grammar_params p (0 < a, 0 < K); the components K,   *)
(*   M and the derived constants B, F, C, L, H are written with capital      *)
(*   letters (tr_tensor_diagonal_grammar_params_K, _params_M, _params_B,     *)
(*   _params_F, _params_C, _params_L, _params_H).                            *)
(* - The four new coordinates are the constructors                           *)
(*   tr_tensor_diagonal_grammar_field4_vol, _field4_neg, _field4_low,        *)
(*   _field4_exponent of the enumerated type                                 *)
(*   tr_tensor_diagonal_grammar_field4. The extended statistics are the sum  *)
(*   type D + tr_tensor_diagonal_grammar_field4 with the carrier             *)
(*   tr_tensor_diagonal_grammar_extended Dx (INL of the carrier Dx, all      *)
(*   INR); TR_TENSOR_DIAGONAL_GRAMMAR_EXTENDED_CARD states FINITE and CARD.  *)
(* - Gates: tr_tensor_diagonal_grammar_gate_ok quantifies over the           *)
(*   coordinate set of the gate (tr_tensor_diagonal_cost_gate_D G). The      *)
(*   extended gate tr_tensor_diagonal_grammar_params_gate p w N G has the    *)
(*   coordinate set tr_tensor_diagonal_grammar_extended                      *)
(*   (tr_tensor_diagonal_cost_gate_D G).                                     *)
(*   tr_tensor_diagonal_grammar_params_tariff restricts the old charges to   *)
(*   the coordinate set of the gate: the catalog charges then vanish outside *)
(*   the extended coordinate set, as the invariant                           *)
(*   tr_tensor_diagonal_grammar_well of                                      *)
(*   Tensor/tr_tensor_diagonal_grammar_reset.ml requires (charges vanish     *)
(*   outside Dx). tr_tensor_diagonal_cost_gate_accept, _cost_gate_exponent   *)
(*   and _cost_gate_coeff only read coordinates of the gate, so the          *)
(*   restriction does not affect                                             *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM, _PARAMS_EXPONENT_SUM and  *)
(*   _PARAMS_JOINT_VALUE. Sums of charge functions are pointwise isum over a *)
(*   finite index set Ix.                                                    *)
(* - Decks: U is a cut deck of type                                          *)
(*   (D,I,K,R,S)tr_tensor_diagonal_grammar_cut_deck with validity            *)
(*   tr_tensor_diagonal_grammar_cut_deck b                                   *)
(*   (tr_tensor_diagonal_grammar_params_rate p)                              *)
(*   (tr_tensor_diagonal_grammar_params_K p) U (a hypothesis where it is     *)
(*   used); descriptors are the members of                                   *)
(*   tr_tensor_diagonal_grammar_cut_deck_desc b                              *)
(*   (tr_tensor_diagonal_grammar_params_K p) U, and their size, terms, mass, *)
(*   cost, k and value are written as in                                     *)
(*   Tensor/tr_tensor_diagonal_grammar_replace.ml.                           *)
(*   tr_tensor_diagonal_grammar_ready and tr_tensor_diagonal_grammar_well    *)
(*   take the statistics carrier: here the coordinate set of the gate G.     *)
(*   tr_tensor_diagonal_grammar_params_allowance, _params_alt_bounds,        *)
(*   _params_correct take b and U.                                           *)
(* - Catalogs: a catalog for U over the extended statistics has the type     *)
(*   (E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog with E the sum type  *)
(*   D + tr_tensor_diagonal_grammar_field4;                                  *)
(*   tr_tensor_diagonal_grammar_params_correct includes the catalog          *)
(*   validity; the alternatives of the catalog that                          *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG provides have states in num   *)
(*   (deck rules are restated with                                           *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ALT_RESTATE). The number of         *)
(*   alternatives of d is CARD of                                            *)
(*   tr_tensor_diagonal_grammar_cut_deck_catalog_J A d.                      *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_VALUE: the index sets are       *)
(*   finite sets Ix, Ys and a family J of finite sets; choices are members   *)
(*   of cartesian_product Ix J; the hypotheses on x, v, e hold on the        *)
(*   carriers.                                                               *)
(* - The lemmas TR_TENSOR_DIAGONAL_GEXP_... are internal, among them the     *)
(*   lemmas for TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG and for the        *)
(*   bounds TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_...:                   *)
(*   TR_TENSOR_DIAGONAL_GEXP_COOLED_BOUNDS, _GEXP_COOLED_VALID,              *)
(*   _GEXP_FRESH_BOUNDS, _GEXP_FRESH_VALID, _GEXP_MILD, _GEXP_ALTERNATIVES,  *)
(*   _GEXP_FULL_RECORDS.                                                     *)
(* - Further statements: TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_GATE (validity    *)
(*   and coordinate set of the extended gate), _PARAMS_TARIFF_OUTSIDE, and   *)
(*   the transport TR_TENSOR_DIAGONAL_GRAMMAR_KITS_TO_NUM of a family of     *)
(*   kits with a gate to records, keys and statistics in num (for            *)
(*   Tensor/tr_tensor_diagonal_grammar_step.ml: the statistics type grows by *)
(*   tr_tensor_diagonal_grammar_field4 at each round): it preserves kit      *)
(*   validity, tr_tensor_diagonal_grammar_well,                              *)
(*   tr_tensor_diagonal_grammar_gate_ok, the size of the coordinate set,     *)
(*   bundle values and tr_tensor_diagonal_grammar_budgeted.                  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_clip.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_reset.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Parameters.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_INDUCT,tr_tensor_diagonal_grammar_params_RECURSION = define_type
 "tr_tensor_diagonal_grammar_params = tr_tensor_diagonal_grammar_mk_params num num num";;

let tr_tensor_diagonal_grammar_params_a = define
 `tr_tensor_diagonal_grammar_params_a (tr_tensor_diagonal_grammar_mk_params a k m) = a`;;

let tr_tensor_diagonal_grammar_params_K = define
 `tr_tensor_diagonal_grammar_params_K (tr_tensor_diagonal_grammar_mk_params a k m) = k`;;

let tr_tensor_diagonal_grammar_params_M = define
 `tr_tensor_diagonal_grammar_params_M (tr_tensor_diagonal_grammar_mk_params a k m) = m`;;

let tr_tensor_diagonal_grammar_params = new_definition
 `tr_tensor_diagonal_grammar_params p <=>
    0 < tr_tensor_diagonal_grammar_params_a p /\ 0 < tr_tensor_diagonal_grammar_params_K p`;;

let tr_tensor_diagonal_grammar_patch_bits = new_definition
 `tr_tensor_diagonal_grammar_patch_bits w = 2 * w`;;

let tr_tensor_diagonal_grammar_params_rate = new_definition
 `tr_tensor_diagonal_grammar_params_rate p = 12 * tr_tensor_diagonal_grammar_params_a p`;;

let tr_tensor_diagonal_grammar_params_q = new_definition
 `tr_tensor_diagonal_grammar_params_q p =
    4 * tr_tensor_diagonal_grammar_params_a p * (tr_tensor_diagonal_grammar_params_K p + 1)`;;

let tr_tensor_diagonal_grammar_params_damage = new_definition
 `tr_tensor_diagonal_grammar_params_damage p =
    48 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p *
    tr_tensor_diagonal_grammar_params_q p EXP tr_tensor_diagonal_grammar_params_K p`;;

let tr_tensor_diagonal_grammar_params_B = new_definition
 `tr_tensor_diagonal_grammar_params_B p = 2 * tr_tensor_diagonal_grammar_params_damage p`;;

let tr_tensor_diagonal_grammar_params_F = new_definition
 `tr_tensor_diagonal_grammar_params_F p = 1000 * (tr_tensor_diagonal_grammar_params_K p + 1)`;;

let tr_tensor_diagonal_grammar_params_C = new_definition
 `tr_tensor_diagonal_grammar_params_C p =
    tr_tensor_diagonal_grammar_params_F p * (12 * tr_tensor_diagonal_grammar_params_K p) +
    2 * tr_tensor_diagonal_grammar_params_F p + 4`;;

let tr_tensor_diagonal_grammar_params_L = new_definition
 `tr_tensor_diagonal_grammar_params_L p =
    MAX (8 * tr_tensor_diagonal_grammar_params_B p * (tr_tensor_diagonal_grammar_params_C p + 2))
        (2 * tr_tensor_diagonal_grammar_params_M p + 1)`;;

let tr_tensor_diagonal_grammar_params_H = new_definition
 `tr_tensor_diagonal_grammar_params_H p =
    2 * tr_tensor_diagonal_grammar_params_B p * tr_tensor_diagonal_grammar_params_L p`;;

let tr_tensor_diagonal_grammar_params_bits = new_definition
 `tr_tensor_diagonal_grammar_params_bits p w =
    tr_tensor_diagonal_grammar_params_F p * tr_tensor_diagonal_grammar_patch_bits w`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS = prove
 (`!p. tr_tensor_diagonal_grammar_params p ==> 0 < tr_tensor_diagonal_grammar_params_q p`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params; tr_tensor_diagonal_grammar_params_q; LT_MULT] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_BPOS = prove
 (`!p. tr_tensor_diagonal_grammar_params p ==> 0 < tr_tensor_diagonal_grammar_params_B p`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS; tr_tensor_diagonal_grammar_params;
    tr_tensor_diagonal_grammar_params_B; tr_tensor_diagonal_grammar_params_damage; LT_MULT;
    EXP_LT_0]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_RATE_POS = prove
 (`!p. tr_tensor_diagonal_grammar_params p ==> 0 < tr_tensor_diagonal_grammar_params_rate p`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params; tr_tensor_diagonal_grammar_params_rate; LT_MULT] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ML = prove
 (`!p. 2 * tr_tensor_diagonal_grammar_params_M p < tr_tensor_diagonal_grammar_params_L p`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_L] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LPOS = prove
 (`!p. 0 < tr_tensor_diagonal_grammar_params_L p`,
  MESON_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ML; ARITH_RULE `2 * m < l ==> 0 < l`]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LH = prove
 (`!p. tr_tensor_diagonal_grammar_params p
       ==> tr_tensor_diagonal_grammar_params_L p <= tr_tensor_diagonal_grammar_params_H p`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_BPOS) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_H] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `1 * l <= x ==> l <= x`) THEN
  REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC);;

let tr_tensor_diagonal_grammar_params_low = new_definition
 `tr_tensor_diagonal_grammar_params_low p w (e:int) =
    if &2 * e <= --(&(tr_tensor_diagonal_grammar_params_L p)) * &(tr_tensor_diagonal_grammar_patch_bits w)
    then 1 else 0`;;

let tr_tensor_diagonal_grammar_params_high = new_definition
 `tr_tensor_diagonal_grammar_params_high p w (e:int) =
    if &2 * &(tr_tensor_diagonal_grammar_params_B p) * &(tr_tensor_diagonal_grammar_params_L p) *
       &(tr_tensor_diagonal_grammar_patch_bits w) <= e
    then 1 else 0`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LOW_LE_ONE = prove
 (`!p w e. tr_tensor_diagonal_grammar_params_low p w e <= 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_low] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Gate extension.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_gate_ok = new_definition
 `tr_tensor_diagonal_grammar_gate_ok (G:(D)tr_tensor_diagonal_cost_gate) S <=>
    (!d. d IN tr_tensor_diagonal_cost_gate_D G ==> abs (tr_tensor_diagonal_cost_gate_slope G d) <= &1) /\
    (!d. d IN tr_tensor_diagonal_cost_gate_D G ==> abs (tr_tensor_diagonal_cost_gate_limit G d) <= &S) /\
    tr_tensor_diagonal_cost_gate_slope G (tr_tensor_diagonal_cost_gate_tau G) = &1 /\
    tr_tensor_diagonal_cost_gate_limit G (tr_tensor_diagonal_cost_gate_tau G) = &0`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_GATE_OK_NONPOS = prove
 (`!(G:(D)tr_tensor_diagonal_cost_gate) S j q.
     tr_tensor_diagonal_cost_gate G /\ tr_tensor_diagonal_grammar_gate_ok G S /\
     tr_tensor_diagonal_cost_gate_accept G j q
     ==> tr_tensor_diagonal_cost_gate_exponent G j q <= &0`,
  ASM_SMT_TAC[tr_tensor_diagonal_cost_gate; tr_tensor_diagonal_grammar_gate_ok;
    tr_tensor_diagonal_cost_gate_accept; tr_tensor_diagonal_cost_gate_exponent]);;

let tr_tensor_diagonal_grammar_field4_INDUCT,tr_tensor_diagonal_grammar_field4_RECURSION = define_type
 "tr_tensor_diagonal_grammar_field4 =
    tr_tensor_diagonal_grammar_field4_vol | tr_tensor_diagonal_grammar_field4_neg |
    tr_tensor_diagonal_grammar_field4_low | tr_tensor_diagonal_grammar_field4_exponent";;

let tr_tensor_diagonal_grammar_extended = new_definition
 `tr_tensor_diagonal_grammar_extended (Dx:D->bool) =
    IMAGE INL Dx UNION IMAGE INR (:tr_tensor_diagonal_grammar_field4)`;;

let TR_TENSOR_DIAGONAL_GEXP_FIELD4_UNIV = prove
 (`(:tr_tensor_diagonal_grammar_field4) =
   {tr_tensor_diagonal_grammar_field4_vol, tr_tensor_diagonal_grammar_field4_neg,
    tr_tensor_diagonal_grammar_field4_low, tr_tensor_diagonal_grammar_field4_exponent}`,
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC tr_tensor_diagonal_grammar_field4_INDUCT THEN REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_EXTENDED_CARD = prove
 (`!Dx:D->bool.
     FINITE Dx
     ==> FINITE (tr_tensor_diagonal_grammar_extended Dx) /\
         CARD (tr_tensor_diagonal_grammar_extended Dx) = CARD Dx + 4`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_extended; TR_TENSOR_DIAGONAL_GEXP_FIELD4_UNIV;
    IMAGE_CLAUSES; FINITE_UNION; FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY; EXTENSION; IN_INTER; IN_IMAGE;
      IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY]);;

let tr_tensor_diagonal_grammar_four = define
 `(tr_tensor_diagonal_grammar_four (old:D->int) v n l e (INL d) = old d) /\
  (tr_tensor_diagonal_grammar_four (old:D->int) v n l e (INR tr_tensor_diagonal_grammar_field4_vol) = v) /\
  (tr_tensor_diagonal_grammar_four (old:D->int) v n l e (INR tr_tensor_diagonal_grammar_field4_neg) = n) /\
  (tr_tensor_diagonal_grammar_four (old:D->int) v n l e (INR tr_tensor_diagonal_grammar_field4_low) = l) /\
  (tr_tensor_diagonal_grammar_four (old:D->int) v n l e (INR tr_tensor_diagonal_grammar_field4_exponent) = e)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_FOUR_BOUND = prove
 (`!(Dx:D->bool) A old v n l e.
     (!d. d IN Dx ==> abs (old d) <= A) /\ abs v <= A /\ abs n <= A /\ abs l <= A /\ abs e <= A
     ==> !d. d IN tr_tensor_diagonal_grammar_extended Dx
             ==> abs (tr_tensor_diagonal_grammar_four old v n l e d) <= A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_extended; IN_IMAGE; tr_tensor_diagonal_grammar_four];
    MATCH_MP_TAC tr_tensor_diagonal_grammar_field4_INDUCT THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_four]]);;

let tr_tensor_diagonal_grammar_params_gate = new_definition
 `tr_tensor_diagonal_grammar_params_gate p w N (G:(D)tr_tensor_diagonal_cost_gate) =
    tr_tensor_diagonal_mk_cost_gate (tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G))
      (tr_tensor_diagonal_grammar_four (tr_tensor_diagonal_cost_gate_slope G) (&0) (--(&1)) (&0) (&1))
      (tr_tensor_diagonal_grammar_four (tr_tensor_diagonal_cost_gate_limit G) (&N)
         (&(tr_tensor_diagonal_grammar_params_L p * tr_tensor_diagonal_grammar_patch_bits w * N)) (&N) (&0))
      (INR tr_tensor_diagonal_grammar_field4_exponent)`;;

(* The extended gate is a gate on the extended coordinate set.               *)

let TR_TENSOR_DIAGONAL_GEXP_IN_EXTENDED = prove
 (`!(Dx:D->bool) d f.
     (INL d IN tr_tensor_diagonal_grammar_extended Dx <=> d IN Dx) /\
     INR f IN tr_tensor_diagonal_grammar_extended Dx`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_extended; IN_UNION; IN_IMAGE; IN_UNIV;
              distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_GATE = prove
 (`!p w N (G:(D)tr_tensor_diagonal_cost_gate).
     tr_tensor_diagonal_cost_gate (tr_tensor_diagonal_grammar_params_gate p w N G) /\
     tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_grammar_params_gate p w N G) =
     tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G) /\
     tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_grammar_params_gate p w N G) =
     INR tr_tensor_diagonal_grammar_field4_exponent`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_gate; tr_tensor_diagonal_cost_gate;
              tr_tensor_diagonal_cost_gate_D; tr_tensor_diagonal_cost_gate_tau; TR_TENSOR_DIAGONAL_GEXP_IN_EXTENDED]);;

let tr_tensor_diagonal_grammar_params_tariff = new_definition
 `tr_tensor_diagonal_grammar_params_tariff p w (G:(D)tr_tensor_diagonal_cost_gate) (old:D->int) m (e:int) =
    tr_tensor_diagonal_grammar_four (\d. if d IN tr_tensor_diagonal_cost_gate_D G then old d else &0)
      (&m) (--(old (tr_tensor_diagonal_cost_gate_tau G)))
      (&(tr_tensor_diagonal_grammar_params_B p * tr_tensor_diagonal_grammar_params_low p w e))
      (old (tr_tensor_diagonal_cost_gate_tau G) + e)`;;

(* Tariffs vanish outside the extended coordinate set.                       *)

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_TARIFF_OUTSIDE = prove
 (`!p w (G:(D)tr_tensor_diagonal_cost_gate) old m e d.
     ~(d IN tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G))
     ==> tr_tensor_diagonal_grammar_params_tariff p w G old m e d = &0`,
  REPEAT GEN_TAC THEN SPEC_TAC(`d:D+tr_tensor_diagonal_grammar_field4`,`d:D+tr_tensor_diagonal_grammar_field4`) THEN
  MATCH_MP_TAC sum_INDUCT THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_GEXP_IN_EXTENDED; tr_tensor_diagonal_grammar_params_tariff;
           tr_tensor_diagonal_grammar_four]);;

let tr_tensor_diagonal_grammar_params_depth = new_definition
 `tr_tensor_diagonal_grammar_params_depth p w N =
    2 * tr_tensor_diagonal_grammar_params_L p * tr_tensor_diagonal_grammar_patch_bits w * N`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_GATE_OK = prove
 (`!p w N S (G:(D)tr_tensor_diagonal_cost_gate).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_grammar_gate_ok G S /\ 0 < w /\
     tr_tensor_diagonal_grammar_params_depth p w N <= S
     ==> tr_tensor_diagonal_grammar_gate_ok (tr_tensor_diagonal_grammar_params_gate p w N G) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LPOS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `N <= S /\
    tr_tensor_diagonal_grammar_params_L p * tr_tensor_diagonal_grammar_patch_bits w * N <= S`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_grammar_params_depth p w N <= S` THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_params_depth; tr_tensor_diagonal_grammar_patch_bits] THEN
    SUBGOAL_THEN `N <= tr_tensor_diagonal_grammar_params_L p * (2 * w) * N` MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `1 * 1 * N <= x ==> N <= x`) THEN
      ASM_SMT_TAC[LE_MULT2];
      ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_gate_ok (G:(D)tr_tensor_diagonal_cost_gate) S` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_gate_ok; tr_tensor_diagonal_grammar_params_gate;
              tr_tensor_diagonal_cost_gate_D; tr_tensor_diagonal_cost_gate_slope;
              tr_tensor_diagonal_cost_gate_limit; tr_tensor_diagonal_cost_gate_tau; tr_tensor_diagonal_grammar_four] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_FOUR_BOUND THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_FOUR_BOUND THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE; LE_0]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_EXPONENT_SUM = prove
 (`!p w N (G:(D)tr_tensor_diagonal_cost_gate) j (Ix:I->bool) old m e.
     FINITE Ix
     ==> tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_grammar_params_gate p w N G) j
           (\d. isum Ix (\i. tr_tensor_diagonal_grammar_params_tariff p w G (old i) (m i) (e i) d)) =
         tr_tensor_diagonal_cost_gate_exponent G j (\d. isum Ix (\i. old i d)) + isum Ix e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_cost_gate_exponent; tr_tensor_diagonal_grammar_params_gate;
              tr_tensor_diagonal_cost_gate_tau; tr_tensor_diagonal_grammar_params_tariff;
              tr_tensor_diagonal_grammar_four] THEN
  ASM_SIMP_TAC[ISUM_ADD] THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_SUM_LOW = prove
 (`!p w (Ix:I->bool) e.
     FINITE Ix
     ==> nsum Ix (\i. tr_tensor_diagonal_grammar_params_low p w (e i)) =
         CARD {i | i IN Ix /\
                   &2 * e i <= --(&(tr_tensor_diagonal_grammar_params_L p)) * &(tr_tensor_diagonal_grammar_patch_bits w)}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET;
    tr_tensor_diagonal_grammar_params_low]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_SUM_HIGH = prove
 (`!p w (Ix:I->bool) e.
     FINITE Ix
     ==> nsum Ix (\i. tr_tensor_diagonal_grammar_params_high p w (e i)) =
         CARD {i | i IN Ix /\
                   &2 * &(tr_tensor_diagonal_grammar_params_B p) * &(tr_tensor_diagonal_grammar_params_L p) *
                   &(tr_tensor_diagonal_grammar_patch_bits w) <= e i}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET;
    tr_tensor_diagonal_grammar_params_high]);;

let TR_TENSOR_DIAGONAL_GEXP_FORALL_EXTENDED = prove
 (`!(Dx:D->bool) P.
     (!d. d IN tr_tensor_diagonal_grammar_extended Dx ==> P d) <=>
     (!d. d IN Dx ==> P (INL d)) /\ P (INR tr_tensor_diagonal_grammar_field4_vol) /\
     P (INR tr_tensor_diagonal_grammar_field4_neg) /\ P (INR tr_tensor_diagonal_grammar_field4_low) /\
     P (INR tr_tensor_diagonal_grammar_field4_exponent)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SIMP_TAC[TR_TENSOR_DIAGONAL_GEXP_IN_EXTENDED];
    STRIP_TAC THEN MATCH_MP_TAC sum_INDUCT THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GEXP_IN_EXTENDED] THEN
    MATCH_MP_TAC tr_tensor_diagonal_grammar_field4_INDUCT THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM = prove
 (`!p w N (G:(D)tr_tensor_diagonal_cost_gate) j (Ix:I->bool) old m e.
     FINITE Ix
     ==> (tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_grammar_params_gate p w N G) j
            (\d. isum Ix (\i. tr_tensor_diagonal_grammar_params_tariff p w G (old i) (m i) (e i) d)) <=>
          tr_tensor_diagonal_cost_gate_accept G j (\d. isum Ix (\i. old i d)) /\
          nsum Ix m <= N /\
          tr_tensor_diagonal_clip Ix (tr_tensor_diagonal_grammar_params_B p) (tr_tensor_diagonal_grammar_params_L p)
            (tr_tensor_diagonal_grammar_patch_bits w) N
            (tr_tensor_diagonal_cost_gate_exponent G j (\d. isum Ix (\i. old i d))) e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_cost_gate_accept; tr_tensor_diagonal_grammar_params_gate;
    tr_tensor_diagonal_cost_gate_D; tr_tensor_diagonal_cost_gate_slope;
    tr_tensor_diagonal_cost_gate_limit; TR_TENSOR_DIAGONAL_GEXP_FORALL_EXTENDED;
    tr_tensor_diagonal_grammar_params_tariff; tr_tensor_diagonal_grammar_four;
    tr_tensor_diagonal_clip; tr_tensor_diagonal_cost_gate_exponent] THEN
  ASM_SIMP_TAC[ISUM_NEG; ISUM_ADD; GSYM TR_TENSOR_DIAGONAL_GZIP_INT_NSUM; NSUM_LMUL;
               TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_SUM_LOW] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Single-window bounds.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_allowance = new_definition
 `tr_tensor_diagonal_grammar_params_allowance p b (U:cut_deck)
      (d:R->num) w (e:int) =
    tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit U) (tr_tensor_diagonal_grammar_params_q p) d +
    4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p *
      tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit U) d +
    tr_tensor_diagonal_grammar_params_rate p *
      tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p) U d +
    tr_tensor_diagonal_grammar_params_damage p *
      (tr_tensor_diagonal_grammar_params_low p w e + tr_tensor_diagonal_grammar_params_high p w e)`;;

let tr_tensor_diagonal_grammar_params_alt_bounds = new_definition
 `tr_tensor_diagonal_grammar_params_alt_bounds p b (U:cut_deck) w
      (d:R->num) (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt) <=>
    --(&(tr_tensor_diagonal_grammar_params_L p)) * &(tr_tensor_diagonal_grammar_patch_bits w) <=
      tr_tensor_diagonal_grammar_cut_deck_alt_e a /\
    tr_tensor_diagonal_grammar_cut_deck_alt_e a <=
      (&(tr_tensor_diagonal_grammar_params_H p) + &(tr_tensor_diagonal_grammar_params_M p)) *
      &(tr_tensor_diagonal_grammar_patch_bits w) /\
    tr_tensor_diagonal_grammar_cut_deck_alt_size a <= 12 * tr_tensor_diagonal_mcard d /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
         ==> tr_tensor_diagonal_grammar_cut_deck_alt_heat a v <= tr_tensor_diagonal_grammar_params_K p) /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
         ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)
               (tr_tensor_diagonal_grammar_params_bits p w)) /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
         ==> CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)) <=
             2 EXP (1000 * (tr_tensor_diagonal_grammar_cut_deck_alt_heat a v + 1) *
                    tr_tensor_diagonal_grammar_patch_bits w)) /\
    4 * tr_tensor_diagonal_grammar_params_a p *
      tr_tensor_diagonal_grammar_cut_deck_alt_mass a (tr_tensor_diagonal_grammar_params_q p) <=
    tr_tensor_diagonal_grammar_params_allowance p b U d w (tr_tensor_diagonal_grammar_cut_deck_alt_e a)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDE = prove
 (`!p (Dx:D->bool) (U:cut_deck) w Z n r.
     tr_tensor_diagonal_grammar_ready Dx (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit U)
     ==> tr_tensor_diagonal_local_rule_small
           (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck U) r)
           (tr_tensor_diagonal_grammar_params_bits p w)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_ready; TR_TENSOR_DIAGONAL_LOCAL_RULE_SMALL_MONO;
    tr_tensor_diagonal_grammar_params_bits; tr_tensor_diagonal_grammar_params_F;
    tr_tensor_diagonal_grammar_patch_bits]);;

(* ------------------------------------------------------------------------- *)
(* Catalog assembly.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_can_patch = new_definition
 `tr_tensor_diagonal_grammar_params_can_patch p w <=>
    tr_tensor_diagonal_patch_can_expand (tr_tensor_diagonal_grammar_params_K p) (tr_tensor_diagonal_grammar_params_M p)
      (tr_tensor_diagonal_grammar_params_L p) (tr_tensor_diagonal_grammar_params_H p)
      (tr_tensor_diagonal_grammar_patch_bits w)`;;

(* The type of a catalog of cut decks over D and the four field letters.     *)
new_type_abbrev("field4_catalog",
  `:(D+tr_tensor_diagonal_grammar_field4,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog`);;

let tr_tensor_diagonal_grammar_params_correct = new_definition
 `tr_tensor_diagonal_grammar_params_correct p b (U:cut_deck) w Z n
      (G:(D)tr_tensor_diagonal_cost_gate)
      (A:field4_catalog) <=>
    tr_tensor_diagonal_grammar_ready (tr_tensor_diagonal_cost_gate_D G) (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
    tr_tensor_diagonal_grammar_cut_deck_catalog b (tr_tensor_diagonal_grammar_params_K p) U A /\
    (!d. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
         ==> tr_tensor_diagonal_grammar_cut_deck_catalog_count A d <= 2 EXP (2 * tr_tensor_diagonal_grammar_patch_bits w)) /\
    (!d i. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
           i < tr_tensor_diagonal_grammar_cut_deck_catalog_count A d
           ==> tr_tensor_diagonal_grammar_params_alt_bounds p b U w d
                 (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i)) /\
    (!d y. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
           ==> real_of_int (tr_tensor_diagonal_grammar_cut_deck_desc_value b (tr_tensor_diagonal_grammar_params_K p) U d y) =
               sum (tr_tensor_diagonal_grammar_cut_deck_catalog_J A d)
                 (\i. &2 zpow tr_tensor_diagonal_grammar_cut_deck_alt_e (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i) *
                      real_of_int (tr_tensor_diagonal_grammar_cut_deck_alt_value b (tr_tensor_diagonal_grammar_params_K p) U d
                                     (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i) y))) /\
    (!d i. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
           i < tr_tensor_diagonal_grammar_cut_deck_catalog_count A d
           ==> tr_tensor_diagonal_grammar_cut_deck_catalog_charge A d i =
               tr_tensor_diagonal_grammar_params_tariff p w G
                 (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit U) d)
                 (tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit U)
                    (tr_tensor_diagonal_grammar_params_q p) d)
                 (tr_tensor_diagonal_grammar_cut_deck_alt_e (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i)))`;;

let TR_TENSOR_DIAGONAL_GEXP_MILD = prove
 (`!p w e. tr_tensor_diagonal_grammar_params_low p w e + tr_tensor_diagonal_grammar_params_high p w e = 0
           ==> (--(&(tr_tensor_diagonal_grammar_params_L p)) + &(tr_tensor_diagonal_grammar_params_M p)) *
               &(tr_tensor_diagonal_grammar_patch_bits w) < e /\
               e < &(tr_tensor_diagonal_grammar_params_H p) * &(tr_tensor_diagonal_grammar_patch_bits w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_low; tr_tensor_diagonal_grammar_params_high] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LE]) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ML) THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 * tr_tensor_diagonal_grammar_params_M p * tr_tensor_diagonal_grammar_patch_bits w <=
                tr_tensor_diagonal_grammar_params_L p * tr_tensor_diagonal_grammar_patch_bits w`
  MP_TAC THENL
   [REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL; tr_tensor_diagonal_grammar_params_H] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_GEXP_FRESH_BOUNDS = prove
 (`!p b (U:cut_deck) w d (t:(num)tr_tensor_diagonal_patch_piece).
     tr_tensor_diagonal_grammar_params p /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_patch_piece (tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p) U d) t /\
     tr_tensor_diagonal_patch_piece_bounds t (tr_tensor_diagonal_grammar_params_K p) (tr_tensor_diagonal_grammar_params_M p)
       (tr_tensor_diagonal_grammar_params_L p) (tr_tensor_diagonal_grammar_params_H p) (tr_tensor_diagonal_grammar_patch_bits w)
     ==> tr_tensor_diagonal_grammar_params_alt_bounds p b U w d
           (tr_tensor_diagonal_grammar_cut_deck_mk_alt
              (tr_tensor_diagonal_mk_window {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t)
                 (tr_tensor_diagonal_patch_piece_leg t) (\v. NONE))
              (\v. F)
              (\v. if tr_tensor_diagonal_grammar_params_low p w (tr_tensor_diagonal_patch_piece_e t) +
                      tr_tensor_diagonal_grammar_params_high p w (tr_tensor_diagonal_patch_piece_e t) = 0
                   then 0 else tr_tensor_diagonal_grammar_params_K p)
              (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_e t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_K_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SMALL) THEN
  UNDISCH_TAC `tr_tensor_diagonal_patch_piece (tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p)
                 (U:cut_deck) d) (t:(num)tr_tensor_diagonal_patch_piece)` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `tr_tensor_diagonal_patch_piece_bounds (t:(num)tr_tensor_diagonal_patch_piece) (tr_tensor_diagonal_grammar_params_K p)
                 (tr_tensor_diagonal_grammar_params_M p) (tr_tensor_diagonal_grammar_params_L p) (tr_tensor_diagonal_grammar_params_H p)
                 (tr_tensor_diagonal_grammar_patch_bits w)` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece_bounds] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_alt_bounds;
    tr_tensor_diagonal_grammar_cut_deck_alt_W; tr_tensor_diagonal_grammar_cut_deck_alt_heat;
    tr_tensor_diagonal_grammar_cut_deck_alt_rule; tr_tensor_diagonal_grammar_cut_deck_alt_e;
    tr_tensor_diagonal_grammar_cut_deck_alt_size; tr_tensor_diagonal_grammar_cut_deck_alt_mass;
    tr_tensor_diagonal_window_V; IN_ELIM_THM; CARD_NUMSEG_LT; NSUM_CONST; FINITE_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    COND_CASES_TAC THEN ARITH_TAC;
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_bits; tr_tensor_diagonal_grammar_params_F;
      GSYM MULT_ASSOC];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_MILD; tr_tensor_diagonal_local_rule_small];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_allowance] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x <= c ==> x <= a + b + c + d`) THEN
    REWRITE_TAC[EXP; MULT_CLAUSES; tr_tensor_diagonal_grammar_params_rate] THEN
    TRANS_TAC LE_TRANS `4 * tr_tensor_diagonal_grammar_params_a p *
                        (3 * tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p)
                               (U:cut_deck) d)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ARITH_TAC];
    MATCH_MP_TAC(ARITH_RULE `x <= d ==> x <= a + b + c + d`) THEN
    TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_damage p` THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_grammar_params_damage] THEN
      MATCH_MP_TAC(ARITH_RULE `(4 * a * qk) * n <= (4 * a * qk) * (12 * k) ==> 4 * a * n * qk <= 48 * a * k * qk`) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x = x * 1`] THEN REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_GEXP_FRESH_VALID = prove
 (`!b rate cap (U:cut_deck) d (t:(num)tr_tensor_diagonal_patch_piece) hf.
     tr_tensor_diagonal_grammar_cut_deck b rate cap U /\ d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap U /\
     tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit U) d = 0 /\
     tr_tensor_diagonal_patch_piece (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap U d) t /\
     (!v s. v < tr_tensor_diagonal_patch_piece_n t /\
            s IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_patch_piece_rule t v)
            ==> abs (tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_patch_piece_rule t v) s) <= &1)
     ==> tr_tensor_diagonal_grammar_cut_deck_alt b cap U d
           (tr_tensor_diagonal_grammar_cut_deck_mk_alt
              (tr_tensor_diagonal_mk_window {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t)
                 (tr_tensor_diagonal_patch_piece_leg t) (\v. NONE))
              (\v. F) hf (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_e t)) /\
         (!y. tr_tensor_diagonal_grammar_cut_deck_alt_value b cap U d
                (tr_tensor_diagonal_grammar_cut_deck_mk_alt
                   (tr_tensor_diagonal_mk_window {v | v < tr_tensor_diagonal_patch_piece_n t} (tr_tensor_diagonal_patch_piece_G t)
                      (tr_tensor_diagonal_patch_piece_leg t) (\v. NONE))
                   (\v. F) hf (tr_tensor_diagonal_patch_piece_rule t) (tr_tensor_diagonal_patch_piece_e t)) y =
              tr_tensor_diagonal_patch_piece_eval (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap U d) t y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_SPEC) THEN
  SUBGOAL_THEN `0 < tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (U:cut_deck) d`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_K_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap
                      (U:cut_deck) d)
                    ==> tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap U d) v = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:num`; `cap:num`; `U:cut_deck`; `d:R->num`]
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TERMS_ZERO) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_patch_piece (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap
                 (U:cut_deck) d) (t:(num)tr_tensor_diagonal_patch_piece)` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_piece] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt;
    tr_tensor_diagonal_grammar_cut_deck_alt_W; tr_tensor_diagonal_grammar_cut_deck_alt_bit;
    tr_tensor_diagonal_grammar_cut_deck_alt_rule; tr_tensor_diagonal_grammar_cut_deck_alt_value;
    tr_tensor_diagonal_window_part; tr_tensor_diagonal_patch_piece_eval;
    tr_tensor_diagonal_window_V; tr_tensor_diagonal_window_G; tr_tensor_diagonal_window_stub;
    tr_tensor_diagonal_window_terminal; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_window_V;
      tr_tensor_diagonal_window_G; tr_tensor_diagonal_window_stub;
      tr_tensor_diagonal_window_terminal; FINITE_NUMSEG_LT; distinctness "option";
      GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `FST (tr_tensor_diagonal_patch_piece_leg (t:(num)tr_tensor_diagonal_patch_piece) 0)` THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[tr_tensor_diagonal_window_subs; tr_tensor_diagonal_window_V;
      tr_tensor_diagonal_window_G;
      tr_tensor_diagonal_window_stub; tr_tensor_diagonal_window_terminal;
      tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_grammar_cut_deck_desc_W;
      tr_tensor_diagonal_grammar_cut_deck_desc_k];
    TRANS_TAC EQ_TRANS `tr_tensor_diagonal_mempty:num#bool->num` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_OBSERVATIONS_EQ_ZERO;
        TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; FINITE_NUMSEG_LT; IN_UNIV];
      CONV_TAC SYM_CONV THEN REWRITE_TAC[tr_tensor_diagonal_knit_obs] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW th)]) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_OBSERVATIONS_EQ_ZERO;
        TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; IN_UNIV; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP;
        FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]]]);;

let TR_TENSOR_DIAGONAL_GEXP_SHRINK_ARITH = prove
 (`!a K mc md t q.
     q = 4 * a * (K + 1) /\ q * mc <= md + q * K /\ (1 <= t \/ q <= md)
     ==> 4 * a * mc <= md + 4 * a * K * t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(K + 1) * (4 * a * mc) <= (K + 1) * (md + 4 * a * K * t) ==> 4 * a * mc <= md + 4 * a * K * t`
  MATCH_MP_TAC THENL [REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `md + (4 * a * (K + 1)) * K` THEN CONJ_TAC THENL
   [UNDISCH_TAC `(4 * a * (K + 1)) * mc <= md + (4 * a * (K + 1)) * K` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [TRANS_TAC LE_TRANS `(K + 1) * md + (4 * a * (K + 1)) * K * t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x * K = (x * K) * 1`] THEN
      ASM_REWRITE_TAC[GSYM MULT_ASSOC; LE_MULT_LCANCEL];
      ARITH_TAC];
    TRANS_TAC LE_TRANS `md + md * K` THEN ASM_SMT_TAC[LE_ADD_LCANCEL; LE_MULT_LCANCEL]]);;

let TR_TENSOR_DIAGONAL_GEXP_COOLED_BOUNDS = prove
 (`!p b (U:cut_deck) w Z n (Dx:D->bool) d.
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_ready Dx (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
     (0 < tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit U) d \/
      ?v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d) /\
          0 < tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U)
                (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v))
     ==> tr_tensor_diagonal_grammar_params_alt_bounds p b U w d
           (tr_tensor_diagonal_grammar_cut_deck_mk_alt
              (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d)
              (\v. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_grammar_cut_deck_knit U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v))
              (\v. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v) - 1)
              (\v. tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v))
              (&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS) THEN
  SUBGOAL_THEN `!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))
                    ==> tr_tensor_diagonal_local_rule_small
                          (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck U) r)
                          (tr_tensor_diagonal_grammar_params_bits p w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDE];
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_ready (Dx:D->bool) (tr_tensor_diagonal_grammar_params_K p)
                 (U:cut_deck) w Z n` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_ready] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_alt_bounds; tr_tensor_diagonal_grammar_cut_deck_alt_W;
              tr_tensor_diagonal_grammar_cut_deck_alt_heat;
              tr_tensor_diagonal_grammar_cut_deck_alt_rule; tr_tensor_diagonal_grammar_cut_deck_alt_e;
              tr_tensor_diagonal_grammar_cut_deck_alt_size; tr_tensor_diagonal_grammar_cut_deck_alt_mass] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INT_MUL_LNEG; INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_POS];
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[LE_TRANS; LE_EXP; tr_tensor_diagonal_grammar_patch_bits];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_allowance] THEN
  MATCH_MP_TAC(ARITH_RULE `x <= a + b ==> x <= a + b + c + d`) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_SHRINK_ARITH THEN
  EXISTS_TAC `tr_tensor_diagonal_grammar_params_q p` THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))
      (tr_tensor_diagonal_grammar_params_q p) d =
    nsum (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d))
      (\v. tr_tensor_diagonal_grammar_params_q p EXP
           tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U)
             (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW; tr_tensor_diagonal_knit_mass;
     TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB];
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[tr_tensor_diagonal_grammar_params_q]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM NSUM_LMUL] THEN
    TRANS_TAC LE_TRANS
     `nsum (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
              (U:cut_deck) d))
        (\v. tr_tensor_diagonal_grammar_params_q p EXP
             tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U)
               (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v) +
             tr_tensor_diagonal_grammar_params_q p)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[NSUM_LE; EXP];
      ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST; LE_ADD_LCANCEL] THEN
      ASM_SMT_TAC[LE_MULT_RCANCEL]];
    ALL_TAC] THEN
  REMOVE_THEN "hf" STRIP_ASSUME_TAC THENL [DISJ1_TAC THEN ASM_ARITH_TAC; DISJ2_TAC] THEN
  MP_TAC(ISPECL [`\v. tr_tensor_diagonal_grammar_params_q p EXP
                      tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))
                        (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v)`;
                 `tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
                    (U:cut_deck) d)`; `v:num`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `q <= x ==> x + y = s ==> q <= s`) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
  ASM_SIMP_TAC[LE_EXP; ARITH_RULE `0 < q ==> ~(q = 0)`] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GEXP_OBS_CONG = prove
 (`!(V:A->bool) t bt t' bt'.
     FINITE V /\ (!v. v IN V ==> t v = t' v /\ (bt v <=> bt' v))
     ==> tr_tensor_diagonal_observations t bt (tr_tensor_diagonal_multiset_tab V (\v. v)) =
         tr_tensor_diagonal_observations t' bt' (tr_tensor_diagonal_multiset_tab V (\v. v))`,
  ASM_SMT_TAC[tr_tensor_diagonal_observations; tr_tensor_diagonal_mbind; FUN_EQ_THM;
    TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; IMAGE_ID; NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_GEXP_COOLED_VALID = prove
 (`!b rate cap (U:cut_deck) d (hf:num->num) (e:int).
     tr_tensor_diagonal_grammar_cut_deck b rate cap U /\ d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap U
     ==> tr_tensor_diagonal_grammar_cut_deck_alt b cap U d
           (tr_tensor_diagonal_grammar_cut_deck_mk_alt (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap U d)
              (\v. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_grammar_cut_deck_knit U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap U d v)) hf
              (\v. tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap U d v)) e) /\
         tr_tensor_diagonal_grammar_cut_deck_alt_value b cap U d
           (tr_tensor_diagonal_grammar_cut_deck_mk_alt (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap U d)
              (\v. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_grammar_cut_deck_knit U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap U d v)) hf
              (\v. tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck U)
                     (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap U d v)) e) =
         tr_tensor_diagonal_grammar_cut_deck_desc_value b cap U d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_deck b (tr_tensor_diagonal_grammar_cut_deck_deck (U:cut_deck))`
  MP_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_deck; GSYM tr_tensor_diagonal_grammar_cut_deck_knit] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_alt; tr_tensor_diagonal_grammar_cut_deck_alt_W;
    tr_tensor_diagonal_grammar_cut_deck_alt_bit; tr_tensor_diagonal_grammar_cut_deck_alt_rule;
    tr_tensor_diagonal_grammar_cut_deck_alt_value; tr_tensor_diagonal_grammar_cut_deck_desc_value;
    tr_tensor_diagonal_window_subs; tr_tensor_diagonal_knit_obs] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [SYM(MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW th)]) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))`;
                 `tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))`;
                 `tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (U:cut_deck) d)`;
                 `tr_tensor_diagonal_grammar_cut_deck_desc_row b cap (U:cut_deck) d`]
    TR_TENSOR_DIAGONAL_OBSERVATIONS_TAB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_OBS_CONG THEN ASM_SIMP_TAC[o_THM]);;

let TR_TENSOR_DIAGONAL_GEXP_BOUNDS_TRANSFER = prove
 (`!p b (U:cut_deck) w d (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt)
    (a':(T')tr_tensor_diagonal_grammar_cut_deck_alt).
     tr_tensor_diagonal_grammar_cut_deck_alt_W a' = tr_tensor_diagonal_grammar_cut_deck_alt_W a /\
     tr_tensor_diagonal_grammar_cut_deck_alt_heat a' = tr_tensor_diagonal_grammar_cut_deck_alt_heat a /\
     tr_tensor_diagonal_grammar_cut_deck_alt_e a' = tr_tensor_diagonal_grammar_cut_deck_alt_e a /\
     (!v l. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a) /\
            tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) l
            ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_grammar_cut_deck_alt_rule a' v) l) /\
     (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
          ==> CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a' v)) =
              CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v))) /\
     tr_tensor_diagonal_grammar_params_alt_bounds p b U w d a
     ==> tr_tensor_diagonal_grammar_params_alt_bounds p b U w d a'`,
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_alt_bounds;
    tr_tensor_diagonal_grammar_cut_deck_alt_size; tr_tensor_diagonal_grammar_cut_deck_alt_mass]);;

let TR_TENSOR_DIAGONAL_GEXP_ALTERNATIVES = prove
 (`!p b (U:cut_deck) w Z n (Dx:D->bool) d.
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_ready Dx (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
     tr_tensor_diagonal_grammar_params_can_patch p w /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
     ==> ?c (a:num->(num)tr_tensor_diagonal_grammar_cut_deck_alt).
           c <= 2 EXP (2 * tr_tensor_diagonal_grammar_patch_bits w) /\
           (!i. i < c ==> tr_tensor_diagonal_grammar_cut_deck_alt b (tr_tensor_diagonal_grammar_params_K p) U d (a i) /\
                          tr_tensor_diagonal_grammar_params_alt_bounds p b U w d (a i)) /\
           (!y. real_of_int (tr_tensor_diagonal_grammar_cut_deck_desc_value b (tr_tensor_diagonal_grammar_params_K p) U d y) =
                sum {i | i < c}
                  (\i. &2 zpow tr_tensor_diagonal_grammar_cut_deck_alt_e (a i) *
                       real_of_int (tr_tensor_diagonal_grammar_cut_deck_alt_value b (tr_tensor_diagonal_grammar_params_K p) U d
                                      (a i) y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                 `U:cut_deck`; `d:R->num`;
                 `\v. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck))
                        (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v) - 1`;
                 `&0:int`] TR_TENSOR_DIAGONAL_GEXP_COOLED_VALID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
      MP_TAC(MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ALT_RESTATE th)) (LABEL_TAC "v0")) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_W; tr_tensor_diagonal_grammar_cut_deck_alt_bit;
              tr_tensor_diagonal_grammar_cut_deck_alt_heat; tr_tensor_diagonal_grammar_cut_deck_alt_e;
              tr_tensor_diagonal_grammar_cut_deck_alt_rule] THEN
  USE_THEN "v0" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(num)tr_tensor_diagonal_grammar_cut_deck_alt`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "W1") (CONJUNCTS_THEN2 (LABEL_TAC "B1")
      (CONJUNCTS_THEN2 (LABEL_TAC "H1") (CONJUNCTS_THEN2 (LABEL_TAC "E1") (CONJUNCTS_THEN2 (LABEL_TAC "V1")
        (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "C1"))))))))) THEN
  SUBGOAL_THEN
   `!y. tr_tensor_diagonal_grammar_cut_deck_desc_value b (tr_tensor_diagonal_grammar_params_K p)
          (U:cut_deck) d y =
        tr_tensor_diagonal_map_partition
          (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d))
          (tr_tensor_diagonal_window_G (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d))
          (tr_tensor_diagonal_grammar_cut_deck_alt_rule (a1:(num)tr_tensor_diagonal_grammar_cut_deck_alt))
          {s | s < tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p) U d}
          (tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d))
          y`
  (LABEL_TAC "DV") THENL
   [USE_THEN "V1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_value; tr_tensor_diagonal_window_part] THEN
    USE_THEN "W1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_CASES_TAC
   `0 < tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck)) d \/
    ?v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p) U d) /\
        0 < tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U)
              (tr_tensor_diagonal_grammar_cut_deck_desc_row b (tr_tensor_diagonal_grammar_params_K p) U d v)` THENL
   [MAP_EVERY EXISTS_TAC [`1`; `\i:num. (a1:(num)tr_tensor_diagonal_grammar_cut_deck_alt)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= x <=> 0 < x`; EXP_LT_0] THEN ARITH_TAC;
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_BOUNDS_TRANSFER;
        tr_tensor_diagonal_grammar_cut_deck_alt_W; tr_tensor_diagonal_grammar_cut_deck_alt_heat;
        tr_tensor_diagonal_grammar_cut_deck_alt_e; tr_tensor_diagonal_grammar_cut_deck_alt_rule;
        TR_TENSOR_DIAGONAL_GEXP_COOLED_BOUNDS];
      X_GEN_TAC `y:num->num#num` THEN
      SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[SUM_SING; REAL_ZPOW_0]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; NOT_EXISTS_THM; ARITH_RULE `~(0 < x) <=> x = 0`;
    TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_can_patch p w` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_can_patch; tr_tensor_diagonal_patch_can_expand] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
       (U:cut_deck) d)`;
    `tr_tensor_diagonal_window_G (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
       (U:cut_deck) d)`;
    `tr_tensor_diagonal_grammar_cut_deck_alt_rule (a1:(num)tr_tensor_diagonal_grammar_cut_deck_alt)`;
    `tr_tensor_diagonal_grammar_cut_deck_desc_k b (tr_tensor_diagonal_grammar_params_K p)
       (U:cut_deck) d`;
    `tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
       (U:cut_deck) d)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_grammar_patch_bits;
      tr_tensor_diagonal_grammar_ready; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_K_POS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `tt:num->(num)tr_tensor_diagonal_patch_piece`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "PC") (LABEL_TAC "PE"))))) THEN
  EXISTS_TAC `c:num` THEN
  EXISTS_TAC
   `\i. tr_tensor_diagonal_grammar_cut_deck_mk_alt
          (tr_tensor_diagonal_mk_window {v | v < tr_tensor_diagonal_patch_piece_n ((tt:num->(num)tr_tensor_diagonal_patch_piece) i)}
             (tr_tensor_diagonal_patch_piece_G (tt i)) (tr_tensor_diagonal_patch_piece_leg (tt i)) (\v. NONE))
          (\v. F)
          (\v. if tr_tensor_diagonal_grammar_params_low p w (tr_tensor_diagonal_patch_piece_e (tt i)) +
                  tr_tensor_diagonal_grammar_params_high p w (tr_tensor_diagonal_patch_piece_e (tt i)) = 0
               then 0 else tr_tensor_diagonal_grammar_params_K p)
          (tr_tensor_diagonal_patch_piece_rule (tt i)) (tr_tensor_diagonal_patch_piece_e (tt i))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "PC" (MP_TAC o C MP (ASSUME `i < c`) o SPEC `i:num`) THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                     `U:cut_deck`; `d:R->num`; `(tt:num->(num)tr_tensor_diagonal_patch_piece) i`;
                     `\v:num. if tr_tensor_diagonal_grammar_params_low p w (tr_tensor_diagonal_patch_piece_e ((tt:num->(num)tr_tensor_diagonal_patch_piece) i)) +
                                 tr_tensor_diagonal_grammar_params_high p w (tr_tensor_diagonal_patch_piece_e (tt i)) = 0
                              then 0 else tr_tensor_diagonal_grammar_params_K p`]
        TR_TENSOR_DIAGONAL_GEXP_FRESH_VALID) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_patch_piece_bounds; tr_tensor_diagonal_local_rule_small];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_FRESH_BOUNDS THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:num->num#num` THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_e] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "PC" (MP_TAC o C MP (ASSUME `i < c`) o SPEC `i:num`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                   `U:cut_deck`; `d:R->num`; `(tt:num->(num)tr_tensor_diagonal_patch_piece) i`;
                   `\v:num. if tr_tensor_diagonal_grammar_params_low p w (tr_tensor_diagonal_patch_piece_e ((tt:num->(num)tr_tensor_diagonal_patch_piece) i)) +
                               tr_tensor_diagonal_grammar_params_high p w (tr_tensor_diagonal_patch_piece_e (tt i)) = 0
                            then 0 else tr_tensor_diagonal_grammar_params_K p`]
      TR_TENSOR_DIAGONAL_GEXP_FRESH_VALID) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_patch_piece_bounds; tr_tensor_diagonal_local_rule_small]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate).
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_ready (tr_tensor_diagonal_cost_gate_D G) (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
     tr_tensor_diagonal_grammar_params_can_patch p w
     ==> ?A:(D+tr_tensor_diagonal_grammar_field4,R,num)tr_tensor_diagonal_grammar_cut_deck_catalog.
           tr_tensor_diagonal_grammar_params_correct p b U w Z n G A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `b:num`; `U:cut_deck`;
                 `w:num`; `Z:num`; `n:num`; `tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate)`]
    TR_TENSOR_DIAGONAL_GEXP_ALTERNATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(R->num)->num`
    (X_CHOOSE_THEN `a:(R->num)->num->(num)tr_tensor_diagonal_grammar_cut_deck_alt` (LABEL_TAC "alt"))) THEN
  EXISTS_TAC
   `tr_tensor_diagonal_grammar_cut_deck_mk_catalog (c:(R->num)->num)
      (a:(R->num)->num->(num)tr_tensor_diagonal_grammar_cut_deck_alt)
      (\d i. tr_tensor_diagonal_grammar_params_tariff p w (G:(D)tr_tensor_diagonal_cost_gate)
               (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck)) d)
               (tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit U) (tr_tensor_diagonal_grammar_params_q p) d)
               (tr_tensor_diagonal_grammar_cut_deck_alt_e (a d i)))` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_correct; tr_tensor_diagonal_grammar_cut_deck_catalog;
              tr_tensor_diagonal_grammar_cut_deck_catalog_count; tr_tensor_diagonal_grammar_cut_deck_catalog_alt;
              tr_tensor_diagonal_grammar_cut_deck_catalog_charge; tr_tensor_diagonal_grammar_cut_deck_catalog_J] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Updating local invariants.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_buffer = new_definition
 `tr_tensor_diagonal_grammar_params_buffer p w =
    tr_tensor_diagonal_grammar_params_K p * tr_tensor_diagonal_grammar_params_q p EXP tr_tensor_diagonal_grammar_params_K p +
    tr_tensor_diagonal_grammar_params_B p +
    (tr_tensor_diagonal_grammar_params_H p + tr_tensor_diagonal_grammar_params_M p) * tr_tensor_diagonal_grammar_patch_bits w`;;

let TR_TENSOR_DIAGONAL_GEXP_CARD_VERT = prove
 (`!(Ix:I->bool) (W:I->(A)tr_tensor_diagonal_window).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (tr_tensor_diagonal_window_V (W i)))
     ==> CARD (tr_tensor_diagonal_window_vert Ix W) = nsum Ix (\i. CARD (tr_tensor_diagonal_window_V (W i)))`,
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA; CARD_EQ_NSUM;
    TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA;
    NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog).
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A
     ==> tr_tensor_diagonal_grammar_ready (tr_tensor_diagonal_cost_gate_D G) (tr_tensor_diagonal_grammar_params_K p) U w Z n /\
         tr_tensor_diagonal_grammar_cut_deck_catalog b (tr_tensor_diagonal_grammar_params_K p) U A /\
         (!d. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
              ==> tr_tensor_diagonal_grammar_cut_deck_catalog_count A d <= 2 EXP (2 * tr_tensor_diagonal_grammar_patch_bits w)) /\
         (!d i. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
                i < tr_tensor_diagonal_grammar_cut_deck_catalog_count A d
                ==> tr_tensor_diagonal_grammar_params_alt_bounds p b U w d (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i)) /\
         (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit U)
              ==> tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_grammar_cut_deck_knit U) r <= tr_tensor_diagonal_grammar_params_K p) /\
         (!r f. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit U) /\ f IN tr_tensor_diagonal_cost_gate_D G
                ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_grammar_cut_deck_knit U) r f) <= &Z) /\
         (!x c. c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit U) x
                ==> tr_tensor_diagonal_mcard c <= n)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_correct; tr_tensor_diagonal_grammar_ready]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_SIZE = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) x c.
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     c IN tr_tensor_diagonal_knit_cfg
            (tr_tensor_diagonal_deck_knit
               (tr_tensor_diagonal_grammar_cut_deck_catalog_output b (tr_tensor_diagonal_grammar_params_K p) U A)) x
     ==> tr_tensor_diagonal_mcard c <= 12 * n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                 `U:cut_deck`; `A:field4_catalog`;
                 `x:num->bool`; `c:((R->num)#num)#num->num`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BACK_CFG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                 `U:cut_deck`; `x:num->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_back
                    (A:field4_catalog)
                    (c:((R->num)#num)#num->num)`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Ix:num->bool`; `dd:num->R->num`; `wir:num#num->num#num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                 `U:cut_deck`; `A:field4_catalog`; `x:num->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_back
                    (A:field4_catalog)
                    (c:((R->num)#num)#num->num)`;
                 `Ix:num->bool`; `dd:num->R->num`; `wir:num#num->num#num`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV) THEN
  ASM_REWRITE_TAC[BIJ; SURJ; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `c:((R->num)#num)#num->num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num->num` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit"
                     with _ -> false)) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> (j:num->num) i < tr_tensor_diagonal_grammar_cut_deck_catalog_count
                    (A:field4_catalog)
                    ((dd:num->R->num) i)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(j:num->num) IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices
                   (A:field4_catalog) Ix dd` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_choices; IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck_alt b (tr_tensor_diagonal_grammar_params_K p)
                    (U:cut_deck) ((dd:num->R->num) i)
                    (tr_tensor_diagonal_grammar_cut_deck_catalog_alt
                       (A:field4_catalog) (dd i) ((j:num->num) i))` (LABEL_TAC "alt") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_expand] THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_K p`; `U:cut_deck`;
                 `A:field4_catalog`; `Ix:num->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (dd:num->R->num) (j:num->num)`]
    TR_TENSOR_DIAGONAL_GREP_AFTER_TAB) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_TAGS_IN]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB] THEN
  W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_GEXP_CARD_VERT (lhand gl))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_zipper_windows;
     tr_tensor_diagonal_grammar_cut_deck_catalog_win;
     tr_tensor_diagonal_grammar_cut_deck_catalog_tag; tr_tensor_diagonal_grammar_cut_deck_alt;
     tr_tensor_diagonal_window];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_windows; tr_tensor_diagonal_grammar_cut_deck_catalog_win;
              tr_tensor_diagonal_grammar_cut_deck_catalog_tag] THEN
  TRANS_TAC LE_TRANS `nsum Ix (\i. 12 * tr_tensor_diagonal_mcard ((dd:num->R->num) i))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; tr_tensor_diagonal_grammar_params_alt_bounds;
     tr_tensor_diagonal_grammar_cut_deck_alt_size];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_LMUL; LE_MULT_LCANCEL; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_COUNTS]);;

let TR_TENSOR_DIAGONAL_GEXP_TAG_FACTS = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) t.
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     t IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b (tr_tensor_diagonal_grammar_params_K p) U A
     ==> FINITE (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win A t)) /\
         CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win A t)) <=
         12 * tr_tensor_diagonal_grammar_params_K p /\
         tr_tensor_diagonal_grammar_params_alt_bounds p b U w (FST t)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A (FST t) (SND t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  UNDISCH_TAC `t IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b (tr_tensor_diagonal_grammar_params_K p)
                 (U:cut_deck)
                 (A:field4_catalog)` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_Tag; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
              tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM] THEN
              ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog;
                tr_tensor_diagonal_grammar_cut_deck_alt;
                tr_tensor_diagonal_window; tr_tensor_diagonal_grammar_cut_deck_catalog_win;
                tr_tensor_diagonal_grammar_params_alt_bounds;
                  tr_tensor_diagonal_grammar_cut_deck_alt_size;
                  TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SMALL]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_TILES = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog).
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     12 * tr_tensor_diagonal_grammar_params_K p <= w
     ==> FINITE (tr_tensor_diagonal_grammar_cut_deck_catalog_R b (tr_tensor_diagonal_grammar_params_K p) U A) /\
         CARD (tr_tensor_diagonal_grammar_cut_deck_catalog_R b (tr_tensor_diagonal_grammar_params_K p) U A) <=
         2 EXP (6 * w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_rate p`; `tr_tensor_diagonal_grammar_params_K p`;
                 `U:cut_deck`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CARD_DESC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD (tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p)
                  (U:cut_deck)) <= 2 EXP w` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_grammar_ready (tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate))
                   (tr_tensor_diagonal_grammar_params_K p) (U:cut_deck) w Z n` THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_ready] THEN STRIP_TAC THEN
    TRANS_TAC LE_TRANS `(CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                           (U:cut_deck))) + 1) EXP tr_tensor_diagonal_grammar_params_K p` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `(CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit
                           (U:cut_deck))) + 2) EXP tr_tensor_diagonal_grammar_params_K p` THEN
    ASM_REWRITE_TAC[EXP_MONO_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p)
                    (U:cut_deck)`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_J (A:field4_catalog)`;
                 `2 EXP w`; `2 EXP (2 * tr_tensor_diagonal_grammar_patch_bits w)`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SEMIDIRECT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_J; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    REWRITE_TAC[GSYM tr_tensor_diagonal_grammar_cut_deck_catalog_Tag] THEN STRIP_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_R; tr_tensor_diagonal_window_vert] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b (tr_tensor_diagonal_grammar_params_K p)
                    (U:cut_deck)
                    (A:field4_catalog)`;
                 `\t. tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win
                    (A:field4_catalog) t)`;
                 `2 EXP w * 2 EXP (2 * tr_tensor_diagonal_grammar_patch_bits w)`; `2 EXP w`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SEMIDIRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `t:(R->num)#num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GEXP_TAG_FACTS) THEN
    ASM_SMT_TAC[LT_POW2_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_patch_bits; EXP_ADD]);;

let TR_TENSOR_DIAGONAL_GEXP_FULL_RECORDS = prove
 (`!(L:(R,K,D,S)tr_tensor_diagonal_deck) t m k.
     FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L)) /\
     CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L)) <= m /\
     (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L) /\
          tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) r <= t
          ==> FINITE (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)) /\
              CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)) <= k)
     ==> CARD {r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) /\
                   tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full L)) r <= t}
         <= m * k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_deck_full; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_R;
              tr_tensor_diagonal_knit_heat] THEN
  SUBGOAL_THEN
   `{w | w IN tr_tensor_diagonal_sigma (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)))
                (\r. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r)) /\
         tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) (FST w) <= t} =
    tr_tensor_diagonal_sigma {r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit L) /\
                                  tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) r <= t}
      (\r. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule L r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)) /\
                       tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit L) r <= t}`;
                 `\r. tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_deck_rule (L:(R,K,D,S)tr_tensor_diagonal_deck) r)`;
                 `m:num`;
                 `k:num`] TR_TENSOR_DIAGONAL_GRAMMAR_CARD_SEMIDIRECT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit (L:(R,K,D,S)tr_tensor_diagonal_deck)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET_RESTRICT];
    SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_RECORDS = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) t.
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     12 * tr_tensor_diagonal_grammar_params_K p <= w
     ==> CARD {r | r IN tr_tensor_diagonal_knit_R
                         (tr_tensor_diagonal_kit_knit
                            (tr_tensor_diagonal_deck_full
                               (tr_tensor_diagonal_grammar_cut_deck_catalog_output b
                                  (tr_tensor_diagonal_grammar_params_K p) U A))) /\
                   tr_tensor_diagonal_knit_heat
                     (tr_tensor_diagonal_kit_knit
                        (tr_tensor_diagonal_deck_full
                           (tr_tensor_diagonal_grammar_cut_deck_catalog_output b
                              (tr_tensor_diagonal_grammar_params_K p) U A))) r <= t}
         <= 2 EXP ((t + 1) * (4096 * w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_TILES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_cut_deck_catalog_output b (tr_tensor_diagonal_grammar_params_K p)
                    (U:cut_deck)
                    (A:field4_catalog)`;
                 `t:num`; `2 EXP (6 * w)`; `2 EXP (1000 * (t + 1) * tr_tensor_diagonal_grammar_patch_bits w)`]
    TR_TENSOR_DIAGONAL_GEXP_FULL_RECORDS) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `r:((R->num)#num)#num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_K p`; `U:cut_deck`;
                   `A:field4_catalog`;
                   `r:((R->num)#num)#num`] TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_win] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `b:num`; `U:cut_deck`;
                   `w:num`; `Z:num`; `n:num`; `G:(D)tr_tensor_diagonal_cost_gate`;
                   `A:field4_catalog`;
                   `FST (r:((R->num)#num)#num)`] TR_TENSOR_DIAGONAL_GEXP_TAG_FACTS) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_alt_bounds] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_local_rule_small];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SND (r:((R->num)#num)#num)` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "CARD" with _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "tr_tensor_diagonal_local_rule_state" with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `m <= k ==> c <= m ==> c <= k`) THEN
    REWRITE_TAC[LE_EXP; LE_MULT_LCANCEL; LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `m <= k ==> c <= m ==> c <= k`) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_patch_bits; GSYM EXP_ADD; LE_EXP] THEN ARITH_TAC);;


let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_DESC_MASS = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d.
     tr_tensor_diagonal_grammar_params p /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
     ==> tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit U) (tr_tensor_diagonal_grammar_params_q p) d <=
         tr_tensor_diagonal_grammar_params_K p * tr_tensor_diagonal_grammar_params_q p EXP tr_tensor_diagonal_grammar_params_K p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW th)]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_mass; TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB] THEN
  TRANS_TAC LE_TRANS `nsum (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
                         (U:cut_deck) d))
                        (\v. tr_tensor_diagonal_grammar_params_q p EXP tr_tensor_diagonal_grammar_params_K p)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; LE_EXP];
    ASM_SIMP_TAC[NSUM_CONST] THEN ASM_SMT_TAC[LE_MULT2]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_DESC_COST = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d f.
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
     f IN tr_tensor_diagonal_cost_gate_D G
     ==> abs (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit U) d f) <=
         &(tr_tensor_diagonal_grammar_params_K p) * &Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RATOR_CONV o RAND_CONV)
    [SYM(MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW th)]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_cost; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN
  TRANS_TAC INT_LE_TRANS
   `isum (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
           (U:cut_deck) d)) (\v. &Z)` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ISUM_ABS o lhand o snd) THEN ASM_SMT_TAC[ISUM_LE];
    ASM_SIMP_TAC[ISUM_CONST] THEN ASM_SMT_TAC[INT_LE_RMUL]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_CHARGE_BOUND = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d i f.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     tr_tensor_diagonal_grammar_params_buffer p w <= Z /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
     i < tr_tensor_diagonal_grammar_cut_deck_catalog_count A d /\
     f IN tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G)
     ==> abs (tr_tensor_diagonal_grammar_cut_deck_catalog_charge A d i f) <=
         (&(tr_tensor_diagonal_grammar_params_K p) + &2) * &Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_DESC_MASS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!f. f IN tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate)
                    ==> abs (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck)) d f) <=
                        &(tr_tensor_diagonal_grammar_params_K p) * &Z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_DESC_COST];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_params_alt_bounds p b (U:cut_deck) w d
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A:field4_catalog) d i)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_alt_bounds] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_correct p b (U:cut_deck) w Z n
                 (G:(D)tr_tensor_diagonal_cost_gate) (A:field4_catalog)` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_correct] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_tariff] THEN
  UNDISCH_TAC `f IN tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate))` THEN
  SPEC_TAC(`f:D+tr_tensor_diagonal_grammar_field4`,`f:D+tr_tensor_diagonal_grammar_field4`) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_FOUR_BOUND THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_buffer p w <= Z` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_buffer] THEN DISCH_THEN(LABEL_TAC "buf") THEN
  SUBGOAL_THEN `tr_tensor_diagonal_cost_gate_tau (G:(D)tr_tensor_diagonal_cost_gate) IN tr_tensor_diagonal_cost_gate_D G`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_cost_gate]; ALL_TAC] THEN
  SUBGOAL_THEN `abs (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (U:cut_deck)) d
                  (tr_tensor_diagonal_cost_gate_tau (G:(D)tr_tensor_diagonal_cost_gate))) <=
                &(tr_tensor_diagonal_grammar_params_K p) * &Z` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs (tr_tensor_diagonal_grammar_cut_deck_alt_e
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A:field4_catalog) d i)) <= &Z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `tr_tensor_diagonal_grammar_params_L p * tr_tensor_diagonal_grammar_patch_bits w <= Z /\
                  (tr_tensor_diagonal_grammar_params_H p + tr_tensor_diagonal_grammar_params_M p) *
                  tr_tensor_diagonal_grammar_patch_bits w <= Z`
    MP_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; USE_THEN "buf" MP_TAC THEN ARITH_TAC] THEN
      TRANS_TAC LE_TRANS `(tr_tensor_diagonal_grammar_params_H p + tr_tensor_diagonal_grammar_params_M p) *
                          tr_tensor_diagonal_grammar_patch_bits w` THEN
      ASM_SMT_TAC[LE_MULT_RCANCEL];
      ALL_TAC] THEN
    ASM_SMT_TAC[INT_OF_NUM_LE; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REWRITE_TAC[INT_ABS_NUM] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= (&k:int) * &z /\ (&m:int) <= &z ==> (&m:int) <= (&k + &2) * &z`) THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_POS; INT_OF_NUM_LE] THEN
    MP_TAC(SPECL [`p:tr_tensor_diagonal_grammar_params`; `w:num`;
                  `tr_tensor_diagonal_grammar_cut_deck_alt_e (tr_tensor_diagonal_grammar_cut_deck_catalog_alt
                     (A:field4_catalog) d i)`] TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LOW_LE_ONE) THEN
    DISCH_TAC THEN TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_B p * 1` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN USE_THEN "buf" MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC(INT_ARITH `abs(x:int) <= &k * &z /\ abs e <= &z ==> abs(x + e) <= (&k + &2) * &z`) THEN
    ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_GEXP_OUTPUT_R = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) r.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     r IN tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C
     ==> FST (FST r) IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
         SND (FST r) < tr_tensor_diagonal_grammar_cut_deck_catalog_count C (FST (FST r)) /\
         SND r IN tr_tensor_diagonal_window_V
                    (tr_tensor_diagonal_grammar_cut_deck_alt_W
                       (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS) THEN
  SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_Tag; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
    tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM;
    tr_tensor_diagonal_grammar_cut_deck_catalog_win]);;

let TR_TENSOR_DIAGONAL_GEXP_MCARD_MMAP = prove
 (`!X (p:A->B) m. tr_tensor_diagonal_multiset X m ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_mmap p m) = tr_tensor_diagonal_mcard m`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_GRAMMAR_MCARD_MMAP);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_WELL = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     12 * tr_tensor_diagonal_grammar_params_K p <= w /\ tr_tensor_diagonal_grammar_params_buffer p w <= Z
     ==> tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G))
           (tr_tensor_diagonal_deck_full
              (tr_tensor_diagonal_grammar_cut_deck_catalog_output b (tr_tensor_diagonal_grammar_params_K p) U A))
           (tr_tensor_diagonal_grammar_params_K p) (4096 * w) ((tr_tensor_diagonal_grammar_params_K p + 2) * Z) (12 * n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_deck b
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_output b (tr_tensor_diagonal_grammar_params_K p)
                     (U:cut_deck)
                     (A:field4_catalog))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d i. d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p)
                 (U:cut_deck) /\
          i < tr_tensor_diagonal_grammar_cut_deck_catalog_count
                (A:field4_catalog) d
          ==> tr_tensor_diagonal_grammar_cut_deck_catalog_charge A d i =
              tr_tensor_diagonal_grammar_params_tariff p w G
                (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit U) d)
                (tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit U)
                   (tr_tensor_diagonal_grammar_params_q p) d)
                (tr_tensor_diagonal_grammar_cut_deck_alt_e (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i))`
  (LABEL_TAC "chg") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_correct];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_well] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o ISPEC `FST:(((R->num)#num)#num)#T->((R->num)#num)#num` o
      MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_MCARD_MMAP o MATCH_MP
        TR_TENSOR_DIAGONAL_GRAMMAR_CFG_MULTISET) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_SIZE THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_DECK_PROJ; TR_TENSOR_DIAGONAL_GPROJ_CFG_MAP;
                  tr_tensor_diagonal_knit_proj_cfg];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
      TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC;
      TR_TENSOR_DIAGONAL_GEXP_OUTPUT_R; tr_tensor_diagonal_grammar_params_alt_bounds];
    ALL_TAC;
    ALL_TAC;
    GEN_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_RECORDS]] THEN
  (MAP_EVERY X_GEN_TAC [`r:(((R->num)#num)#num)#T`; `f:D+tr_tensor_diagonal_grammar_field4`] THEN
   REWRITE_TAC[TR_TENSOR_DIAGONAL_GPROJ_DECK_FULL_ACC; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN
   STRIP_TAC THEN
   SUBGOAL_THEN `FST (r:(((R->num)#num)#num)#T) IN
                  tr_tensor_diagonal_grammar_cut_deck_catalog_R b
                    (tr_tensor_diagonal_grammar_params_K p)
                        (U:cut_deck)
                        (A:field4_catalog)` ASSUME_TAC THENL
    [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_K p`; `U:cut_deck`;
                  `A:field4_catalog`;
                  `FST (r:(((R->num)#num)#num)#T)`] TR_TENSOR_DIAGONAL_GEXP_OUTPUT_R) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_params_K p`; `U:cut_deck`;
                  `A:field4_catalog`;
                  `FST (FST (r:(((R->num)#num)#num)#T))`; `SND (FST (r:(((R->num)#num)#num)#T))`]
     TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_CHARGE_CASES) THEN
   REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_CHARGE_BOUND];
    REWRITE_TAC[INT_ABS_NUM; INT_POS];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_TARIFF_OUTSIDE]]);;

(* ------------------------------------------------------------------------- *)
(* Factor bounds for clipping.                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GEXP_BITS_LE_C = prove
 (`!p w c. c <= 12 * tr_tensor_diagonal_grammar_params_K p
           ==> tr_tensor_diagonal_grammar_params_bits p w * c <=
               tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_bits] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(f * w) * c = (f * c) * w:num`] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_F p * (12 * tr_tensor_diagonal_grammar_params_K p)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[tr_tensor_diagonal_grammar_params_C] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_OLD = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d y.
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
     ==> abs (tr_tensor_diagonal_grammar_cut_deck_desc_value b (tr_tensor_diagonal_grammar_params_K p) U d y) <=
         &2 pow (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_desc_value; tr_tensor_diagonal_window_part] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `(&2:int) pow (tr_tensor_diagonal_grammar_params_bits p w *
                CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b (tr_tensor_diagonal_grammar_params_K p)
                        (U:cut_deck) d)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_ABS_PARTITION_LE; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDE];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_POW_MONO THEN REWRITE_TAC[INT_OF_NUM_LE; ARITH] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_BITS_LE_C THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_K p` THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_ALT = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d i y.
     tr_tensor_diagonal_grammar_cut_deck b (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) U /\
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U /\
     i < tr_tensor_diagonal_grammar_cut_deck_catalog_count A d
     ==> abs (tr_tensor_diagonal_grammar_cut_deck_alt_value b (tr_tensor_diagonal_grammar_params_K p) U d
                (tr_tensor_diagonal_grammar_cut_deck_catalog_alt A d i) y) <=
         &2 pow (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_params_alt_bounds p b (U:cut_deck) w d
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A:field4_catalog) d i)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_alt_bounds; tr_tensor_diagonal_grammar_cut_deck_alt_size] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_cut_deck_alt b (tr_tensor_diagonal_grammar_params_K p) (U:cut_deck) d
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A:field4_catalog) d i)`
  MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt; tr_tensor_diagonal_window] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_value; tr_tensor_diagonal_window_part] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `(&2:int) pow (tr_tensor_diagonal_grammar_params_bits p w *
                CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A:field4_catalog) d i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_ABS_PARTITION_LE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_POW_MONO THEN REWRITE_TAC[INT_OF_NUM_LE; ARITH] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_BITS_LE_C THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_COUNT = prove
 (`!p b (U:cut_deck) w Z n (G:(D)tr_tensor_diagonal_cost_gate)
    (A:field4_catalog) d.
     tr_tensor_diagonal_grammar_params_correct p b U w Z n G A /\
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b (tr_tensor_diagonal_grammar_params_K p) U
     ==> FINITE (tr_tensor_diagonal_grammar_cut_deck_catalog_J A d) /\
         CARD (tr_tensor_diagonal_grammar_cut_deck_catalog_J A d) <=
         2 EXP (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_correct] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_J; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[LE_TRANS; LE_EXP; tr_tensor_diagonal_grammar_params_C]);;

(* ------------------------------------------------------------------------- *)
(* Joint use of local bounds.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GEXP_COND_MUL = prove
 (`!P (a:real) b. (if P then a else &0) * b = if P then a * b else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO]);;

let TR_TENSOR_DIAGONAL_GEXP_L_CLIP = prove
 (`!p. 8 * tr_tensor_diagonal_grammar_params_B p * (tr_tensor_diagonal_grammar_params_C p + 2) <=
       tr_tensor_diagonal_grammar_params_L p`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_L; MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_VALUE = prove
 (`!p w N S (G:(D)tr_tensor_diagonal_cost_gate) j (Ix:I->bool) (Ys:Y->bool) (J:I->T->bool)
    (q:I->D->int) (m:I->num) (e:I->T->int) (x:Y->I->int) (v:Y->I->T->int).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\
     FINITE Ix /\ FINITE Ys /\ (!i. i IN Ix ==> FINITE (J i)) /\
     0 < w /\ tr_tensor_diagonal_grammar_gate_ok G S /\
     tr_tensor_diagonal_cost_gate_accept G j (\d. isum Ix (\i. q i d)) /\
     nsum Ix m <= N /\ CARD Ix <= N /\
     CARD Ys <= 2 EXP (2 * tr_tensor_diagonal_grammar_params_bits p w * N) /\
     (!i. i IN Ix
          ==> CARD (J i) <= 2 EXP (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)) /\
     (!y i. y IN Ys /\ i IN Ix
            ==> abs (x y i) <= &2 pow (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)) /\
     (!y i z. y IN Ys /\ i IN Ix /\ z IN J i
              ==> abs (v y i z) <= &2 pow (tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w)) /\
     (!y i. y IN Ys /\ i IN Ix
            ==> real_of_int (x y i) = sum (J i) (\z. &2 zpow e i z * real_of_int (v y i z)))
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (4 * tr_tensor_diagonal_grammar_patch_bits w * N))
           (tr_tensor_diagonal_cost_gate_coeff G j (\d. isum Ix (\i. q i d)) *
            real_of_int (isum Ys (\y. iproduct Ix (\i. x y i))))
           (sum (cartesian_product Ix J)
              (\z. tr_tensor_diagonal_cost_gate_coeff (tr_tensor_diagonal_grammar_params_gate p w N G) j
                     (\d. isum Ix (\i. tr_tensor_diagonal_grammar_params_tariff p w G (q i) (m i) (e i (z i)) d)) *
                   real_of_int (isum Ys (\y. iproduct Ix (\i. v y i (z i))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:I->T. tr_tensor_diagonal_cost_gate_coeff (tr_tensor_diagonal_grammar_params_gate p w N (G:(D)tr_tensor_diagonal_cost_gate)) j
               (\d. isum (Ix:I->bool) (\i. tr_tensor_diagonal_grammar_params_tariff p w G ((q:I->D->int) i) ((m:I->num) i)
                                           ((e:I->T->int) i (z i)) d)) =
             if tr_tensor_diagonal_clip Ix (tr_tensor_diagonal_grammar_params_B p) (tr_tensor_diagonal_grammar_params_L p)
                  (tr_tensor_diagonal_grammar_patch_bits w) N
                  (tr_tensor_diagonal_cost_gate_exponent G j (\d. isum Ix (\i. q i d))) (\i. e i (z i))
             then &2 zpow (tr_tensor_diagonal_cost_gate_exponent G j (\d. isum Ix (\i. q i d)) + isum Ix (\i. e i (z i)))
             else &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_cost_gate_coeff;
      TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_EXPONENT_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_cost_gate_coeff] THEN
  REWRITE_TAC[int_isum; GSYM SUM_LMUL] THEN
  W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand) SUM_SWAP (rand gl))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_SUM_BUDGET THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_grammar_params_C p * tr_tensor_diagonal_grammar_patch_bits w * N`;
                        `2 * tr_tensor_diagonal_grammar_params_bits p w * N`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[tr_tensor_diagonal_grammar_params_C; tr_tensor_diagonal_grammar_params_bits;
                tr_tensor_diagonal_grammar_params_F; tr_tensor_diagonal_grammar_patch_bits] THEN ARITH_TAC] THEN
  X_GEN_TAC `y:Y` THEN DISCH_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_GEXP_COND_MUL; GSYM SUM_RESTRICT_SET] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `\i. (x:Y->I->int) y i`] TR_TENSOR_DIAGONAL_CLIP_REAL_OF_INT_IPRODUCT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CLIP_PROD THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_BPOS; TR_TENSOR_DIAGONAL_GEXP_L_CLIP;
    tr_tensor_diagonal_grammar_patch_bits; TR_TENSOR_DIAGONAL_GRAMMAR_GATE_OK_NONPOS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_SHRINK = prove
 (`!p w N (Ix:I->bool) (m:I->num) k t m' d (e:I->int).
     tr_tensor_diagonal_grammar_params p /\ FINITE Ix /\ 0 < w /\ CARD Ix <= N /\
     nsum Ix m <= N /\
     tr_tensor_diagonal_grammar_params_rate p * nsum Ix k <= N /\
     4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p * nsum Ix t <= N /\
     tr_tensor_diagonal_clip Ix (tr_tensor_diagonal_grammar_params_B p) (tr_tensor_diagonal_grammar_params_L p)
       (tr_tensor_diagonal_grammar_patch_bits w) N d e /\
     (!i. i IN Ix
          ==> --(&(tr_tensor_diagonal_grammar_params_L p)) * &(tr_tensor_diagonal_grammar_patch_bits w) <= e i) /\
     (!i. i IN Ix
          ==> 4 * tr_tensor_diagonal_grammar_params_a p * m' i <=
              m i + 4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p * t i +
              tr_tensor_diagonal_grammar_params_rate p * k i +
              tr_tensor_diagonal_grammar_params_damage p *
                (tr_tensor_diagonal_grammar_params_low p w (e i) + tr_tensor_diagonal_grammar_params_high p w (e i)))
     ==> tr_tensor_diagonal_grammar_params_a p * nsum Ix m' <= N /\
         --(&(tr_tensor_diagonal_grammar_params_depth p w N)) <= d + isum Ix e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`Ix:I->bool`; `tr_tensor_diagonal_grammar_params_B p`; `tr_tensor_diagonal_grammar_params_L p`;
                   `tr_tensor_diagonal_grammar_patch_bits w`; `N:num`; `d:int`; `e:I->int`]
      TR_TENSOR_DIAGONAL_CLIP_LOWER) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_depth; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `tr_tensor_diagonal_grammar_params_B p`; `tr_tensor_diagonal_grammar_params_L p`;
                 `tr_tensor_diagonal_grammar_patch_bits w`; `N:num`; `d:int`; `e:I->int`]
    TR_TENSOR_DIAGONAL_CLIP_HIGH_BOUND) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LPOS] THEN
  ANTS_TAC THENL [REWRITE_TAC[tr_tensor_diagonal_grammar_patch_bits] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_SUM_HIGH] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_clip (Ix:I->bool) (tr_tensor_diagonal_grammar_params_B p) (tr_tensor_diagonal_grammar_params_L p)
       (tr_tensor_diagonal_grammar_patch_bits w) N d e` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_clip; GSYM TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_SUM_LOW] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:I. 4 * tr_tensor_diagonal_grammar_params_a p * (m':I->num) i`;
                 `\i:I. (m:I->num) i + 4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p * t i +
                        tr_tensor_diagonal_grammar_params_rate p * k i +
                        tr_tensor_diagonal_grammar_params_damage p *
                        (tr_tensor_diagonal_grammar_params_low p w ((e:I->int) i) + tr_tensor_diagonal_grammar_params_high p w (e i))`;
                 `Ix:I->bool`] NSUM_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_LMUL; LEFT_ADD_DISTRIB] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_B]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas for the transport: recoding statistics (step 1), then     *)
(* records and keys (step 2, a refinement in the sense of                    *)
(* Tensor/tr_tensor_diagonal_grammar_project.ml).                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GEXP_ISUM_COND = prove
 (`!P (s:A->bool) (f:A->int). isum s (\x. if P then f x else &0) = if P then isum s f else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ISUM_0; ETA_AX]);;

let TR_TENSOR_DIAGONAL_GEXP_MISUM_COND = prove
 (`!P (m:A->num) (f:A->int).
     tr_tensor_diagonal_misum m (\x. if P then f x else &0) = if P then tr_tensor_diagonal_misum m f else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_misum] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO; ISUM_0]);;

let TR_TENSOR_DIAGONAL_GEXP_GATE = prove
 (`!(G:(D)tr_tensor_diagonal_cost_gate) (Dn:num->bool) ed dd.
     tr_tensor_diagonal_cost_gate G /\
     (!d. d IN tr_tensor_diagonal_cost_gate_D G ==> ed d IN Dn /\ dd (ed d) = d) /\
     (!n. n IN Dn ==> dd n IN tr_tensor_diagonal_cost_gate_D G /\ ed (dd n) = n)
     ==> tr_tensor_diagonal_cost_gate
           (tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G (dd n))
              (\n. tr_tensor_diagonal_cost_gate_limit G (dd n)) (ed (tr_tensor_diagonal_cost_gate_tau G))) /\
         tr_tensor_diagonal_cost_gate_D
           (tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G (dd n))
              (\n. tr_tensor_diagonal_cost_gate_limit G (dd n)) (ed (tr_tensor_diagonal_cost_gate_tau G))) = Dn /\
         (!S. tr_tensor_diagonal_grammar_gate_ok
                (tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G (dd n))
                   (\n. tr_tensor_diagonal_cost_gate_limit G (dd n)) (ed (tr_tensor_diagonal_cost_gate_tau G))) S <=>
              tr_tensor_diagonal_grammar_gate_ok G S) /\
         (!j f. tr_tensor_diagonal_cost_gate_accept
                  (tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G (dd n))
                     (\n. tr_tensor_diagonal_cost_gate_limit G (dd n)) (ed (tr_tensor_diagonal_cost_gate_tau G))) j
                  (\n. if n IN Dn then f (dd n) else &0) <=>
                tr_tensor_diagonal_cost_gate_accept G j f) /\
         (!j f. tr_tensor_diagonal_cost_gate_exponent
                  (tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G (dd n))
                     (\n. tr_tensor_diagonal_cost_gate_limit G (dd n)) (ed (tr_tensor_diagonal_cost_gate_tau G))) j
                  (\n. if n IN Dn then f (dd n) else &0) =
                tr_tensor_diagonal_cost_gate_exponent G j f)`,
  ASM_SMT_TAC[tr_tensor_diagonal_cost_gate; tr_tensor_diagonal_cost_gate_D;
    tr_tensor_diagonal_cost_gate_slope; tr_tensor_diagonal_cost_gate_limit;
    tr_tensor_diagonal_cost_gate_tau; tr_tensor_diagonal_grammar_gate_ok;
    tr_tensor_diagonal_cost_gate_accept; tr_tensor_diagonal_cost_gate_exponent]);;

let TR_TENSOR_DIAGONAL_GEXP_STAT_KIT = prove
 (`!(U:(R,K,D)tr_tensor_diagonal_kit) (Dn:num->bool) (dd:num->D) (U1:(R,K,num)tr_tensor_diagonal_kit).
     U1 = tr_tensor_diagonal_mk_kit
            (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U))
               (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit U))
               (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit U))
               (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit U))
               (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U))
               (\r n. if n IN Dn then tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r (dd n) else &0)
               (tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U)))
            (tr_tensor_diagonal_kit_wt U)
     ==> (!b. tr_tensor_diagonal_kit b U1 <=> tr_tensor_diagonal_kit b U) /\
         (!x. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit U1) x =
              tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit U) x) /\
         tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U1) = tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
         tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U1) = tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) /\
         tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U1) =
           (\r n. if n IN Dn then tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) r (dd n) else &0) /\
         (!m. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_kit_knit U1) m =
              (\n. if n IN Dn then tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_kit_knit U) m (dd n) else &0)) /\
         (!q m. tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_kit_knit U1) q m =
                tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_kit_knit U) q m) /\
         tr_tensor_diagonal_kit_weight U1 = tr_tensor_diagonal_kit_weight U`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_kit;
    tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_kit_wt; tr_tensor_diagonal_knit;
    tr_tensor_diagonal_knit_cfg; tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_roots;
    tr_tensor_diagonal_knit_exposes; tr_tensor_diagonal_knit_cost; tr_tensor_diagonal_knit_mass;
    tr_tensor_diagonal_kit_weight; tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal;
    tr_tensor_diagonal_knit_bit; tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock;
    tr_tensor_diagonal_knit_charge; tr_tensor_diagonal_knit_heat;
    TR_TENSOR_DIAGONAL_GEXP_MISUM_COND]);;

let TR_TENSOR_DIAGONAL_GEXP_FORALL_BIJ = prove
 (`!(h:A->B) s t P. BIJ h s t ==> ((!y. y IN t ==> P y) <=> (!x. x IN s ==> P (h x)))`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GEXP_STAT = prove
 (`!(Xs:X->bool) (U:X->(R,K,D)tr_tensor_diagonal_kit) (G:(D)tr_tensor_diagonal_cost_gate).
     FINITE (tr_tensor_diagonal_cost_gate_D G) /\ tr_tensor_diagonal_cost_gate G /\
     (!x r d. x IN Xs /\ r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)) /\
              ~(d IN tr_tensor_diagonal_cost_gate_D G)
              ==> tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (U x)) r d = &0)
     ==> ?(G':(num)tr_tensor_diagonal_cost_gate) (U1:X->(R,K,num)tr_tensor_diagonal_kit).
           tr_tensor_diagonal_cost_gate G' /\ FINITE (tr_tensor_diagonal_cost_gate_D G') /\
           CARD (tr_tensor_diagonal_cost_gate_D G') = CARD (tr_tensor_diagonal_cost_gate_D G) /\
           (!S. tr_tensor_diagonal_grammar_gate_ok G' S <=> tr_tensor_diagonal_grammar_gate_ok G S) /\
           (!x bb. tr_tensor_diagonal_kit bb (U1 x) <=> tr_tensor_diagonal_kit bb (U x)) /\
           (!x h w Z n.
              x IN Xs
              ==> (tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_cost_gate_D G') (U1 x) h w Z n <=>
                   tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_cost_gate_D G) (U x) h w Z n)) /\
           (!(Ix:I->bool) a xb j.
              tr_tensor_diagonal_bundle_value Ix (\i. U1 (a i)) G' xb j =
              tr_tensor_diagonal_bundle_value Ix (\i. U (a i)) G xb j) /\
           (!(Ix:I->bool) a xb j q N P.
              tr_tensor_diagonal_grammar_budgeted Ix (\i. U1 (a i)) G' xb j q N P <=>
              tr_tensor_diagonal_grammar_budgeted Ix (\i. U (a i)) G xb j q N P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?(Dn:num->bool) (ed:D->num) dd.
      FINITE Dn /\ CARD Dn = CARD (tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate)) /\
      (!d. d IN tr_tensor_diagonal_cost_gate_D G ==> ed d IN Dn /\ dd (ed d) = d) /\
      (!n. n IN Dn ==> dd n IN tr_tensor_diagonal_cost_gate_D G /\ ed (dd n) = n)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{i:num | i < CARD (tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate))}` THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; CARD_EQ_BIJECTIONS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GEXP_GATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?U1:X->(R,K,num)tr_tensor_diagonal_kit. !x.
      U1 x = tr_tensor_diagonal_mk_kit
            (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit ((U:X->(R,K,D)tr_tensor_diagonal_kit) x)))
               (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (U x)))
               (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (U x)))
               (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (U x)))
               (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)))
               (\r n. if n IN Dn then tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (U x)) r ((dd:num->D) n) else &0)
               (tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit (U x))))
            (tr_tensor_diagonal_kit_wt (U x))`
  (X_CHOOSE_THEN `U1:X->(R,K,num)tr_tensor_diagonal_kit` (LABEL_TAC "U1")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL];
    ALL_TAC] THEN
  REMOVE_THEN "U1" (MP_TAC o GEN `x:X` o MATCH_MP TR_TENSOR_DIAGONAL_GEXP_STAT_KIT o SPEC `x:X`) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_cost_gate Dn (\n. tr_tensor_diagonal_cost_gate_slope G ((dd:num->D) n))
                (\n. tr_tensor_diagonal_cost_gate_limit G (dd n))
                ((ed:D->num) (tr_tensor_diagonal_cost_gate_tau (G:(D)tr_tensor_diagonal_cost_gate)))` THEN
  EXISTS_TAC `U1:X->(R,K,num)tr_tensor_diagonal_kit` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_grammar_well] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_bundle_value;
      tr_tensor_diagonal_bundle_cost; TR_TENSOR_DIAGONAL_GEXP_ISUM_COND];
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_budgeted; tr_tensor_diagonal_grammar_volume;
      tr_tensor_diagonal_grammar_bill; TR_TENSOR_DIAGONAL_GEXP_ISUM_COND]]);;

let TR_TENSOR_DIAGONAL_GEXP_PAIR_DECODE = prove
 (`!(ek:K->num) dk (a:K#K) (c:K#K).
     dk (ek (FST a)) = FST a /\ dk (ek (SND a)) = SND a /\
     dk (ek (FST c)) = FST c /\ dk (ek (SND c)) = SND c
     ==> (((ek (FST a), ek (SND a)) = (ek (FST c), ek (SND c)) <=> a = c) /\
          ((ek (FST a), ek (SND a)) = tr_tensor_diagonal_swap (ek (FST c), ek (SND c)) <=>
           a = tr_tensor_diagonal_swap c))`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_swap; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GEXP_RECODE_KNIT = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) (er:R->num) dr (ek:K->num) dk (Rn:num->bool) (Kn:num->bool).
     tr_tensor_diagonal_knit b L /\
     (!r. r IN tr_tensor_diagonal_knit_R L ==> er r IN Rn /\ dr (er r) = r) /\
     (!i. i IN Rn ==> dr i IN tr_tensor_diagonal_knit_R L /\ er (dr i) = i) /\
     (!r p. r IN tr_tensor_diagonal_knit_R L /\ p < 4
            ==> ek (FST (tr_tensor_diagonal_knit_sock L r p)) IN Kn /\
                ek (SND (tr_tensor_diagonal_knit_sock L r p)) IN Kn /\
                dk (ek (FST (tr_tensor_diagonal_knit_sock L r p))) = FST (tr_tensor_diagonal_knit_sock L r p) /\
                dk (ek (SND (tr_tensor_diagonal_knit_sock L r p))) = SND (tr_tensor_diagonal_knit_sock L r p))
     ==> tr_tensor_diagonal_knit b
           (tr_tensor_diagonal_mk_knit Rn (\r. tr_tensor_diagonal_knit_terminal L (dr r))
              (\r. tr_tensor_diagonal_knit_bit L (dr r)) Kn
              (\r p. ek (FST (tr_tensor_diagonal_knit_sock L (dr r) p)),
                     ek (SND (tr_tensor_diagonal_knit_sock L (dr r) p)))
              (\r. tr_tensor_diagonal_knit_charge L (dr r)) (\r. tr_tensor_diagonal_knit_heat L (dr r)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "er")
    (CONJUNCTS_THEN2 (LABEL_TAC "dr") (LABEL_TAC "ek")))) THEN
  REWRITE_TAC[tr_tensor_diagonal_knit; tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal;
              tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ty")
    (CONJUNCTS_THEN2 (LABEL_TAC "kk") (LABEL_TAC "sd"))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `Rn = IMAGE (er:R->num) (tr_tensor_diagonal_knit_R (L:(R,K,D)tr_tensor_diagonal_knit))` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE]; ASM_SIMP_TAC[FINITE_IMAGE]];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "sd" (MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `\v:num. (dr:num->R) (f v)`]) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) o (\v. (dr:num->R) (f v)) = (\r. tr_tensor_diagonal_knit_terminal L (dr r)) o (f:num->num)` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_PAIR_DECODE; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_on_ports; tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART]);;

let TR_TENSOR_DIAGONAL_GEXP_RECODE = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit) (er:R->num) dr (ek:K->num) dk (Rn:num->bool) (Kn:num->bool).
     tr_tensor_diagonal_kit b U /\
     (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) ==> er r IN Rn /\ dr (er r) = r) /\
     (!i. i IN Rn ==> dr i IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ er (dr i) = i) /\
     (!r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ p < 4
            ==> ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p)) IN Kn /\
                ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p)) IN Kn /\
                dk (ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))) =
                FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p) /\
                dk (ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))) =
                SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))
     ==> tr_tensor_diagonal_kit b
           (tr_tensor_diagonal_mk_kit
            (tr_tensor_diagonal_mk_knit Rn (\r. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit U) (dr r))
               (\r. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit U) (dr r)) Kn
               (\r p. ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) (dr r) p)),
                      ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) (dr r) p)))
               (\r. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) (dr r))
               (\r. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) (dr r)))
            (\r. tr_tensor_diagonal_kit_wt U (dr r))) /\
         tr_tensor_diagonal_kit_refines
           (tr_tensor_diagonal_mk_kit
            (tr_tensor_diagonal_mk_knit Rn (\r. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit U) (dr r))
               (\r. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit U) (dr r)) Kn
               (\r p. ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) (dr r) p)),
                      ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) (dr r) p)))
               (\r. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit U) (dr r))
               (\r. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) (dr r)))
            (\r. tr_tensor_diagonal_kit_wt U (dr r))) U dr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "er")
    (CONJUNCTS_THEN2 (LABEL_TAC "dr") (LABEL_TAC "ek")))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit b (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit))` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_kit]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL [`b:num`; `tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)`]
      TR_TENSOR_DIAGONAL_GEXP_RECODE_KNIT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `L = tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)` THEN
  SUBGOAL_THEN `!r p s q. r IN tr_tensor_diagonal_knit_R (L:(R,K,D)tr_tensor_diagonal_knit) /\ p < 4 /\ s IN tr_tensor_diagonal_knit_R L /\ q < 4
     ==> ((((ek:K->num) (FST (tr_tensor_diagonal_knit_sock L r p)), ek (SND (tr_tensor_diagonal_knit_sock L r p))) =
           (ek (FST (tr_tensor_diagonal_knit_sock L s q)), ek (SND (tr_tensor_diagonal_knit_sock L s q))) <=>
           tr_tensor_diagonal_knit_sock L r p = tr_tensor_diagonal_knit_sock L s q) /\
          ((ek (FST (tr_tensor_diagonal_knit_sock L r p)), ek (SND (tr_tensor_diagonal_knit_sock L r p))) =
           tr_tensor_diagonal_swap (ek (FST (tr_tensor_diagonal_knit_sock L s q)), ek (SND (tr_tensor_diagonal_knit_sock L s q))) <=>
           tr_tensor_diagonal_knit_sock L r p = tr_tensor_diagonal_swap (tr_tensor_diagonal_knit_sock L s q)))`
  (LABEL_TAC "dec") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_PAIR_DECODE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_knit_proj
      (tr_tensor_diagonal_mk_knit Rn (\r. tr_tensor_diagonal_knit_terminal (L:(R,K,D)tr_tensor_diagonal_knit) ((dr:num->R) r))
         (\r. tr_tensor_diagonal_knit_bit L (dr r)) Kn
         (\r p. (ek:K->num) (FST (tr_tensor_diagonal_knit_sock L (dr r) p)),
                ek (SND (tr_tensor_diagonal_knit_sock L (dr r) p)))
         (\r. tr_tensor_diagonal_knit_charge L (dr r)) (\r. tr_tensor_diagonal_knit_heat L (dr r))) L dr`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_knit_proj; tr_tensor_diagonal_knit_R;
     tr_tensor_diagonal_knit_terminal;
     tr_tensor_diagonal_knit_bit; tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_knit_charge;
     tr_tensor_diagonal_knit_heat];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_kit_wt;
     tr_tensor_diagonal_knit_R];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_kit_refines; tr_tensor_diagonal_kit_knit;
    tr_tensor_diagonal_kit_wt] THEN X_GEN_TAC `x:num->bool` THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_KNIT_PROJ_BIJECTIVE_CFG THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE; tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_sock] THEN
  EXISTS_TAC `RESTRICTION W (\v:num. (er:R->num) ((f:num->R) v))` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION; tr_tensor_diagonal_map_match;
    tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_map; TR_TENSOR_DIAGONAL_MAP_IN_DART; FUN_EQ_THM]);;


let TR_TENSOR_DIAGONAL_GEXP_WELL_REFINES = prove
 (`!(Dx:D->bool) (U:(R,K,D)tr_tensor_diagonal_kit) (L:(S,M,D)tr_tensor_diagonal_kit) p h w Z n.
     tr_tensor_diagonal_kit_refines U L p /\ FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)) /\
     (!r s. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\
            s IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ p r = p s ==> r = s) /\
     (!t. t IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit L)
          ==> ?r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ p r = t)
     ==> (tr_tensor_diagonal_grammar_well Dx U h w Z n <=> tr_tensor_diagonal_grammar_well Dx L h w Z n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_kit_refines; tr_tensor_diagonal_knit_proj] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_well] THEN
  MATCH_MP_TAC(TAUT `(a <=> a') /\ (b <=> b') /\ (c <=> c') /\ (d <=> d') /\ (e <=> e')
                     ==> (a /\ b /\ c /\ d /\ e <=> a' /\ b' /\ c' /\ d' /\ e')`) THEN
  REPEAT CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:num->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->bool`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_GEXP_FORALL_BIJ th]) THEN
    REWRITE_TAC[tr_tensor_diagonal_knit_proj_cfg; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_MCARD_MMAP; tr_tensor_diagonal_knit_valid];
    ASM_MESON_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num` THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN
     `{r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (L:(S,M,D)tr_tensor_diagonal_kit)) /\
           tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit L) r <= t} =
      IMAGE (p:R->S) {r | r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)) /\
           tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit U) r <= t}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

let TR_TENSOR_DIAGONAL_GEXP_BUDGETED_REFINES = prove
 (`!(Ix:I->bool) (U:I->(R,K,D)tr_tensor_diagonal_kit) (L:I->(S,M,D)tr_tensor_diagonal_kit) p G x j q N P.
     (!i. i IN Ix ==> tr_tensor_diagonal_kit_refines (U i) (L i) (p i))
     ==> (tr_tensor_diagonal_grammar_budgeted Ix U G x j q N P <=>
          tr_tensor_diagonal_grammar_budgeted Ix L G x j q N P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted; GSYM IMP_IMP] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((L:I->(S,M,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_proj_cfg ((p:I->R->S) i)`] TR_TENSOR_DIAGONAL_GPROJ_CP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_kit_refines];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_GEXP_FORALL_BIJ th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:I->R->num` THEN
  ASM_CASES_TAC `(c:I->R->num) IN cartesian_product Ix
     (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_knit_proj (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i))
                                  (tr_tensor_diagonal_kit_knit ((L:I->(S,M,D)tr_tensor_diagonal_kit) i)) ((p:I->R->S) i) /\
                                tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U i))) ((c:I->R->num) i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:I) IN Ix`)) THEN
      SIMP_TAC[tr_tensor_diagonal_kit_refines];
      UNDISCH_TAC `(c:I->R->num) IN cartesian_product Ix
        (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i)) ((x:I->num->bool) i))` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_kit_knit ((L:I->(S,M,D)tr_tensor_diagonal_kit) i))
      (RESTRICTION Ix (\i. tr_tensor_diagonal_knit_proj_cfg ((p:I->R->S) i) ((c:I->R->num) i))) =
    tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_kit_knit ((U:I->(R,K,D)tr_tensor_diagonal_kit) i)) c /\
    tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_kit_knit (L i)) q
      (RESTRICTION Ix (\i. tr_tensor_diagonal_knit_proj_cfg (p i) (c i))) =
    tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_kit_knit (U i)) q c`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_grammar_volume; FUN_EQ_THM] THEN
  ASM_SMT_TAC[ISUM_EQ; RESTRICTION; tr_tensor_diagonal_knit_proj_cfg;
    TR_TENSOR_DIAGONAL_KNIT_PROJ_COST_MAP; NSUM_EQ; TR_TENSOR_DIAGONAL_KNIT_PROJ_MASS_MAP]);;

let TR_TENSOR_DIAGONAL_GEXP_CODES = prove
 (`!b (U:(R,K,D)tr_tensor_diagonal_kit).
     tr_tensor_diagonal_kit b U
     ==> ?(er:R->num) dr (ek:K->num) dk.
           (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U)
                ==> er r IN {i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U))} /\ dr (er r) = r) /\
           (!i. i IN {i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U))}
                ==> dr i IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ er (dr i) = i) /\
           (!r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit U) /\ p < 4
                  ==> ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p)) IN (:num) /\
                      ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p)) IN (:num) /\
                      dk (ek (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))) =
                      FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p) /\
                      dk (ek (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))) =
                      SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_kit; tr_tensor_diagonal_knit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit))`;
                 `{i:num | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)))}`]
    CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `er:R->num` (X_CHOOSE_THEN `dr:num->R` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit))`;
                 `tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit))`]
    TR_TENSOR_DIAGONAL_GPROJ_KEYS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `KS = {k:K | ?r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)) /\ p < 4 /\
                     (k = FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p) \/
                      k = SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p))}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`KS:K->bool`; `{i:num | i < CARD (KS:K->bool)}`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `ek:K->num` (X_CHOOSE_THEN `dk:num->K` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`er:R->num`; `dr:num->R`; `ek:K->num`; `dk:num->K`] THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U:(R,K,D)tr_tensor_diagonal_kit)) r p) IN KS /\
    SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit U) r p) IN KS`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "KS" THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_GEXP_REC = prove
 (`!(Xs:X->bool) b (U:X->(R,K,D)tr_tensor_diagonal_kit).
     (!x. x IN Xs ==> tr_tensor_diagonal_kit (b x) (U x))
     ==> ?U':X->(num,num,D)tr_tensor_diagonal_kit.
           (!x. x IN Xs ==> tr_tensor_diagonal_kit (b x) (U' x)) /\
           (!x Dx h w Z n.
              x IN Xs
              ==> (tr_tensor_diagonal_grammar_well Dx (U' x) h w Z n <=>
                   tr_tensor_diagonal_grammar_well Dx (U x) h w Z n)) /\
           (!(Ix:I->bool) a C xb j.
              FINITE Ix /\ (!i. i IN Ix ==> a i IN Xs)
              ==> tr_tensor_diagonal_bundle_value Ix (\i. U' (a i)) C xb j =
                  tr_tensor_diagonal_bundle_value Ix (\i. U (a i)) C xb j) /\
           (!(Ix:I->bool) a C xb j q N P.
              (!i. i IN Ix ==> a i IN Xs)
              ==> (tr_tensor_diagonal_grammar_budgeted Ix (\i. U' (a i)) C xb j q N P <=>
                   tr_tensor_diagonal_grammar_budgeted Ix (\i. U (a i)) C xb j q N P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?(er:X->R->num) (dr:X->num->R) (ek:X->K->num) (dk:X->num->K). !x. x IN Xs ==>
       (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit ((U:X->(R,K,D)tr_tensor_diagonal_kit) x))
            ==> er x r IN {i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)))} /\ dr x (er x r) = r) /\
       (!i. i IN {i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)))}
            ==> dr x i IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)) /\ er x (dr x i) = i) /\
       (!r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)) /\ p < 4
              ==> ek x (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p)) IN (:num) /\
                  ek x (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p)) IN (:num) /\
                  dk x (ek x (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p))) =
                  FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p) /\
                  dk x (ek x (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p))) =
                  SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) r p))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_CODES THEN EXISTS_TAC `(b:X->num) x` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?U':X->(num,num,D)tr_tensor_diagonal_kit. !x. U' x = tr_tensor_diagonal_mk_kit
            (tr_tensor_diagonal_mk_knit {i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit ((U:X->(R,K,D)tr_tensor_diagonal_kit) x)))}
               (\r. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (U x)) ((dr:X->num->R) x r))
               (\r. tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (U x)) (dr x r)) (:num)
               (\r p. (ek:X->K->num) x (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) (dr x r) p)),
                      ek x (SND (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (U x)) (dr x r) p)))
               (\r. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (U x)) (dr x r))
               (\r. tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_kit_knit (U x)) (dr x r)))
            (\r. tr_tensor_diagonal_kit_wt (U x) (dr x r))`
  (X_CHOOSE_THEN `U':X->(num,num,D)tr_tensor_diagonal_kit` (LABEL_TAC "U'")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:X. x IN Xs
          ==> tr_tensor_diagonal_kit ((b:X->num) x) ((U':X->(num,num,D)tr_tensor_diagonal_kit) x) /\
              tr_tensor_diagonal_kit_refines (U' x) ((U:X->(R,K,D)tr_tensor_diagonal_kit) x) ((dr:X->num->R) x) /\
              FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U' x))) /\
              (!r s. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U' x)) /\
                     s IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U' x)) /\ dr x r = dr x s ==> r = s) /\
              (!t. t IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x))
                   ==> ?r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U' x)) /\ dr x r = t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN USE_THEN "U'" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`(b:X->num) x`; `(U:X->(R,K,D)tr_tensor_diagonal_kit) x`; `(er:X->R->num) x`; `(dr:X->num->R) x`;
                   `(ek:X->K->num) x`; `(dk:X->num->K) x`;
                   `{i | i < CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit ((U:X->(R,K,D)tr_tensor_diagonal_kit) x)))}`;
                   `(:num)`] TR_TENSOR_DIAGONAL_GEXP_RECODE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_R; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "U'" (K ALL_TAC) THEN
  EXISTS_TAC `U':X->(num,num,D)tr_tensor_diagonal_kit` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_WELL_REFINES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_KIT_REFINES_VALUE THEN
    MAP_EVERY EXISTS_TAC [`\i:I. (b:X->num) (a i)`; `\i:I. (dr:X->num->R) (a i)`] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GEXP_BUDGETED_REFINES THEN
    EXISTS_TAC `\i:I. (dr:X->num->R) (a i)` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of kits and their gate to records, keys and statistics in num   *)
(* (used in Tensor/tr_tensor_diagonal_grammar_step.ml, whose stages change   *)
(* the types).                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_KITS_TO_NUM = prove
 (`!(Xs:X->bool) b (U:X->(R,K,D)tr_tensor_diagonal_kit) (G:(D)tr_tensor_diagonal_cost_gate).
     FINITE (tr_tensor_diagonal_cost_gate_D G) /\ tr_tensor_diagonal_cost_gate G /\
     (!x. x IN Xs ==> tr_tensor_diagonal_kit (b x) (U x)) /\
     (!x r d. x IN Xs /\ r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (U x)) /\
              ~(d IN tr_tensor_diagonal_cost_gate_D G)
              ==> tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (U x)) r d = &0)
     ==> ?(G':(num)tr_tensor_diagonal_cost_gate) (U':X->(num,num,num)tr_tensor_diagonal_kit).
           tr_tensor_diagonal_cost_gate G' /\ FINITE (tr_tensor_diagonal_cost_gate_D G') /\
           CARD (tr_tensor_diagonal_cost_gate_D G') = CARD (tr_tensor_diagonal_cost_gate_D G) /\
           (!S. tr_tensor_diagonal_grammar_gate_ok G' S <=> tr_tensor_diagonal_grammar_gate_ok G S) /\
           (!x. x IN Xs ==> tr_tensor_diagonal_kit (b x) (U' x)) /\
           (!x h w Z n.
              x IN Xs
              ==> (tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_cost_gate_D G') (U' x) h w Z n <=>
                   tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_cost_gate_D G) (U x) h w Z n)) /\
           (!(Ix:I->bool) a xb j.
              FINITE Ix /\ (!i. i IN Ix ==> a i IN Xs)
              ==> tr_tensor_diagonal_bundle_value Ix (\i. U' (a i)) G' xb j =
                  tr_tensor_diagonal_bundle_value Ix (\i. U (a i)) G xb j) /\
           (!(Ix:I->bool) a xb j q N P.
              FINITE Ix /\ (!i. i IN Ix ==> a i IN Xs)
              ==> (tr_tensor_diagonal_grammar_budgeted Ix (\i. U' (a i)) G' xb j q N P <=>
                   tr_tensor_diagonal_grammar_budgeted Ix (\i. U (a i)) G xb j q N P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GEXP_STAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G':(num)tr_tensor_diagonal_cost_gate`
    (X_CHOOSE_THEN `U1:X->(R,K,num)tr_tensor_diagonal_kit` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`Xs:X->bool`; `b:X->num`; `U1:X->(R,K,num)tr_tensor_diagonal_kit`]
    TR_TENSOR_DIAGONAL_GEXP_REC) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U':X->(num,num,num)tr_tensor_diagonal_kit` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`G':(num)tr_tensor_diagonal_cost_gate`; `U':X->(num,num,num)tr_tensor_diagonal_kit`] THEN
  ASM_SIMP_TAC[]);;
