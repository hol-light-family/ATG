(* ------------------------------------------------------------------------- *)
(* A compression round on a bundle of cut decks with catalogs: the fiber of  *)
(* new configurations over an old tuple                                      *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DESCEND, _BOUNDS, _BUDGETED) and the     *)
(* numerical comparison of the bundle values                                 *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_STEP_NEAR); the round schedule                *)
(* (tr_tensor_diagonal_grammar_params_area, _width, _cap, _dim, _terminals,  *)
(* _quota), the fixed-scale conditions                                       *)
(* tr_tensor_diagonal_grammar_params_plan, the stages of the iteration       *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_START, _PLAN_ADVANCE,             *)
(* _PLAN_FINISH, _PLAN_COMPRESS), the large-scale cost calculus              *)
(* (tr_tensor_diagonal_grammar_large, tr_tensor_diagonal_grammar_cost)       *)
(* verifying the plan conditions at large scales                             *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN), and the assembly step           *)
(* TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP.               *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_grammar_expand.ml,              *)
(* Tensor/tr_tensor_diagonal_grammar_reset.ml,                               *)
(* Tensor/tr_tensor_diagonal_grammar_replace.ml and                          *)
(* Tensor/tr_tensor_diagonal_grammar_spec.ml):                               *)
(* - Bundles: families on a finite index set Ix of any type I; all cut       *)
(*   decks of a bundle share the types                                       *)
(*   (D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck (statistics D, part      *)
(*   names Q, keys M, records R, states Y) and the catalogs have type        *)
(*   (D+tr_tensor_diagonal_grammar_field4,R,T)                               *)
(*   tr_tensor_diagonal_grammar_cut_deck_catalog. The typing (cut deck       *)
(*   validity, tr_tensor_diagonal_grammar_params_correct for every index,    *)
(*   configurations, finiteness) is explicit. The fiber over an old tuple c  *)
(*   is the cartesian product over Ix of the output configurations v over    *)
(*   c i (tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i).   *)
(*   The full kit of L i is tr_tensor_diagonal_deck_full of the deck of      *)
(*   L i; that of the output is tr_tensor_diagonal_deck_full of the output   *)
(*   deck.                                                                   *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT, _EXHIBITS, _CHOICES, _DECOMP,  *)
(*   _ACCOUNT_OLD, _WEIGHT_OLD, _WEIGHT_NEW, _PHI_BIJ and _FIBER are proof   *)
(*   devices of the four theorems of the round (the exhibits,                *)
(*   tr_tensor_diagonal_grammar_cut_deck_exhibit, are predicates on index    *)
(*   sets of numbers). _EXHIBIT_SIZES, _CHOICE_FACTS and _CORRECT_DECKS say, *)
(*   for every index of a bundle, what the exhibits, the chosen alternatives *)
(*   and the correct catalogs give; _BIJ_SIGMA is the bijection of products  *)
(*   behind _PHI_BIJ, _CHOICES_SLICE the slice of a choice at one index.     *)
(* - Schedule: area, width, dim, terminals do not take the parameters p;     *)
(*   cap and quota take p. Monotone and antitone are written out             *)
(*   (TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDTH_MONO, _AREA_MONO, _CAP_MONO,   *)
(*   _DIM_MONO, _QUOTA_ANTI). The fixed-scale conditions are the predicate   *)
(*   tr_tensor_diagonal_grammar_params_plan p m z t s e.                     *)
(* - A stage is the predicate                                                *)
(*   tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl r G U on      *)
(*   data with statistics, records and keys in num (each round extends the   *)
(*   statistics by tr_tensor_diagonal_grammar_field4; the data of the next   *)
(*   stage are brought back to num by                                        *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_KITS_TO_NUM). The slab library is indexed    *)
(*   by a set Ax of numbers with slabs of type (num,num) (as in              *)
(*   tr_tensor_diagonal_has_compression); the invariant quantifies over      *)
(*   finite index sets of numbers (as the nearness conjunct of               *)
(*   tr_tensor_diagonal_grammar_compression). The invariant                  *)
(*   tr_tensor_diagonal_grammar_well includes the conjunct that charges      *)
(*   vanish outside the coordinate set of the gate. That a stage exists is   *)
(*   an existential over (G, U).                                             *)
(* - tr_tensor_diagonal_grammar_large P: P holds at all valid scales s       *)
(*   with T0 <= tr_tensor_diagonal_scale_T s, for some T0.                   *)
(*   tr_tensor_diagonal_grammar_cost d x is tr_tensor_diagonal_grammar_large *)
(*   of the bound x s <= 2 EXP (tr_tensor_diagonal_scale_T s EXP d). The     *)
(*   statements for all large widths have explicit thresholds.               *)
(* - The separator schemes of                                                *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_COMPRESS have alphabets of num   *)
(*   (as in TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP); in              *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_ADVANCE the alphabet type is     *)
(*   any.                                                                    *)
(* - TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP states the   *)
(*   implication from tr_tensor_diagonal_patch_rule to                       *)
(*   tr_tensor_diagonal_has_compression. The panel certificates, the open    *)
(*   lift, the sparse genus and the separator are not hypotheses:            *)
(*   Tensor/tr_tensor_diagonal_grammar_reset.ml cites                        *)
(*   TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP,                        *)
(*   Tensor/tr_tensor_diagonal_grammar_replace.ml cites                      *)
(*   TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP and                      *)
(*   TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE, and the assembly step cites        *)
(*   TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP, for which this file     *)
(*   also needs Tensor/tr_tensor_diagonal_separator_construction.ml.         *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 108 of the 109 phrases of this file are kept. *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_grammar_expand.ml";;
needs "Tensor/tr_tensor_diagonal_separator_construction.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A round on a bundle: the fiber over an old configuration tuple.           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ISUM_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> isum (tr_tensor_diagonal_sigma Ix Vs) f = isum Ix (\i. isum (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[isum; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_INT_ADD]);;

(* The parts of an exhibit, for every index of a bundle: sizes and sums.     *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBIT_SIZES = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) x c (Ixs:I->num->bool) ds wirs.
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> !i. i IN Ix
             ==> FINITE (Ixs i) /\
                 (!k. k IN Ixs i
                      ==> ds i k IN tr_tensor_diagonal_grammar_cut_deck_desc (b i)
                                      (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
                 CARD (Ixs i) <= tr_tensor_diagonal_mcard (c i) /\
                 tr_tensor_diagonal_grammar_params_rate p *
                 nsum (Ixs i) (\k. tr_tensor_diagonal_grammar_cut_deck_desc_k (b i)
                                     (tr_tensor_diagonal_grammar_params_K p) (L i) (ds i k)) <=
                 tr_tensor_diagonal_mcard (c i) /\
                 nsum (Ixs i) (\k. tr_tensor_diagonal_knit_terms
                                     (tr_tensor_diagonal_grammar_cut_deck_knit (L i))
                                       (ds i k)) = b i /\
                 nsum (Ixs i) (\k. tr_tensor_diagonal_knit_mass
                   (tr_tensor_diagonal_grammar_cut_deck_knit (L i))
                                     (tr_tensor_diagonal_grammar_params_q p) (ds i k)) =
                 tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (L i))
                   (tr_tensor_diagonal_grammar_params_q p) (c i) /\
                 (!e. isum (Ixs i) (\k. tr_tensor_diagonal_knit_cost
                                          (tr_tensor_diagonal_grammar_cut_deck_knit
                                            (L i)) (ds i k) e) =
                      tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit
                        (L i)) (c i) e)`,
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_COUNTS;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_BOUND; TR_TENSOR_DIAGONAL_GREP_ARITY_EQ;
      tr_tensor_diagonal_grammar_cut_deck_exhibit]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT_OLD = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) x c (Ixs:I->num->bool) ds wirs.
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> FINITE (tr_tensor_diagonal_sigma Ix Ixs) /\
         (!i. i IN Ix ==> FINITE (Ixs i)) /\
         tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c =
         (\d. isum (tr_tensor_diagonal_sigma Ix Ixs)
                (\s. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s))) (ds (FST s) (SND s)) d)) /\
         tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i))
           (tr_tensor_diagonal_grammar_params_q p) c =
         nsum (tr_tensor_diagonal_sigma Ix Ixs)
           (\s. tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s)))
                  (tr_tensor_diagonal_grammar_params_q p) (ds (FST s) (SND s)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBIT_SIZES) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA; tr_tensor_diagonal_grammar_bill;
    tr_tensor_diagonal_grammar_volume; TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ISUM_SIGMA;
    TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA]);;

(* The alternatives chosen in a bundle of catalogs: their bounds and charges. *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICE_FACTS = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    c (Ixs:I->num->bool) ds wirs js w Z n (G:(D)tr_tensor_diagonal_cost_gate).
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i) /\
                      js i IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i)
                        (Ixs i) (ds i))
     ==> !i k. i IN Ix /\ k IN Ixs i
               ==> --(&(tr_tensor_diagonal_grammar_params_L p)) *
                 &(tr_tensor_diagonal_grammar_patch_bits w) <=
                   tr_tensor_diagonal_grammar_cut_deck_alt_e
                     (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A i) (ds i k) (js i k)) /\
                   4 * tr_tensor_diagonal_grammar_params_a p *
                   tr_tensor_diagonal_grammar_cut_deck_alt_mass
                     (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A i) (ds i k) (js i k))
                     (tr_tensor_diagonal_grammar_params_q p) <=
                   tr_tensor_diagonal_grammar_params_allowance p (b i) (L i) (ds i k) w
                     (tr_tensor_diagonal_grammar_cut_deck_alt_e
                        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A i)
                          (ds i k) (js i k))) /\
                   tr_tensor_diagonal_grammar_cut_deck_catalog_charge (A i) (ds i k) (js i k) =
                   tr_tensor_diagonal_grammar_params_tariff p w G
                     (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit
                       (L i)) (ds i k))
                     (tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (L i))
                        (tr_tensor_diagonal_grammar_params_q p) (ds i k))
                     (tr_tensor_diagonal_grammar_cut_deck_alt_e
                        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A i) (ds i k) (js i k)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_correct;
    tr_tensor_diagonal_grammar_cut_deck_exhibit;
    tr_tensor_diagonal_grammar_cut_deck_catalog_choices; IN_CARTESIAN_PRODUCT;
    tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM;
    tr_tensor_diagonal_grammar_params_alt_bounds]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c (Ixs:I->num->bool) ds wirs js u w Z n (G:(D)tr_tensor_diagonal_cost_gate).
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                      tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i) /\
                      js i IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i) (Ixs i) (ds i) /\
                      u i = tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i) (js i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> FINITE (tr_tensor_diagonal_sigma Ix Ixs) /\
         tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c =
         (\d. isum (tr_tensor_diagonal_sigma Ix Ixs)
                (\s. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s))) (ds (FST s) (SND s)) d)) /\
         tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i))
           (tr_tensor_diagonal_grammar_params_q p) c =
         nsum (tr_tensor_diagonal_sigma Ix Ixs)
           (\s. tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s)))
                  (tr_tensor_diagonal_grammar_params_q p) (ds (FST s) (SND s))) /\
         tr_tensor_diagonal_grammar_bill Ix
           (\i. tr_tensor_diagonal_deck_knit
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                     (L i) (A i))) u =
         (\d. isum (tr_tensor_diagonal_sigma Ix Ixs)
                (\s. tr_tensor_diagonal_grammar_params_tariff p w G
                       (tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s))) (ds (FST s) (SND s)))
                       (tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit (L (FST s)))
                          (tr_tensor_diagonal_grammar_params_q p) (ds (FST s) (SND s)))
                       (tr_tensor_diagonal_grammar_cut_deck_alt_e
                          (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A (FST s)) (ds (FST s) (SND s)) (js (FST s) (SND s))))
                       d)) /\
         tr_tensor_diagonal_grammar_volume Ix
           (\i. tr_tensor_diagonal_deck_knit
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                     (L i) (A i))) (tr_tensor_diagonal_grammar_params_q p) u =
         nsum (tr_tensor_diagonal_sigma Ix Ixs)
           (\s. tr_tensor_diagonal_grammar_cut_deck_alt_mass
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A (FST s)) (ds (FST s) (SND s)) (js (FST s) (SND s)))
                  (tr_tensor_diagonal_grammar_params_q p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT_OLD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICE_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN Ix
        ==> tr_tensor_diagonal_knit_mass
              (tr_tensor_diagonal_deck_knit
                 (tr_tensor_diagonal_grammar_cut_deck_catalog_output ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                    ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)
                    ((A:I->field4_catalog) i)))
              (tr_tensor_diagonal_grammar_params_q p)
              (tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) ((Ixs:I->num->bool) i)
                 ((ds:I->num->R->num) i) ((js:I->num->num) i)) =
            nsum (Ixs i)
              (\k. tr_tensor_diagonal_grammar_cut_deck_alt_mass
                     (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A i) (ds i k) (js i k))
                     (tr_tensor_diagonal_grammar_params_q p)) /\
            tr_tensor_diagonal_knit_cost
              (tr_tensor_diagonal_deck_knit
                 (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (A i)))
              (tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i) (js i)) =
            (\e. isum (Ixs i) (\k. tr_tensor_diagonal_grammar_cut_deck_catalog_charge (A i) (ds i k) (js i k) e))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_ACCOUNTS;
     tr_tensor_diagonal_grammar_params_correct;
                IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_grammar_volume; FUN_EQ_THM;
    TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ISUM_SIGMA; TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA] THEN
  ASM_SMT_TAC[ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBITS = prove
 (`!(Ix:I->bool) b rate cap (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) x c.
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) rate cap (L i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> ?(Ixs:I->num->bool) (ds:I->num->R->num) (wirs:I->num#num->num#num).
           !i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) cap (L i) (c i) (Ixs i) (ds i) (wirs i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICES = prove
 (`!(Ix:I->bool) b rate cap (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) x c (Ixs:I->num->bool) ds wirs u.
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) rate cap (L i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog (b i) cap (L i) (A i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) cap (L i) (c i) (Ixs i) (ds i) (wirs i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     u IN cartesian_product Ix
            (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                             (tr_tensor_diagonal_deck_knit
                                (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) cap (L i) (A i))) (x i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i})
     ==> ?js. !i. i IN Ix
                  ==> js i IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i) (Ixs i) (ds i) /\
                      u i = tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i) (js i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(b:I->num) i`; `rate:num`; `cap:num`;
                 `(L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i`;
                 `(A:I->(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) i`;
                   `(x:I->num->bool) i`;
                 `(c:I->R->num) i`; `(Ixs:I->num->bool) i`; `(ds:I->num->R->num) i`;
                 `(wirs:I->num#num->num#num) i`]
                   TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV) THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; BIJ; SURJ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DECOMP = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c w Z n (G:(D)tr_tensor_diagonal_cost_gate) u.
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     u IN cartesian_product Ix
            (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                             (tr_tensor_diagonal_deck_knit
                                (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                   (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) (x i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i})
     ==> ?(Ixs:I->num->bool) ds wirs js.
           !i. i IN Ix
               ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                     (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                   tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i) /\
                   tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                     (Ixs i) (ds i) (wirs i) /\
                   js i IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i) (Ixs i) (ds i) /\
                   u i = tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i) (js i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL [`Ix:I->bool`; `b:I->num`; `tr_tensor_diagonal_grammar_params_rate p`;
    `tr_tensor_diagonal_grammar_params_K p`]
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBITS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ixs:I->num->bool` (X_CHOOSE_THEN `ds:I->num->R->num`
    (X_CHOOSE_THEN `wirs:I->num#num->num#num` ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL(ISPECL [`Ix:I->bool`; `b:I->num`; `tr_tensor_diagonal_grammar_params_rate p`;
    `tr_tensor_diagonal_grammar_params_K p`;
                 `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`; `A:I->field4_catalog`]
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICES)) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_correct]);;

let gstep_has c tm = can (find_term (fun u -> try fst(dest_const u) = c with Failure _ -> false)) tm;;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DESCEND = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c w Z n N (G:(D)tr_tensor_diagonal_cost_gate) j u.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     u IN cartesian_product Ix
            (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                             (tr_tensor_diagonal_deck_knit
                                (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                   (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) (x i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i}) /\
     tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_grammar_params_gate p w N G) j
       (tr_tensor_diagonal_grammar_bill Ix
          (\i. tr_tensor_diagonal_deck_knit
                 (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                    (L i) (A i))) u)
     ==> tr_tensor_diagonal_cost_gate_accept G j
           (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c) /\
         tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i))
           (tr_tensor_diagonal_grammar_params_q p) c <= N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ixs:I->num->bool` (X_CHOOSE_THEN `ds:I->num->R->num`
    (X_CHOOSE_THEN `wirs:I->num#num->num#num` (X_CHOOSE_TAC `js:I->num->num`)))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (gstep_has "tr_tensor_diagonal_cost_gate_accept" o concl)) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CARD_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> CARD (tr_tensor_diagonal_sigma Ix Vs) = nsum Ix (\i. CARD (Vs i))`,
  ASM_SMT_TAC[CARD_EQ_NSUM; TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA;
    TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA; NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BOUNDS = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c w Z n N (G:(D)tr_tensor_diagonal_cost_gate) j u.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\ FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     u IN cartesian_product Ix
            (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                             (tr_tensor_diagonal_deck_knit
                                (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                   (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) (x i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i}) /\
     0 < w /\
     4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p * nsum Ix b <= N /\
     tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_grammar_params_gate p w N G) j
       (tr_tensor_diagonal_grammar_bill Ix
          (\i. tr_tensor_diagonal_deck_knit
                 (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                    (L i) (A i))) u)
     ==> tr_tensor_diagonal_grammar_params_a p *
         tr_tensor_diagonal_grammar_volume Ix
           (\i. tr_tensor_diagonal_deck_knit
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                     (L i) (A i)))
           (tr_tensor_diagonal_grammar_params_q p) u <= N /\
         --(&(tr_tensor_diagonal_grammar_params_depth p w N)) <=
         tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_grammar_params_gate p w N G) j
           (tr_tensor_diagonal_grammar_bill Ix
              (\i. tr_tensor_diagonal_deck_knit
                     (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                        (L i) (A i))) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ixs:I->num->bool` (X_CHOOSE_THEN `ds:I->num->R->num`
    (X_CHOOSE_THEN `wirs:I->num#num->num#num` (X_CHOOSE_TAC `js:I->num->num`)))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (gstep_has "tr_tensor_diagonal_cost_gate_accept" o concl)) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ACCEPT_SUM;
    TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_EXPONENT_SUM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBIT_SIZES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICE_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i)) <= N` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_SIZE_LE_VOLUME; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_SHRINK THEN
  MAP_EVERY EXISTS_TAC
   [`\s:I#num. tr_tensor_diagonal_knit_mass
       (tr_tensor_diagonal_grammar_cut_deck_knit
         ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)))
       (tr_tensor_diagonal_grammar_params_q p) ((ds:I->num->R->num) (FST s) (SND s))`;
    `\s:I#num. tr_tensor_diagonal_grammar_cut_deck_desc_k ((b:I->num) (FST s))
      (tr_tensor_diagonal_grammar_params_K p)
       ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)) ((ds:I->num->R->num)
         (FST s) (SND s))`;
    `\s:I#num. tr_tensor_diagonal_knit_terms
       (tr_tensor_diagonal_grammar_cut_deck_knit
         ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)))
       ((ds:I->num->R->num) (FST s) (SND s))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CARD_SIGMA] THEN
    TRANS_TAC LE_TRANS `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA; GSYM NSUM_LMUL] THEN
    TRANS_TAC LE_TRANS `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[NSUM_LMUL];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_NSUM_SIGMA];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
                 GSYM tr_tensor_diagonal_grammar_params_allowance]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CANCEL = prove
 (`!a v N N'. 0 < a /\ a * v <= N /\ N <= a * N' ==> v <= N'`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `a * v <= a * N'` MP_TAC THENL
   [ASM_MESON_TAC[LE_TRANS]; ASM_SIMP_TAC[LE_MULT_LCANCEL; ARITH_RULE `0 < a ==> ~(a = 0)`]]);;

let gstep_fresh_tyvars th =
  let tvs = itlist (union o type_vars_in_term) (concl th :: hyp th) [] in
  INST_TYPE (map (fun v -> (mk_vartype("_gs" ^ dest_vartype v), v)) tvs) th;;

(* What a correct catalog gives for every index of a bundle of cut decks.    *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CORRECT_DECKS = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    w Z n (G:(D)tr_tensor_diagonal_cost_gate).
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i))
     ==> !i. i IN Ix
             ==> tr_tensor_diagonal_grammar_cut_deck_catalog (b i)
               (tr_tensor_diagonal_grammar_params_K p)
                   (L i) (A i) /\
                 tr_tensor_diagonal_grammar_ready (tr_tensor_diagonal_cost_gate_D G)
                   (tr_tensor_diagonal_grammar_params_K p) (L i) w Z n /\
                 tr_tensor_diagonal_deck (b i) (tr_tensor_diagonal_grammar_cut_deck_deck (L i)) /\
                 tr_tensor_diagonal_deck (b i)
                   (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                      (tr_tensor_diagonal_grammar_params_K p) (L i) (A i)) /\
                 tr_tensor_diagonal_knit_proj
                   (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
                      (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                         (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))))
                   (tr_tensor_diagonal_deck_knit
                      (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                         (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) FST`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GEXP_CORRECT_FACTS; TR_TENSOR_DIAGONAL_GREP_CUT_KNIT;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT; TR_TENSOR_DIAGONAL_DECK_PROJ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUDGETED = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x w Z n N N' S (G:(D)tr_tensor_diagonal_cost_gate) j.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\ FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     0 < w /\
     4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p * nsum Ix b <= N /\
     N <= tr_tensor_diagonal_grammar_params_a p * N' /\ tr_tensor_diagonal_grammar_params_depth p w N <= S
     ==> tr_tensor_diagonal_grammar_budgeted Ix
           (\i. tr_tensor_diagonal_deck_full
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                     (L i) (A i)))
           (tr_tensor_diagonal_grammar_params_gate p w N G) x j (tr_tensor_diagonal_grammar_params_q p) N'
           (\e. --(&S) <= e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted] THEN
  X_GEN_TAC `cc:I->((((R->num)#num)#num)#T)->num` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CORRECT_DECKS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `u = RESTRICTION (Ix:I->bool) (\i. tr_tensor_diagonal_knit_proj_cfg FST
                   ((cc:I->((((R->num)#num)#num)#T)->num) i))` THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_grammar_volume (Ix:I->bool)
      (\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
             (tr_tensor_diagonal_grammar_cut_deck_catalog_output ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)
                ((A:I->field4_catalog) i))))
      (tr_tensor_diagonal_grammar_params_q p) cc =
    tr_tensor_diagonal_grammar_volume Ix
      (\i. tr_tensor_diagonal_deck_knit
             (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (A i)))
      (tr_tensor_diagonal_grammar_params_q p) u /\
    tr_tensor_diagonal_grammar_bill Ix
      (\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_deck_full
             (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))))
      cc =
    tr_tensor_diagonal_grammar_bill Ix
      (\i. tr_tensor_diagonal_deck_knit
             (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (A i)))
      u`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_RESTRICT; TR_TENSOR_DIAGONAL_GRAMMAR_BILL_RESTRICT] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_VOLUME_PROJ;
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_BILL_PROJ] THEN
    EXISTS_TAC `x:I->num->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = RESTRICTION (Ix:I->bool)
                    (\i. tr_tensor_diagonal_grammar_cut_deck_catalog_back
                           ((A:I->field4_catalog) i)
                           ((u:I->((R->num)#num)#num->num) i))` THEN
  SUBGOAL_THEN
   `u IN cartesian_product (Ix:I->bool)
      (\i. tr_tensor_diagonal_knit_cfg
             (tr_tensor_diagonal_deck_knit
                (tr_tensor_diagonal_grammar_cut_deck_catalog_output ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                   ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)
                   ((A:I->field4_catalog) i)))
             ((x:I->num->bool) i))`
  (LABEL_TAC "u") THENL
   [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GPROJ_CFG_MAP;
     IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT;
        TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BACK_CFG; IN_CARTESIAN_PRODUCT];
      USE_THEN "u" MP_TAC THEN EXPAND_TAC "c" THEN
      SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RESTRICTION]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CANCEL; tr_tensor_diagonal_grammar_params]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL = prove
 (`!a u. 0 < u ==> a <= u * a /\ a <= a * u`,
  REPEAT STRIP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = 1 * a`];
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`]] THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CUT_DECK_DECK = prove
 (`!b rate cap (L:cut_deck).
     tr_tensor_diagonal_grammar_cut_deck b rate cap L ==> tr_tensor_diagonal_deck b (tr_tensor_diagonal_grammar_cut_deck_deck L)`,
  SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_WEIGHT_OLD = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) x c (Ixs:I->num->bool) ds wirs w Z n
    (Dx:D->bool).
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                      tr_tensor_diagonal_grammar_ready Dx (tr_tensor_diagonal_grammar_params_K p) (L i) w Z n /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> iproduct Ix (\i. tr_tensor_diagonal_deck_weight (tr_tensor_diagonal_grammar_cut_deck_deck (L i)) (x i) (c i)) =
         isum (cartesian_product Ix
                 (\i. tr_tensor_diagonal_grammar_cut_deck_exhibit_data (b i) (tr_tensor_diagonal_grammar_params_K p) (L i)
                        (Ixs i) (ds i) (wirs i) (tr_tensor_diagonal_grammar_params_bits p w)))
           (\y. iproduct (tr_tensor_diagonal_sigma Ix Ixs)
                  (\s. tr_tensor_diagonal_grammar_cut_deck_desc_value (b (FST s)) (tr_tensor_diagonal_grammar_params_K p)
                         (L (FST s)) (ds (FST s) (SND s)) (tr_tensor_diagonal_window_boundary_get (y (FST s)) (SND s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE ((Ixs:I->num->bool) i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `iproduct (Ix:I->bool)
      (\i. isum (tr_tensor_diagonal_grammar_cut_deck_exhibit_data ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                  ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i) ((Ixs:I->num->bool) i) ((ds:I->num->R->num) i)
                  ((wirs:I->num#num->num#num) i) (tr_tensor_diagonal_grammar_params_bits p w))
             (\y. iproduct (Ixs i) (\k. tr_tensor_diagonal_grammar_cut_deck_desc_value (b i) (tr_tensor_diagonal_grammar_params_K p)
                                         (L i) (ds i k) (tr_tensor_diagonal_window_boundary_get y k))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IPRODUCT_EQ; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_WEIGHT;
      IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD;
      TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_SIGMA]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_WEIGHT_NEW = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c (Ixs:I->num->bool) ds wirs js w Z n (G:(D)tr_tensor_diagonal_cost_gate).
     FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i) /\
                      tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) (tr_tensor_diagonal_grammar_params_K p) (L i) (c i)
                        (Ixs i) (ds i) (wirs i) /\
                      js i IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i) (Ixs i) (ds i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> iproduct Ix (\i. tr_tensor_diagonal_deck_weight
                            (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                               (L i) (A i)) (x i)
                            (tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i) (js i))) =
         isum (cartesian_product Ix
                 (\i. tr_tensor_diagonal_grammar_cut_deck_exhibit_data (b i) (tr_tensor_diagonal_grammar_params_K p) (L i)
                        (Ixs i) (ds i) (wirs i) (tr_tensor_diagonal_grammar_params_bits p w)))
           (\y. iproduct (tr_tensor_diagonal_sigma Ix Ixs)
                  (\s. tr_tensor_diagonal_grammar_cut_deck_alt_value (b (FST s)) (tr_tensor_diagonal_grammar_params_K p)
                         (L (FST s)) (ds (FST s) (SND s))
                         (tr_tensor_diagonal_grammar_cut_deck_catalog_alt (A (FST s)) (ds (FST s) (SND s)) (js (FST s) (SND s)))
                         (tr_tensor_diagonal_window_boundary_get (y (FST s)) (SND s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE ((Ixs:I->num->bool) i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `iproduct (Ix:I->bool)
      (\i. isum (tr_tensor_diagonal_grammar_cut_deck_exhibit_data ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                  ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i) ((Ixs:I->num->bool) i) ((ds:I->num->R->num) i)
                  ((wirs:I->num#num->num#num) i) (tr_tensor_diagonal_grammar_params_bits p w))
             (\y. iproduct (Ixs i) (\k. tr_tensor_diagonal_grammar_cut_deck_alt_value (b i) (tr_tensor_diagonal_grammar_params_K p)
                                         (L i) (ds i k)
                                         (tr_tensor_diagonal_grammar_cut_deck_catalog_alt
                                            ((A:I->field4_catalog) i)
                                            (ds i k) ((js:I->num->num) i k))
                                         (tr_tensor_diagonal_window_boundary_get y k))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_WEIGHT THEN
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_correct;
      tr_tensor_diagonal_grammar_params_alt_bounds; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GSOCK_IPRODUCT_ISUM;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD;
      TR_TENSOR_DIAGONAL_GZIP_IPRODUCT_SIGMA]);;

(* A choice of alternatives for all parts of a bundle, sliced at one index.  *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICES_SLICE = prove
 (`!(Ix:I->bool) (A:I->(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) (Ixs:I->num->bool)
    (ds:I->num->R->num) z i.
     z IN cartesian_product (tr_tensor_diagonal_sigma Ix Ixs)
            (\s. tr_tensor_diagonal_grammar_cut_deck_catalog_J (A (FST s)) (ds (FST s) (SND s))) /\
     i IN Ix
     ==> RESTRICTION (Ixs i) (\k. z (i,k)) IN
         tr_tensor_diagonal_grammar_cut_deck_catalog_choices (A i) (Ixs i) (ds i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_choices; RESTRICTION_IN_CARTESIAN_PRODUCT;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]);;

(* Bijections f i on the slices of a sum of index sets give a bijection of   *)
(* the products.                                                             *)

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BIJ_SIGMA = prove
 (`!(Ix:I->bool) (Ixs:I->K->bool) (J:I#K->N->bool) (f:I->(K->N)->V) (Vs:I->V->bool).
     (!i. i IN Ix ==> BIJ (f i) (cartesian_product (Ixs i) (\k. J (i,k))) (Vs i))
     ==> BIJ (\z. RESTRICTION Ix (\i. f i (RESTRICTION (Ixs i) (\k. z (i,k)))))
             (cartesian_product (tr_tensor_diagonal_sigma Ix Ixs) J) (cartesian_product Ix Vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z i. z IN cartesian_product (tr_tensor_diagonal_sigma (Ix:I->bool) (Ixs:I->K->bool))
     (J:I#K->N->bool) /\
          i IN Ix
          ==> RESTRICTION (Ixs i) (\k. z (i,k)) IN cartesian_product (Ixs i) (\k. J (i,k))`
  ASSUME_TAC THENL
   [SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
     TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA; BIJ; INJ;
      RESTRICTION_EXTENSION];
    X_GEN_TAC `u:I->V` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?y. !i. i IN Ix ==> y i IN cartesian_product ((Ixs:I->K->bool) i) (\k.
       (J:I#K->N->bool) (i,k)) /\
                          (f:I->(K->N)->V) i (y i) = u i`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      ASM_SMT_TAC[BIJ; SURJ; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (tr_tensor_diagonal_sigma (Ix:I->bool) (Ixs:I->K->bool))
                  (\s. (y:I->K->N) (FST s) (SND s))` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_UNIQUE; FORALL_PAIR_THM;
                 TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION ((Ixs:I->K->bool) i)
        (\k. RESTRICTION (tr_tensor_diagonal_sigma (Ix:I->bool) Ixs) (\s. (y:I->K->N) (FST s)
          (SND s)) (i,k)) =
      y i`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[RESTRICTION_UNIQUE; RESTRICTION; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_PHI_BIJ = prove
 (`!(Ix:I->bool) b rate cap (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) x c (Ixs:I->num->bool) ds wirs.
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) rate cap (L i) /\
                      tr_tensor_diagonal_grammar_cut_deck_catalog (b i) cap (L i) (A i) /\
                      tr_tensor_diagonal_grammar_cut_deck_exhibit (b i) cap (L i) (c i) (Ixs i) (ds i) (wirs i)) /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i))
     ==> BIJ (\z. RESTRICTION Ix (\i. tr_tensor_diagonal_grammar_cut_deck_catalog_expand (A i) (Ixs i) (ds i)
                                        (RESTRICTION (Ixs i) (\k. z (i,k)))))
             (cartesian_product (tr_tensor_diagonal_sigma Ix Ixs)
                (\s. tr_tensor_diagonal_grammar_cut_deck_catalog_J (A (FST s)) (ds (FST s) (SND s))))
             (cartesian_product Ix
                (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                                 (tr_tensor_diagonal_deck_knit
                                    (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) cap (L i) (A i))) (x i) /\
                          tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BIJ_SIGMA THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_grammar_cut_deck_catalog_choices; ETA_AX] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV THEN
  MAP_EVERY EXISTS_TAC [`rate:num`;
    `(wirs:I->num#num->num#num) i`] THEN ASM_SMT_TAC[IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_NPRODUCT_EXP = prove
 (`!(s:A->bool) a f. FINITE s ==> nproduct s (\i. a EXP f i) = a EXP nsum s f`,
  SIMP_TAC[EXP_NSUM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_FIBER = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x c w Z n N S (G:(D)tr_tensor_diagonal_cost_gate) j.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\ FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     0 < w /\ tr_tensor_diagonal_grammar_gate_ok G S /\
     c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L i)) (x i)) /\
     tr_tensor_diagonal_cost_gate_accept G j (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c) /\
     tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i))
       (tr_tensor_diagonal_grammar_params_q p) c <= N
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (4 * tr_tensor_diagonal_grammar_patch_bits w * N))
           (tr_tensor_diagonal_cost_gate_coeff G j
              (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c) *
            real_of_int (iproduct Ix (\i. tr_tensor_diagonal_deck_weight (tr_tensor_diagonal_grammar_cut_deck_deck (L i))
                                            (x i) (c i))))
           (sum (cartesian_product Ix
                   (\i. {v | v IN tr_tensor_diagonal_knit_cfg
                                    (tr_tensor_diagonal_deck_knit
                                       (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                          (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) (x i) /\
                             tr_tensor_diagonal_grammar_cut_deck_catalog_back (A i) v = c i}))
              (\u. tr_tensor_diagonal_cost_gate_coeff (tr_tensor_diagonal_grammar_params_gate p w N G) j
                     (tr_tensor_diagonal_grammar_bill Ix
                        (\i. tr_tensor_diagonal_deck_knit
                               (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                  (tr_tensor_diagonal_grammar_params_K p) (L i) (A i))) u) *
                   real_of_int (iproduct Ix (\i. tr_tensor_diagonal_deck_weight
                                                   (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i)
                                                      (tr_tensor_diagonal_grammar_params_K p) (L i) (A i)) (x i) (u i)))))`,
  (REPEAT GEN_TAC) THEN
  (STRIP_TAC) THEN
  (MP_TAC(SPEC_ALL(ISPECL [`Ix:I->bool`; `b:I->num`; `tr_tensor_diagonal_grammar_params_rate p`;
                         `tr_tensor_diagonal_grammar_params_K p`]
                           TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBITS))) THEN
  (ASM_REWRITE_TAC[]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `Ixs:I->num->bool` (X_CHOOSE_THEN `ds:I->num->R->num`
    (X_CHOOSE_THEN `wirs:I->num#num->num#num` (LABEL_TAC "ex"))))) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CORRECT_DECKS) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT_OLD) THEN ASM_SIMP_TAC[] THEN
   DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)) THEN
  (MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `Ix:I->bool`; `b:I->num`;
                 `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`; `x:I->num->bool`; `c:I->R->num`;
                 `Ixs:I->num->bool`; `ds:I->num->R->num`; `wirs:I->num#num->num#num`; `w:num`; `Z:num`; `n:num`;
                 `tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate)`]
         TR_TENSOR_DIAGONAL_GRAMMAR_STEP_WEIGHT_OLD)) THEN
  (ASM_SIMP_TAC[]) THEN
  (DISCH_THEN SUBST1_TAC) THEN
  (MP_TAC(SPEC_ALL(ISPECL [`Ix:I->bool`; `b:I->num`; `tr_tensor_diagonal_grammar_params_rate p`;
    `tr_tensor_diagonal_grammar_params_K p`;
                 `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`; `A:I->field4_catalog`]
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_PHI_BIJ))) THEN
  (ASM_SIMP_TAC[]) THEN
  (DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_GPROJ_SUM_BIJ th])) THEN
  (MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `w:num`; `N:num`; `S:num`; `G:(D)tr_tensor_diagonal_cost_gate`; `j:int`;
                 `tr_tensor_diagonal_sigma (Ix:I->bool) (Ixs:I->num->bool)`;
                 `cartesian_product (Ix:I->bool)
                    (\i. tr_tensor_diagonal_grammar_cut_deck_exhibit_data ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                           ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i) ((Ixs:I->num->bool) i)
                           ((ds:I->num->R->num) i) ((wirs:I->num#num->num#num) i) (tr_tensor_diagonal_grammar_params_bits p w))`;
                 `\s:I#num. tr_tensor_diagonal_grammar_cut_deck_catalog_J
                      ((A:I->field4_catalog) (FST s))
                      ((ds:I->num->R->num) (FST s) (SND s))`;
                 `\s:I#num. tr_tensor_diagonal_knit_cost
                      (tr_tensor_diagonal_grammar_cut_deck_knit ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)))
                      ((ds:I->num->R->num) (FST s) (SND s))`;
                 `\s:I#num. tr_tensor_diagonal_knit_mass
                      (tr_tensor_diagonal_grammar_cut_deck_knit ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)))
                      (tr_tensor_diagonal_grammar_params_q p) ((ds:I->num->R->num) (FST s) (SND s))`;
                 `\(s:I#num) (z:num). tr_tensor_diagonal_grammar_cut_deck_alt_e
                      (tr_tensor_diagonal_grammar_cut_deck_catalog_alt
                         ((A:I->field4_catalog) (FST s))
                         ((ds:I->num->R->num) (FST s) (SND s)) z)`;
                 `\(y:I->num#num->num#num) (s:I#num).
                      tr_tensor_diagonal_grammar_cut_deck_desc_value ((b:I->num) (FST s)) (tr_tensor_diagonal_grammar_params_K p)
                        ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)) ((ds:I->num->R->num) (FST s) (SND s))
                        (tr_tensor_diagonal_window_boundary_get (y (FST s)) (SND s))`;
                 `\(y:I->num#num->num#num) (s:I#num) (z:num).
                      tr_tensor_diagonal_grammar_cut_deck_alt_value ((b:I->num) (FST s)) (tr_tensor_diagonal_grammar_params_K p)
                        ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) (FST s)) ((ds:I->num->R->num) (FST s) (SND s))
                        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt
                           ((A:I->field4_catalog) (FST s))
                           (ds (FST s) (SND s)) z)
                        (tr_tensor_diagonal_window_boundary_get (y (FST s)) (SND s))`]
         (gstep_fresh_tyvars TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_JOINT_VALUE))) THEN
  (REWRITE_TAC[]) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_EXHIBIT_SIZES) THEN
   ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC]) THEN
  (SUBGOAL_THEN `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i)) <= N` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_SIZE_LE_VOLUME; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS];
    ALL_TAC]) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN REPEAT CONJ_TAC THENL
    [(MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD]);
     (REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_J; FINITE_NUMSEG_LT]);
     (ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CARD_SIGMA] THEN
  TRANS_TAC LE_TRANS `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]);
     (ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_CARD_CP; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD] THEN
  TRANS_TAC LE_TRANS
   `nproduct (Ix:I->bool)
      (\i. 2 EXP (2 * tr_tensor_diagonal_grammar_params_bits p w *
                  nsum ((Ixs:I->num->bool) i)
                    (tr_tensor_diagonal_grammar_cut_deck_arity ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                       ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i) ((ds:I->num->R->num) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NPRODUCT_LE THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_NPRODUCT_EXP; LE_EXP; ARITH_EQ; NSUM_LMUL;
                 TR_TENSOR_DIAGONAL_GREP_ARITY_EQ; LE_MULT_LCANCEL] THEN
    REPEAT DISJ2_TAC THEN
    TRANS_TAC LE_TRANS `nsum (Ix:I->bool) (\i. tr_tensor_diagonal_mcard ((c:I->R->num) i))` THEN
      ASM_SMT_TAC[NSUM_LE;
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_RATE_POS]]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_COUNT]);
     (ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_OLD]);
     (REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_FACTOR_ALT]);
     (MAP_EVERY X_GEN_TAC [`y:I->num#num->num#num`; `i:I`; `k:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o
        check (gstep_has "tr_tensor_diagonal_grammar_params_correct" o concl)) THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params_correct])];
   (MATCH_MP_TAC(TAUT `(b <=> a) ==> a ==> b`) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:I#num->num` THEN DISCH_TAC THEN REWRITE_TAC[]) THEN
  (MP_TAC(SPEC_ALL(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `Ix:I->bool`; `b:I->num`;
                 `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`; `A:I->field4_catalog`;
                 `x:I->num->bool`; `c:I->R->num`; `Ixs:I->num->bool`; `ds:I->num->R->num`;
                 `wirs:I->num#num->num#num`; `\i:I. RESTRICTION ((Ixs:I->num->bool) i) (\k. (z:I#num->num) (i,k))`;
                 `RESTRICTION (Ix:I->bool) (\i. tr_tensor_diagonal_grammar_cut_deck_catalog_expand
                    ((A:I->field4_catalog) i)
                    ((Ixs:I->num->bool) i) ((ds:I->num->R->num) i) (RESTRICTION (Ixs i) (\k.
                      (z:I#num->num) (i,k))))`]
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_ACCOUNT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICES_SLICE]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[]) THEN
  (MP_TAC(SPEC_ALL(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `Ix:I->bool`; `b:I->num`;
                 `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`; `A:I->field4_catalog`;
                 `x:I->num->bool`; `c:I->R->num`; `Ixs:I->num->bool`; `ds:I->num->R->num`;
                 `wirs:I->num#num->num#num`;
                   `\i:I. RESTRICTION ((Ixs:I->num->bool) i) (\k. (z:I#num->num) (i,k))`]
      TR_TENSOR_DIAGONAL_GRAMMAR_STEP_WEIGHT_NEW)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CHOICES_SLICE]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION]) THEN
  (BINOP_TAC THENL
   [AP_TERM_TAC THEN ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
    ASM_SMT_TAC[ISUM_EQ; IPRODUCT_EQ; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA]])]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_NEAR = prove
 (`!p (Ix:I->bool) b (L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck)
    (A:I->field4_catalog)
    x w Z n N S (G:(D)tr_tensor_diagonal_cost_gate) j (P:int->bool).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_cost_gate G /\ FINITE Ix /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck (b i) (tr_tensor_diagonal_grammar_params_rate p)
                        (tr_tensor_diagonal_grammar_params_K p) (L i)) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_grammar_params_correct p (b i) (L i) w Z n G (A i)) /\
     0 < w /\ nsum Ix b <= N /\ tr_tensor_diagonal_grammar_gate_ok G S /\
     tr_tensor_diagonal_grammar_budgeted Ix
       (\i. tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_deck (L i))) G x j
       (tr_tensor_diagonal_grammar_params_q p) N P
     ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (2 * N))
           (tr_tensor_diagonal_bundle_value Ix
              (\i. tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_deck (L i))) G x j)
           (tr_tensor_diagonal_bundle_value Ix
              (\i. tr_tensor_diagonal_deck_full
                     (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b i) (tr_tensor_diagonal_grammar_params_K p)
                        (L i) (A i)))
              (tr_tensor_diagonal_grammar_params_gate p w N G) x j)`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CORRECT_DECKS) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dk")]) THEN
  (MP_TAC(ISPECL [`Ix:I->bool`; `b:I->num`;
                 `\i. tr_tensor_diagonal_grammar_cut_deck_deck ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)`;
                 `G:(D)tr_tensor_diagonal_cost_gate`; `x:I->num->bool`; `j:int`]
         (gstep_fresh_tyvars TR_TENSOR_DIAGONAL_DECK_BUNDLE_EQ)) THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `b:I->num`;
                 `\i. tr_tensor_diagonal_grammar_cut_deck_catalog_output ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                        ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)
                        ((A:I->field4_catalog) i)`;
                 `tr_tensor_diagonal_grammar_params_gate p w N (G:(D)tr_tensor_diagonal_cost_gate)`; `x:I->num->bool`; `j:int`]
         (gstep_fresh_tyvars TR_TENSOR_DIAGONAL_DECK_BUNDLE_EQ)) THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC) THEN
  (fun (asl,w) -> let hh = rand(rand w) in MP_TAC(ISPECL [`Ix:I->bool`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_deck
                        ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i))) ((x:I->num->bool) i)`;
                 `\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit
                        (tr_tensor_diagonal_grammar_cut_deck_catalog_output ((b:I->num) i) (tr_tensor_diagonal_grammar_params_K p)
                           ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)
                           ((A:I->field4_catalog) i)))
                        ((x:I->num->bool) i)`;
                 `\i:I. tr_tensor_diagonal_grammar_cut_deck_catalog_back
                          ((A:I->field4_catalog) i)`; hh]
         (gstep_fresh_tyvars TR_TENSOR_DIAGONAL_GRAMMAR_SUM_PI_FIBER)) (asl,w)) THEN
  (REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE; tr_tensor_diagonal_deck;
      tr_tensor_diagonal_grammar_cut_deck_knit;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BACK_CFG];
    DISCH_THEN SUBST1_TAC]) THEN
  (ABBREV_TAC `B = {c | c IN cartesian_product (Ix:I->bool)
                     (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_deck
                            ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i))) ((x:I->num->bool) i)) /\
                   tr_tensor_diagonal_cost_gate_accept (G:(D)tr_tensor_diagonal_cost_gate) j
                     (tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i)) c) /\
                   tr_tensor_diagonal_grammar_volume Ix (\i. tr_tensor_diagonal_grammar_cut_deck_knit (L i))
                     (tr_tensor_diagonal_grammar_params_q p) c <= N}`) THEN
  (SUBGOAL_THEN `FINITE (cartesian_product (Ix:I->bool)
                     (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_deck
                            ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i))) ((x:I->num->bool) i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE;
      tr_tensor_diagonal_deck];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(B:(I->R->num)->bool) SUBSET cartesian_product (Ix:I->bool)
                     (\i. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_deck
                            ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i))) ((x:I->num->bool) i))`
  ASSUME_TAC THENL [EXPAND_TAC "B" THEN SET_TAC[]; ALL_TAC]) THEN
  (fun (asl,w) ->
   let a = lhand w and bb = rand w in
   let f = rand a and g = rand bb and cp = lhand a in
   let bv = `B:(I->R->num)->bool` in
   let eq1 = mk_eq(a, list_mk_icomb "sum" [bv; f]) and eq2 = mk_eq(bb, list_mk_icomb "sum" [bv; g]) in
   SUBGOAL_THEN (mk_conj(eq1,eq2)) (CONJUNCTS_THEN SUBST1_TAC) (asl,w)) THENL
  [(CONJ_TAC THEN MATCH_MP_TAC SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:I->R->num` THEN EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC) THENL
    [(RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_grammar_cut_deck_knit]) THEN
  REWRITE_TAC[tr_tensor_diagonal_cost_gate_coeff] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN
  ASM_CASES_TAC `iproduct (Ix:I->bool) (\i. tr_tensor_diagonal_deck_weight
                   (tr_tensor_diagonal_grammar_cut_deck_deck ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i))
                   ((x:I->num->bool) i) ((c:I->R->num) i)) = &0` THENL
   [ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `b:I->num`;
                 `\i. tr_tensor_diagonal_grammar_cut_deck_deck ((L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck) i)`;
                 `G:(D)tr_tensor_diagonal_cost_gate`; `x:I->num->bool`; `j:int`; `tr_tensor_diagonal_grammar_params_q p`;
                 `N:num`; `P:int->bool`; `c:I->R->num`]
         (gstep_fresh_tyvars TR_TENSOR_DIAGONAL_GRAMMAR_BUDGETED_ON_DECK)) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_bill] THEN
  ASM_SMT_TAC[]);
     (RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_grammar_cut_deck_knit]) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `u:I->((R->num)#num)#num->num` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_cost_gate_coeff] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DESCEND) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_bill; tr_tensor_diagonal_grammar_cut_deck_knit] THEN
  ASM_SMT_TAC[])];
   (MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_SUM_BUDGET THEN
  MAP_EVERY EXISTS_TAC [`4 * tr_tensor_diagonal_grammar_patch_bits w * N`; `2 * w * N`] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_SUBSET];
    X_GEN_TAC `c:I->R->num` THEN EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_STEP_FIBER) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_knit; tr_tensor_diagonal_grammar_bill];
    MATCH_MP_TAC(INST_TYPE [`:Q`,`:J`; `:Y`,`:S`] TR_TENSOR_DIAGONAL_GRAMMAR_READY_COUNT) THEN
    MAP_EVERY EXISTS_TAC [`Ix:I->bool`; `b:I->num`; `tr_tensor_diagonal_grammar_params_rate p`;
                          `L:I->(D,Q,M,R,Y)tr_tensor_diagonal_grammar_cut_deck`;
                          `tr_tensor_diagonal_cost_gate_D (G:(D)tr_tensor_diagonal_cost_gate)`;
                          `tr_tensor_diagonal_grammar_params_K p`; `Z:num`; `n:num`; `tr_tensor_diagonal_grammar_params_q p`;
                          `x:I->num->bool`] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_grammar_params];
      ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_knit];
      EXPAND_TAC "B" THEN SIMP_TAC[IN_ELIM_THM]];
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_patch_bits; TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL]])]);;

(* ------------------------------------------------------------------------- *)
(* The round schedule.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_area = new_definition
 `tr_tensor_diagonal_grammar_params_area m s r = 12 EXP r * tr_tensor_diagonal_scale_B s m`;;

let tr_tensor_diagonal_grammar_params_width = new_definition
 `tr_tensor_diagonal_grammar_params_width t s r = 4096 EXP r * tr_tensor_diagonal_scale_B s (t + 1)`;;

let tr_tensor_diagonal_grammar_params_cap = new_definition
 `tr_tensor_diagonal_grammar_params_cap p t s r =
    (tr_tensor_diagonal_grammar_params_K p + 2) EXP r * tr_tensor_diagonal_scale_B s (t + 50)`;;

let tr_tensor_diagonal_grammar_params_dim = new_definition
 `tr_tensor_diagonal_grammar_params_dim r = 1 + 4 * r`;;

let tr_tensor_diagonal_grammar_params_terminals = new_definition
 `tr_tensor_diagonal_grammar_params_terminals z s = tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z`;;

let tr_tensor_diagonal_grammar_params_quota = new_definition
 `tr_tensor_diagonal_grammar_params_quota p z s r =
    tr_tensor_diagonal_grammar_params_a p EXP (tr_tensor_diagonal_scale_T s - r) *
    (tr_tensor_diagonal_grammar_params_terminals z s * tr_tensor_diagonal_scale_B s 1)`;;

(* The fixed-scale conditions.                                               *)

let tr_tensor_diagonal_grammar_params_plan = new_definition
 `tr_tensor_diagonal_grammar_params_plan p m z t s e <=>
    tr_tensor_diagonal_grammar_params_a p = 2 EXP (m + 1) /\
    4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p <= tr_tensor_diagonal_scale_B s 1 /\
    tr_tensor_diagonal_scale_B s m * 2 EXP (tr_tensor_diagonal_scale_B s t) <= 2 EXP (tr_tensor_diagonal_scale_B s (t + 1)) /\
    12 * tr_tensor_diagonal_grammar_params_K p <= tr_tensor_diagonal_scale_B s (t + 1) /\
    tr_tensor_diagonal_grammar_params_buffer p
      (tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s)) <= tr_tensor_diagonal_scale_B s (t + 50) /\
    tr_tensor_diagonal_grammar_params_depth p
      (tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s))
      (tr_tensor_diagonal_grammar_params_quota p z s 0) <= tr_tensor_diagonal_scale_D s /\
    tr_tensor_diagonal_grammar_overhead (tr_tensor_diagonal_grammar_params_K p) e
      (tr_tensor_diagonal_grammar_params_area m s (tr_tensor_diagonal_scale_T s))
      (tr_tensor_diagonal_grammar_params_cap p t s (tr_tensor_diagonal_scale_T s))
      (tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s)) <= 2 EXP (tr_tensor_diagonal_scale_B s (t + 1)) /\
    (!w. tr_tensor_diagonal_scale_B s (t + 1) <= w ==> tr_tensor_diagonal_grammar_params_can_patch p w) /\
    tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s) <= tr_tensor_diagonal_scale_B s 1 /\
    (tr_tensor_diagonal_grammar_params_K p + 1) *
      tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s) + 3 <= tr_tensor_diagonal_scale_B s (t + 100) /\
    tr_tensor_diagonal_grammar_params_cap p t s (tr_tensor_diagonal_scale_T s) <= 2 EXP (tr_tensor_diagonal_scale_B s 1)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDTH_MONO = prove
 (`!t s r r'. r <= r'
              ==> tr_tensor_diagonal_grammar_params_width t s r <= tr_tensor_diagonal_grammar_params_width t s r'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_width; LE_MULT2; LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_START_WIDTH = prove
 (`!t s r. tr_tensor_diagonal_scale_B s (t + 1) <= tr_tensor_diagonal_grammar_params_width t s r`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`t:num`; `s:tr_tensor_diagonal_scale`; `0`; `r:num`] TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDTH_MONO) THEN
  REWRITE_TAC[LE_0; tr_tensor_diagonal_grammar_params_width; EXP; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_AREA_MONO = prove
 (`!m s r r'. r <= r'
              ==> tr_tensor_diagonal_grammar_params_area m s r <= tr_tensor_diagonal_grammar_params_area m s r'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_area; LE_MULT2; LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CAP_MONO = prove
 (`!p t s r r'. r <= r'
                ==> tr_tensor_diagonal_grammar_params_cap p t s r <= tr_tensor_diagonal_grammar_params_cap p t s r'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_cap; LE_MULT2; LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_DIM_MONO = prove
 (`!r r'. r <= r' ==> tr_tensor_diagonal_grammar_params_dim r <= tr_tensor_diagonal_grammar_params_dim r'`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_dim] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_ANTI = prove
 (`!p z s r r'. tr_tensor_diagonal_grammar_params p /\ r <= r'
                ==> tr_tensor_diagonal_grammar_params_quota p z s r' <= tr_tensor_diagonal_grammar_params_quota p z s r`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params; tr_tensor_diagonal_grammar_params_quota; LE_MULT2;
    LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_POS = prove
 (`!p z s r. tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s
             ==> 0 < tr_tensor_diagonal_grammar_params_quota p z s r`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params; tr_tensor_diagonal_grammar_params_quota;
    tr_tensor_diagonal_grammar_params_terminals; LT_MULT; EXP_LT_0; TR_TENSOR_DIAGONAL_SCALE_N_POS;
    TR_TENSOR_DIAGONAL_SCALE_B_POS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_STEP = prove
 (`!p z s r. r < tr_tensor_diagonal_scale_T s
             ==> tr_tensor_diagonal_grammar_params_quota p z s r =
                 tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_quota p z s (r + 1)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_quota; EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_END = prove
 (`!p z s. tr_tensor_diagonal_grammar_params_quota p z s (tr_tensor_diagonal_scale_T s) =
           tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s z * tr_tensor_diagonal_scale_B s 1`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_quota; tr_tensor_diagonal_grammar_params_terminals; SUB_REFL; EXP;
              MULT_CLAUSES; MULT_ASSOC]);;

(* Consequences of the plan.                                                 *)

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_QUOTA_DROP = prove
 (`!p m z t s e r.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     r < tr_tensor_diagonal_scale_T s
     ==> tr_tensor_diagonal_grammar_params_quota p z s (r + 1) < tr_tensor_diagonal_grammar_params_quota p z s r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_STEP] THEN
  SUBGOAL_THEN `1 < tr_tensor_diagonal_grammar_params_a p` MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_plan; EXP_ADD; EXP_LT_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:tr_tensor_diagonal_grammar_params`; `z:num`; `s:tr_tensor_diagonal_scale`; `r + 1`]
         TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_tensor_diagonal_grammar_params_quota p z s (r + 1)`,`q:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_grammar_params_a p`,`a:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 * q < a * q` MP_TAC THENL
   [REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC; ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_QUOTA_START = prove
 (`!p m z t s e.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_grammar_params_plan p m z t s e
     ==> tr_tensor_diagonal_grammar_params_terminals z s * tr_tensor_diagonal_scale_B s m <=
         tr_tensor_diagonal_grammar_params_quota p z s 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_quota; SUB_0; EXP_EXP;
    GSYM TR_TENSOR_DIAGONAL_SCALE_B_EQ; TR_TENSOR_DIAGONAL_SCALE_B_ADD] THEN
  SPEC_TAC(`tr_tensor_diagonal_grammar_params_terminals z s`,`x:num`) THEN GEN_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `1`] TR_TENSOR_DIAGONAL_SCALE_B_POS) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s 1`,`u:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s m`,`v:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x * v <= (u * v) * (x * u)` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[MULT_AC]] THEN
  TRANS_TAC LE_TRANS `(1 * v) * (x * 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LE_REFL; MULT_AC];
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_TERMINALS_LE_QUOTA = prove
 (`!p m z t s e r.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_grammar_params_plan p m z t s e
     ==> 4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p *
         tr_tensor_diagonal_grammar_params_terminals z s <= tr_tensor_diagonal_grammar_params_quota p z s r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan; tr_tensor_diagonal_grammar_params] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_quota] THEN
  SUBGOAL_THEN `1 <= tr_tensor_diagonal_grammar_params_a p EXP (tr_tensor_diagonal_scale_T s - r)` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p <=
               tr_tensor_diagonal_scale_B s 1` THEN
  SPEC_TAC(`tr_tensor_diagonal_grammar_params_a p EXP (tr_tensor_diagonal_scale_T s - r)`,`u:num`) THEN
  REWRITE_TAC[MULT_ASSOC] THEN
  SPEC_TAC(`(4 * tr_tensor_diagonal_grammar_params_a p) * tr_tensor_diagonal_grammar_params_K p`,`c:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_grammar_params_terminals z s`,`x:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s 1`,`b:num`) THEN
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `b * x` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    TRANS_TAC LE_TRANS `(1 * x) * b` THEN ASM_SMT_TAC[LE_MULT2]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_BASIC_WIDTH = prove
 (`!p m z t s e r.
     tr_tensor_diagonal_grammar_params_plan p m z t s e
     ==> 12 * tr_tensor_diagonal_grammar_params_K p <= tr_tensor_diagonal_grammar_params_width t s r`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_plan;
    TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_START_WIDTH]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUFFER_MONO = prove
 (`!p w w'. w <= w' ==> tr_tensor_diagonal_grammar_params_buffer p w <= tr_tensor_diagonal_grammar_params_buffer p w'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_buffer; tr_tensor_diagonal_grammar_patch_bits;
    LE_ADD_LCANCEL; LE_MULT2]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_BUFFER_LE_CAP = prove
 (`!p m z t s e r.
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\ r <= tr_tensor_diagonal_scale_T s
     ==> tr_tensor_diagonal_grammar_params_buffer p (tr_tensor_diagonal_grammar_params_width t s r) <=
         tr_tensor_diagonal_grammar_params_cap p t s r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `tr_tensor_diagonal_grammar_params_buffer p (tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUFFER_MONO THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDTH_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_B s (t + 50)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:tr_tensor_diagonal_grammar_params`; `t:num`; `s:tr_tensor_diagonal_scale`; `0`; `r:num`]
         TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CAP_MONO) THEN
  REWRITE_TAC[LE_0; tr_tensor_diagonal_grammar_params_cap; EXP; MULT_CLAUSES]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_LABELS_OK = prove
 (`!p m z t s e r d.
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\ r <= tr_tensor_diagonal_scale_T s /\
     d <= tr_tensor_diagonal_grammar_params_dim r
     ==> tr_tensor_diagonal_grammar_overhead (tr_tensor_diagonal_grammar_params_K p) e
           (tr_tensor_diagonal_grammar_params_area m s r) (tr_tensor_diagonal_grammar_params_cap p t s r) d <=
         2 EXP (tr_tensor_diagonal_grammar_params_width t s r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `tr_tensor_diagonal_grammar_overhead (tr_tensor_diagonal_grammar_params_K p) e
      (tr_tensor_diagonal_grammar_params_area m s (tr_tensor_diagonal_scale_T s))
      (tr_tensor_diagonal_grammar_params_cap p t s (tr_tensor_diagonal_scale_T s))
      (tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s))` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_OVERHEAD_MONO; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_AREA_MONO;
    TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CAP_MONO; LE_TRANS;
    TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_DIM_MONO; LE_EXP;
      TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_START_WIDTH]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DEPTH_MONO = prove
 (`!p w w' N N'. w <= w' /\ N <= N'
                 ==> tr_tensor_diagonal_grammar_params_depth p w N <= tr_tensor_diagonal_grammar_params_depth p w' N'`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_depth; tr_tensor_diagonal_grammar_patch_bits;
    LE_MULT2]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_DEPTH_OK = prove
 (`!p m z t s e r.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     r <= tr_tensor_diagonal_scale_T s
     ==> tr_tensor_diagonal_grammar_params_depth p (tr_tensor_diagonal_grammar_params_width t s r)
           (tr_tensor_diagonal_grammar_params_quota p z s r) <= tr_tensor_diagonal_scale_D s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_plan p m z t s e` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE `x <= y ==> a <= x ==> a <= y:num`)) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_STEP_DEPTH_MONO THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_WIDTH_MONO THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_ANTI THEN ASM_REWRITE_TAC[LE_0]]);;

(* ------------------------------------------------------------------------- *)
(* Iteration: stages.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_params_stage = new_definition
 `tr_tensor_diagonal_grammar_params_stage p m z t s (Ax:num->bool) (b:num->num)
      (Sl:num->(num,num)tr_tensor_diagonal_slab) r (G:(num)tr_tensor_diagonal_cost_gate)
      (U:num->(num,num,num)tr_tensor_diagonal_kit) <=>
    tr_tensor_diagonal_cost_gate G /\ FINITE (tr_tensor_diagonal_cost_gate_D G) /\
    CARD (tr_tensor_diagonal_cost_gate_D G) <= tr_tensor_diagonal_grammar_params_dim r /\
    tr_tensor_diagonal_grammar_gate_ok G (tr_tensor_diagonal_scale_D s) /\
    (!x. x IN Ax ==> tr_tensor_diagonal_kit (b x) (U x)) /\
    (!x. x IN Ax
         ==> tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_cost_gate_D G) (U x) (tr_tensor_diagonal_grammar_params_K p)
               (tr_tensor_diagonal_grammar_params_width t s r) (tr_tensor_diagonal_grammar_params_cap p t s r)
               (tr_tensor_diagonal_grammar_params_area m s r)) /\
    (!(Ix:num->bool) (a:num->num) (xb:num->num->bool) j.
       FINITE Ix /\ (!i. i IN Ix ==> a i IN Ax) /\
       nsum Ix (\i. b (a i)) <= tr_tensor_diagonal_grammar_params_terminals z s /\ j <= &0
       ==> tr_tensor_diagonal_near (tr_tensor_diagonal_err (tr_tensor_diagonal_grammar_params_quota p z s r))
             (&2 zpow j * real_of_int (iproduct Ix (\i. tr_tensor_diagonal_slab_value (Sl (a i)) (xb i))))
             (tr_tensor_diagonal_bundle_value Ix (\i. U (a i)) G xb j) /\
           tr_tensor_diagonal_grammar_budgeted Ix (\i. U (a i)) G xb j (tr_tensor_diagonal_grammar_params_q p)
             (tr_tensor_diagonal_grammar_params_quota p z s r)
             (\v. if r = 0 then T else --(&(tr_tensor_diagonal_scale_D s)) <= v))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_START = prove
 (`!p m z t s e (Ax:num->bool) b (Sl:num->(num,num)tr_tensor_diagonal_slab).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     (!x. x IN Ax ==> tr_tensor_diagonal_slab (b x) (Sl x) /\ 0 < b x /\
                      tr_tensor_diagonal_slab_small (Sl x) (tr_tensor_diagonal_scale_B s m) (tr_tensor_diagonal_scale_B s t))
     ==> ?G U. tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl 0 G U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Ax:num->bool`; `b:num->num`;
                 `\x. (tr_tensor_diagonal_grammar_init_kit ((Sl:num->(num,num)tr_tensor_diagonal_slab) x)
                        :(num#num,(num#num)#num,num)tr_tensor_diagonal_kit)`;
                 `tr_tensor_diagonal_grammar_init_gate (0:num)`]
         (INST_TYPE [`:num`,`:I`] TR_TENSOR_DIAGONAL_GRAMMAR_KITS_TO_NUM)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_GATE; tr_tensor_diagonal_grammar_init_gate;
                tr_tensor_diagonal_cost_gate_D; FINITE_SING] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_MESON_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_KIT];
      REWRITE_TAC[tr_tensor_diagonal_grammar_init_kit; tr_tensor_diagonal_kit_knit; tr_tensor_diagonal_knit_charge]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(num)tr_tensor_diagonal_cost_gate`
    (X_CHOOSE_THEN `U:num->(num,num,num)tr_tensor_diagonal_kit` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`G:(num)tr_tensor_diagonal_cost_gate`; `U:num->(num,num,num)tr_tensor_diagonal_kit`] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_stage] THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_grammar_params_plan p m z t s e`) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_grammar_init_gate; tr_tensor_diagonal_cost_gate_D; CARD_SING;
                tr_tensor_diagonal_grammar_params_dim] THEN ARITH_TAC;
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_gate_ok; tr_tensor_diagonal_grammar_init_gate;
      tr_tensor_diagonal_cost_gate_slope;
      tr_tensor_diagonal_cost_gate_limit; INT_ABS_NUM; INT_OF_NUM_LE; LE_0; LE_REFL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_INIT_WELL; tr_tensor_diagonal_grammar_params_area;
      tr_tensor_diagonal_grammar_params_width];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`Ix:num->bool`; `\i:num. (b:num->num) (a i)`;
                     `\i:num. (Sl:num->(num,num)tr_tensor_diagonal_slab) (a i)`;
                     `tr_tensor_diagonal_scale_B s m`; `tr_tensor_diagonal_scale_B s t`; `xb:num->num->bool`;
                     `j:int`; `0`] TR_TENSOR_DIAGONAL_GRAMMAR_INIT_BUNDLE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_MONO THEN EXISTS_TAC `&0` THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_NEAR_REFL; TR_TENSOR_DIAGONAL_ERR_NONNEG];
      MATCH_MP_TAC(BETA_RULE(ISPECL [`Ix:num->bool`; `\i:num. (b:num->num) (a i)`;
                     `\i:num. (Sl:num->(num,num)tr_tensor_diagonal_slab) (a i)`;
                     `tr_tensor_diagonal_scale_B s m`; `tr_tensor_diagonal_scale_B s t`; `xb:num->num->bool`;
                     `j:int`; `tr_tensor_diagonal_grammar_params_q p`; `tr_tensor_diagonal_grammar_params_quota p z s 0`;
                     `\v:int. T`; `0`]
                     TR_TENSOR_DIAGONAL_GRAMMAR_INIT_BUDGETED)) THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]; ALL_TAC] THEN
      TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_terminals z s * tr_tensor_diagonal_scale_B s m` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_QUOTA_START; LE_MULT_RCANCEL]]]);;

let gstep_replace key value s =
  let n = String.length key and m = String.length s in
  let rec go i acc =
    if i > m - n then String.concat "" (List.rev (String.sub s i (m - i) :: acc))
    else if String.sub s i n = key then go (i + n) (value :: acc)
    else go (i + 1) (String.make 1 s.[i] :: acc) in
  go 0 [];;

let gstep_tyrec = "(((num)option#bool#num#(num->int))#num#Y)";;

let gstep_tyL = "num->(num,num," ^ gstep_tyrec ^ "#num," ^ gstep_tyrec ^ "#(num->" ^ gstep_tyrec ^
                "#num),num)tr_tensor_diagonal_grammar_cut_deck";;

let gstep_tyA = "num->(num+tr_tensor_diagonal_grammar_field4," ^ gstep_tyrec ^ "#(num->" ^ gstep_tyrec ^
                "#num),num)tr_tensor_diagonal_grammar_cut_deck_catalog";;

let gstep_tyF = "num->(" ^ gstep_tyrec ^ "#(num->" ^ gstep_tyrec ^ "#num))#num->num";;

let gstep_q s =
  parse_term (gstep_replace "@L" ("(L:" ^ gstep_tyL ^ ")")
               (gstep_replace "@A" ("(A:" ^ gstep_tyA ^ ")")
                 (gstep_replace "@F" ("(forget:" ^ gstep_tyF ^ ")") s)));;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_SCHEDULE_SUC = prove
 (`!p m t s r. tr_tensor_diagonal_grammar_params_width t s (r + 1) = 4096 * tr_tensor_diagonal_grammar_params_width t s r /\
               tr_tensor_diagonal_grammar_params_cap p t s (r + 1) =
               (tr_tensor_diagonal_grammar_params_K p + 2) * tr_tensor_diagonal_grammar_params_cap p t s r /\
               tr_tensor_diagonal_grammar_params_area m s (r + 1) = 12 * tr_tensor_diagonal_grammar_params_area m s r`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_width; tr_tensor_diagonal_grammar_params_cap;
              tr_tensor_diagonal_grammar_params_area; GSYM ADD1; EXP; MULT_ASSOC]);;

let gstep_var name (asl,w) =
  let fvs = itlist (union o frees o concl o snd) asl (frees w) in
  find (fun v -> fst(dest_var v) = name) fvs;;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_ADVANCE = prove
 (`!p m z t s e (Ax:num->bool) b (Sl:num->(num,num)tr_tensor_diagonal_slab) r G U (sep:(Y)tr_tensor_diagonal_sep_scheme).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     r < tr_tensor_diagonal_scale_T s /\ tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl r G U /\
     (!x. x IN Ax ==> b x <= tr_tensor_diagonal_grammar_params_area m s r) /\
     tr_tensor_diagonal_sep_scheme (tr_tensor_diagonal_grammar_params_area m s r) (tr_tensor_diagonal_grammar_params_rate p)
       (tr_tensor_diagonal_grammar_params_K p) sep /\
     CARD (tr_tensor_diagonal_sep_scheme_alphabet sep) <= (tr_tensor_diagonal_grammar_params_area m s r + 2) EXP e
     ==> ?G' U'. tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl (r + 1) G' U'`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (UNDISCH_TAC `tr_tensor_diagonal_grammar_params_stage p m z t s Ax b (Sl:num->(num,num)tr_tensor_diagonal_slab) r G U` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_stage] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `12 * tr_tensor_diagonal_grammar_params_K p <= tr_tensor_diagonal_grammar_params_width t s r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_BASIC_WIDTH]; ALL_TAC]) THEN
  (SUBGOAL_THEN `0 < tr_tensor_diagonal_grammar_params_K p /\ 0 < tr_tensor_diagonal_grammar_params_a p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_params]; ALL_TAC]) THEN
  (SUBGOAL_THEN `4 <= tr_tensor_diagonal_grammar_params_width t s r /\ 0 < tr_tensor_diagonal_grammar_params_width t s r`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `r <= tr_tensor_diagonal_scale_T s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  (fun (asl,w) ->
   let reset = ISPECL [`tr_tensor_diagonal_cost_gate_D (G:(num)tr_tensor_diagonal_cost_gate)`; `(b:num->num) x`;
                       `(U:num->(num,num,num)tr_tensor_diagonal_kit) x`; `tr_tensor_diagonal_grammar_params_rate p`;
                       `tr_tensor_diagonal_grammar_params_K p`; `tr_tensor_diagonal_grammar_params_width t s r`;
                       `tr_tensor_diagonal_grammar_params_cap p t s r`; `tr_tensor_diagonal_grammar_params_area m s r`;
                       `e:num`; `sep:(Y)tr_tensor_diagonal_sep_scheme`] TR_TENSOR_DIAGONAL_GRAMMAR_RESET in
   let tm = mk_forall(`x:num`, mk_imp(`(x:num) IN Ax`, rand(concl reset))) in
   SUBGOAL_THEN tm MP_TAC (asl,w)) THENL
  [(X_GEN_TAC `x:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_RESET THEN ASM_SIMP_TAC[] THEN
   MAP_EVERY EXISTS_TAC [`e:num`; `sep:(Y)tr_tensor_diagonal_sep_scheme`] THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_LABELS_OK THEN EXISTS_TAC `z:num` THEN ASM_REWRITE_TAC[]); ALL_TAC] THEN
  (DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  (fun (asl,w) ->
   let l = gstep_var "L" (asl,w) in
   let cat = ISPECL [`p:tr_tensor_diagonal_grammar_params`; `(b:num->num) x`; mk_comb(l,`x:num`);
                     `tr_tensor_diagonal_grammar_params_width t s r`; `tr_tensor_diagonal_grammar_params_cap p t s r`;
                     `tr_tensor_diagonal_grammar_params_area m s r`; `G:(num)tr_tensor_diagonal_cost_gate`]
                    TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG in
   let tm = mk_forall(`x:num`, mk_imp(`(x:num) IN Ax`, rand(concl cat))) in
   SUBGOAL_THEN tm MP_TAC (asl,w)) THENL
  [(X_GEN_TAC `x:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CATALOG THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_plan p m z t s e` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_START_WIDTH]); ALL_TAC] THEN
  (DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  (SUBGOAL_THEN (gstep_q "!x. x IN Ax ==>
     tr_tensor_diagonal_kit (b x) (tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b x)
        (tr_tensor_diagonal_grammar_params_K p) (@L x) (@A x))) /\\
     tr_tensor_diagonal_grammar_well (tr_tensor_diagonal_grammar_extended (tr_tensor_diagonal_cost_gate_D G))
       (tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b x)
          (tr_tensor_diagonal_grammar_params_K p) (L x) (A x)))
       (tr_tensor_diagonal_grammar_params_K p) (tr_tensor_diagonal_grammar_params_width t s (r + 1))
       (tr_tensor_diagonal_grammar_params_cap p t s (r + 1)) (tr_tensor_diagonal_grammar_params_area m s (r + 1))")
   (LABEL_TAC "out") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DECK_FULL; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT;
      tr_tensor_diagonal_grammar_params_correct; TR_TENSOR_DIAGONAL_GRAMMAR_STEP_SCHEDULE_SUC;
      TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_CORRECT_WELL;
      TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_BUFFER_LE_CAP];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`Ax:num->bool`; `b:num->num`;
                 gstep_q "\\x. tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_catalog_output (b x)
                             (tr_tensor_diagonal_grammar_params_K p) (@L x) (@A x))";
                 `tr_tensor_diagonal_grammar_params_gate p (tr_tensor_diagonal_grammar_params_width t s r)
                    (tr_tensor_diagonal_grammar_params_quota p z s r) (G:(num)tr_tensor_diagonal_cost_gate)`]
         (INST_TYPE [`:num`,`:I`] TR_TENSOR_DIAGONAL_GRAMMAR_KITS_TO_NUM))) THEN
  (REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_GATE]) THEN
  (ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_EXTENDED_CARD; tr_tensor_diagonal_grammar_well];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `G2:(num)tr_tensor_diagonal_cost_gate`
    (X_CHOOSE_THEN `U2:num->(num,num,num)tr_tensor_diagonal_kit` STRIP_ASSUME_TAC))) THEN
  (MAP_EVERY EXISTS_TAC [`G2:(num)tr_tensor_diagonal_cost_gate`; `U2:num->(num,num,num)tr_tensor_diagonal_kit`]) THEN
  (ASM_REWRITE_TAC[ARITH_RULE `~(r + 1 = 0)`]) THEN
  REPEAT CONJ_TAC THENL
  [(ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_EXTENDED_CARD] THEN
  FIRST_X_ASSUM(MP_TAC o check (gstep_has "tr_tensor_diagonal_grammar_params_dim" o concl)) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_dim] THEN ARITH_TAC);
   (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_GATE_OK THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_DEPTH_OK THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `e:num`] THEN ASM_REWRITE_TAC[]);
   (X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);
   (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (ASM_SIMP_TAC[]) THEN
  (SUBGOAL_THEN `4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p *
                nsum (Ix:num->bool) (\i. (b:num->num) ((a:num->num) i)) <= tr_tensor_diagonal_grammar_params_quota p z s r`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p *
                        tr_tensor_diagonal_grammar_params_terminals z s` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_TERMINALS_LE_QUOTA]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `nsum (Ix:num->bool) (\i. (b:num->num) ((a:num->num) i)) <= tr_tensor_diagonal_grammar_params_quota p z s r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL];
    ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPECL [`Ix:num->bool`; `a:num->num`; `xb:num->num->bool`; `j:int`] o
    check (gstep_has "tr_tensor_diagonal_near" o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  CONJ_TAC THENL
  [(MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_TRANS_BUDGET THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_diagonal_grammar_params_quota p z s r`; `2 * tr_tensor_diagonal_grammar_params_quota p z s r`;
    `tr_tensor_diagonal_bundle_value (Ix:num->bool) (\i. (U:num->(num,num,num)tr_tensor_diagonal_kit) ((a:num->num) i))
       (G:(num)tr_tensor_diagonal_cost_gate) (xb:num->num->bool) j`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_QUOTA_DROP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC]) THEN
  (SUBGOAL_THEN (gstep_q "tr_tensor_diagonal_bundle_value (Ix:num->bool) (\\i. (U:num->(num,num,num)tr_tensor_diagonal_kit) ((a:num->num) i))
      (G:(num)tr_tensor_diagonal_cost_gate) (xb:num->num->bool) j =
     tr_tensor_diagonal_bundle_value Ix (\\i. tr_tensor_diagonal_deck_full (tr_tensor_diagonal_grammar_cut_deck_deck (@L (a i))))
       G xb j") SUBST1_TAC THENL
  [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_KIT_REFINES_VALUE THEN
   MAP_EVERY EXISTS_TAC [`\i:num. (b:num->num) (a i)`; gstep_q "\\i:num. @F ((a:num->num) i)"] THEN
   ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_CUT_DECK_DECK; TR_TENSOR_DIAGONAL_DECK_FULL];
   ALL_TAC]) THEN
  (MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `Ix:num->bool`; `\i:num. (b:num->num) ((a:num->num) i)`;
                 gstep_q "\\i:num. @L ((a:num->num) i)"; gstep_q "\\i:num. @A ((a:num->num) i)";
                 `xb:num->num->bool`; `tr_tensor_diagonal_grammar_params_width t s r`;
                 `tr_tensor_diagonal_grammar_params_cap p t s r`; `tr_tensor_diagonal_grammar_params_area m s r`;
                 `tr_tensor_diagonal_grammar_params_quota p z s r`; `tr_tensor_diagonal_scale_D s`;
                 `G:(num)tr_tensor_diagonal_cost_gate`; `j:int`;
                 `\v:int. if r = 0 then T else --(&(tr_tensor_diagonal_scale_D s)) <= v`]
         TR_TENSOR_DIAGONAL_GRAMMAR_STEP_NEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:num`,`:S`; `:num`,`:Q`] TR_TENSOR_DIAGONAL_GRAMMAR_BUDGETED_OF_PROJ) THEN
    MAP_EVERY EXISTS_TAC [`\i:num. (U:num->(num,num,num)tr_tensor_diagonal_kit) ((a:num->num) i)`;
                          gstep_q "\\i:num. @F ((a:num->num) i)"] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_kit_refines]]);
   (MP_TAC(ISPECL [`p:tr_tensor_diagonal_grammar_params`; `Ix:num->bool`; `\i:num. (b:num->num) ((a:num->num) i)`;
                 gstep_q "\\i:num. @L ((a:num->num) i)"; gstep_q "\\i:num. @A ((a:num->num) i)";
                 `xb:num->num->bool`; `tr_tensor_diagonal_grammar_params_width t s r`;
                 `tr_tensor_diagonal_grammar_params_cap p t s r`; `tr_tensor_diagonal_grammar_params_area m s r`;
                 `tr_tensor_diagonal_grammar_params_quota p z s r`; `tr_tensor_diagonal_grammar_params_quota p z s (r + 1)`;
                 `tr_tensor_diagonal_scale_D s`; `G:(num)tr_tensor_diagonal_cost_gate`; `j:int`]
         TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUDGETED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_STEP];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_DEPTH_OK]])]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_COST_BILL = prove
 (`!(Ix:I->bool) (U:I->(R,K,D)tr_tensor_diagonal_kit) c.
     tr_tensor_diagonal_bundle_cost Ix U c =
     tr_tensor_diagonal_grammar_bill Ix (\i. tr_tensor_diagonal_kit_knit (U i)) c`,
  REWRITE_TAC[tr_tensor_diagonal_bundle_cost; tr_tensor_diagonal_grammar_bill]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_FINISH = prove
 (`!p m z t s e (Ax:num->bool) b (Sl:num->(num,num)tr_tensor_diagonal_slab) G U.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl (tr_tensor_diagonal_scale_T s) G U
     ==> ?C kit. tr_tensor_diagonal_grammar_compression s z t Ax b Sl C kit`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_grammar_params_stage p m z t s Ax b (Sl:num->(num,num)tr_tensor_diagonal_slab) (tr_tensor_diagonal_scale_T s) G U` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_stage] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_grammar_params_plan p m z t s e`) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_params_plan] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `tr_tensor_diagonal_grammar_gate_ok (G:(num)tr_tensor_diagonal_cost_gate) (tr_tensor_diagonal_scale_D s)`) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_gate_ok] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(tr_tensor_diagonal_scale_T s = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_T_POS]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`G:(num)tr_tensor_diagonal_cost_gate`;
                        `\x. tr_tensor_diagonal_kit_trim ((U:num->(num,num,num)tr_tensor_diagonal_kit) x)`] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_compression] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_KIT_TRIM THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_WELL_TINY_TRIM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Ix:num->bool`; `a:num->num`; `x:num->num->bool`; `j:int`]) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_terminals; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_END] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(TAUT `(b <=> a) ==> a ==> b`) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_KIT_REFINES_VALUE THEN
    MAP_EVERY EXISTS_TAC [`\i:num. (b:num->num) (a i)`; `\i:num r:num. r`] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KIT_TRIM; TR_TENSOR_DIAGONAL_KIT_TRIM_REFINES];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_COST_BILL] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`Ix:num->bool`; `a:num->num`; `x:num->num->bool`; `j:int`]) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_params_terminals; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QUOTA_END] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o ISPECL [`\i. tr_tensor_diagonal_kit_trim ((U:num->(num,num,num)tr_tensor_diagonal_kit) ((a:num->num) i))`;
                               `\i:num r:num. r`] o
               MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_GRAMMAR_BUDGETED_OF_PROJ)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KIT_TRIM_REFINES; tr_tensor_diagonal_kit_refines];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_budgeted] THEN DISCH_THEN(MP_TAC o SPEC `c:num->num->num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [TRANS_TAC LE_TRANS
       `tr_tensor_diagonal_grammar_volume (Ix:num->bool)
          (\i. tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_kit_trim ((U:num->(num,num,num)tr_tensor_diagonal_kit) ((a:num->num) i))))
          (tr_tensor_diagonal_grammar_params_q p) (c:num->num->num)` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_SIZE_LE_VOLUME;
        TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_QPOS];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_GATE_OK_NONPOS]]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_SLAB_ARITY = prove
 (`!b (sl:(A,S)tr_tensor_diagonal_slab). tr_tensor_diagonal_slab b sl ==> b <= CARD (tr_tensor_diagonal_slab_V sl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_slab] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (tr_tensor_diagonal_map_panel_root (tr_tensor_diagonal_slab_V (sl:(A,S)tr_tensor_diagonal_slab))
                   (tr_tensor_diagonal_slab_terminal sl)) {i:num | i < b})` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_NUMSEG_LT; CARD_IMAGE_INJ; FINITE_NUMSEG_LT;
     TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAP_PANEL_TERMINAL_ROOT]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_COMPRESS = prove
 (`!p m z t s e (Ax:num->bool) b (Sl:num->(num,num)tr_tensor_diagonal_slab).
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_grammar_params_plan p m z t s e /\
     (!n. ?sep:(num)tr_tensor_diagonal_sep_scheme.
            tr_tensor_diagonal_sep_scheme n (tr_tensor_diagonal_grammar_params_rate p) (tr_tensor_diagonal_grammar_params_K p) sep /\
            CARD (tr_tensor_diagonal_sep_scheme_alphabet sep) <= (n + 2) EXP e) /\
     (!x. x IN Ax ==> tr_tensor_diagonal_slab (b x) (Sl x) /\ 0 < b x /\
                      tr_tensor_diagonal_slab_small (Sl x) (tr_tensor_diagonal_scale_B s m) (tr_tensor_diagonal_scale_B s t))
     ==> ?C kit. tr_tensor_diagonal_grammar_compression s z t Ax b Sl C kit`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!r. r <= tr_tensor_diagonal_scale_T s
                    ==> ?G U. tr_tensor_diagonal_grammar_params_stage p m z t s Ax b Sl r G U`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_START];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        gstep_has "tr_tensor_diagonal_grammar_params_stage" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `G:(num)tr_tensor_diagonal_cost_gate`
        (X_CHOOSE_TAC `U:num->(num,num,num)tr_tensor_diagonal_kit`)) THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `sep:(num)tr_tensor_diagonal_sep_scheme` o
        SPEC `tr_tensor_diagonal_grammar_params_area m s r`) THEN
      REWRITE_TAC[ADD1] THEN
      MATCH_MP_TAC(INST_TYPE [`:num`,`:Y`] TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_ADVANCE) THEN
      MAP_EVERY EXISTS_TAC [`e:num`; `G:(num)tr_tensor_diagonal_cost_gate`;
                            `U:num->(num,num,num)tr_tensor_diagonal_kit`; `sep:(num)tr_tensor_diagonal_sep_scheme`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_slab_small] THEN STRIP_TAC THEN
      TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_slab_V ((Sl:num->(num,num)tr_tensor_diagonal_slab) x))` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_SLAB_ARITY] THEN
      TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_B s m` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`m:num`; `s:tr_tensor_diagonal_scale`; `0`; `r:num`] TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_AREA_MONO) THEN
      REWRITE_TAC[LE_0; tr_tensor_diagonal_grammar_params_area; EXP; MULT_CLAUSES]];
    DISCH_THEN(MP_TAC o SPEC `tr_tensor_diagonal_scale_T s`) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_FINISH]]);;

(* ------------------------------------------------------------------------- *)
(* Comparing costs at large scales.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_large = new_definition
 `tr_tensor_diagonal_grammar_large (P:tr_tensor_diagonal_scale->bool) <=>
    ?T0. !s. tr_tensor_diagonal_scale s /\ T0 <= tr_tensor_diagonal_scale_T s ==> P s`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_T = prove
 (`!i. tr_tensor_diagonal_grammar_large (\s. i <= tr_tensor_diagonal_scale_T s)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_large] THEN EXISTS_TAC `i:num` THEN SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B = prove
 (`!i. tr_tensor_diagonal_grammar_large (\s. i <= tr_tensor_diagonal_scale_B s 1)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_large; TR_TENSOR_DIAGONAL_SCALE_B_ONE; LT_POW2_REFL]);;

let tr_tensor_diagonal_grammar_cost = new_definition
 `tr_tensor_diagonal_grammar_cost d (x:tr_tensor_diagonal_scale->num) <=>
    tr_tensor_diagonal_grammar_large (\s. x s <= 2 EXP (tr_tensor_diagonal_scale_T s EXP d))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_CONST = prove
 (`!x. tr_tensor_diagonal_grammar_cost 1 (\s. x)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_cost; EXP_1;
    GSYM TR_TENSOR_DIAGONAL_SCALE_B_ONE; TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_B = prove
 (`!i. tr_tensor_diagonal_grammar_cost 2 (\s. tr_tensor_diagonal_scale_B s i)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_cost; tr_tensor_diagonal_grammar_large] THEN
  EXISTS_TAC `i:num` THEN ASM_SMT_TAC[tr_tensor_diagonal_scale_B; LE_EXP; EXP_2;
    LE_MULT_RCANCEL]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUDGET = prove
 (`!t d e x y. 2 <= t /\ x <= 2 EXP (t EXP d) /\ y <= 2 EXP (t EXP e)
               ==> x + y <= 2 EXP (t EXP (d + e + 1)) /\ x * y <= 2 EXP (t EXP (d + e + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= t EXP (d + e)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x <= 2 EXP (t EXP (d + e)) /\ y <= 2 EXP (t EXP (d + e))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LE_TRANS; LE_EXP; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP (t EXP (d + e)) * 2 EXP (t EXP (d + e)) <= 2 EXP (t EXP (d + e + 1))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ; ARITH_RULE `d + e + 1 = SUC (d + e)`; EXP;
      ARITH_RULE `a + a = 2 * a`; LE_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= 2 EXP (t EXP (d + e))` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP 1` THEN ASM_SIMP_TAC[EXP_1; LE_REFL; LE_EXP; ARITH_EQ];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `2 EXP (t EXP (d + e)) * 2 EXP (t EXP (d + e))` THEN ASM_REWRITE_TAC[] THENL
   [TRANS_TAC LE_TRANS `2 * 2 EXP (t EXP (d + e))` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_ADD = prove
 (`!d e x y. tr_tensor_diagonal_grammar_cost d x /\ tr_tensor_diagonal_grammar_cost e y
             ==> tr_tensor_diagonal_grammar_cost (d + e + 1) (\s. x s + y s)`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cost; tr_tensor_diagonal_grammar_large] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUDGET]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_MUL = prove
 (`!d e x y. tr_tensor_diagonal_grammar_cost d x /\ tr_tensor_diagonal_grammar_cost e y
             ==> tr_tensor_diagonal_grammar_cost (d + e + 1) (\s. x s * y s)`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cost; tr_tensor_diagonal_grammar_large] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_STEP_BUDGET]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_AUX = prove
 (`!d e x y. tr_tensor_diagonal_grammar_cost d x /\
             tr_tensor_diagonal_grammar_large (\s. y s <= tr_tensor_diagonal_scale_T s EXP e)
             ==> tr_tensor_diagonal_grammar_cost (d + e) (\s. x s EXP y s)`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cost; tr_tensor_diagonal_grammar_large] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `t1:num`) (X_CHOOSE_TAC `t2:num`)) THEN
  EXISTS_TAC `MAX t1 t2` THEN X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= x <=> a <= x /\ b <= x`] THEN STRIP_TAC THEN
  TRANS_TAC LE_TRANS `(2 EXP (tr_tensor_diagonal_scale_T s EXP d)) EXP ((y:tr_tensor_diagonal_scale->num) s)` THEN
  ASM_SMT_TAC[EXP_MONO_LE_IMP; EXP_EXP; EXP_ADD; LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW = prove
 (`!d x n. tr_tensor_diagonal_grammar_cost d x
           ==> tr_tensor_diagonal_grammar_cost (d + 1) (\s. x s EXP n)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_AUX; EXP_1;
    TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_T]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_T = prove
 (`!d x. tr_tensor_diagonal_grammar_cost d x
         ==> tr_tensor_diagonal_grammar_cost (d + 1) (\s. x s EXP tr_tensor_diagonal_scale_T s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_AUX THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_large]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_BELOW = prove
 (`!s d. tr_tensor_diagonal_scale s /\ d <= 1000
         ==> tr_tensor_diagonal_scale_T s EXP d < tr_tensor_diagonal_scale_B s 1`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC LET_TRANS `tr_tensor_diagonal_scale_T s EXP tr_tensor_diagonal_scale_far s` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_T_SMALL; LE_EXP; TR_TENSOR_DIAGONAL_SCALE_T_POS;
    ARITH_RULE `0 < t ==> ~(t = 0)`] THEN DISJ2_TAC THEN
  TRANS_TAC LE_TRANS `1000` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_horizon` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_FAR_LARGE] THEN
  REWRITE_TAC[tr_tensor_diagonal_horizon] THEN CONV_TAC NUM_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_GRAMMAR_COST_CLOSE = prove
 (`!d x. tr_tensor_diagonal_grammar_cost d x /\ d <= 1000
         ==> tr_tensor_diagonal_grammar_large (\s. x s <= 2 EXP (tr_tensor_diagonal_scale_B s 1))`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cost; tr_tensor_diagonal_grammar_large] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `t0:num`) ASSUME_TAC) THEN
  EXISTS_TAC `t0:num` THEN ASM_SMT_TAC[LE_TRANS; LE_EXP; TR_TENSOR_DIAGONAL_GRAMMAR_COST_BELOW]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_DIM_BOUND = prove
 (`tr_tensor_diagonal_grammar_large
     (\s. tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s) <= tr_tensor_diagonal_scale_T s EXP 2)`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_large; tr_tensor_diagonal_grammar_params_dim] THEN
  EXISTS_TAC `5` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_2] THEN
  TRANS_TAC LE_TRANS `5 * tr_tensor_diagonal_scale_T s` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_END = prove
 (`!t s. tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s) = tr_tensor_diagonal_scale_B s (t + 13)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_width] THEN
  SUBGOAL_THEN `4096 EXP tr_tensor_diagonal_scale_T s = tr_tensor_diagonal_scale_B s 12` SUBST1_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_B_EQ; GSYM EXP_EXP] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_SCALE_B_ADD] THEN AP_TERM_TAC THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_SLACK = prove
 (`!t C Z. tr_tensor_diagonal_grammar_large
             (\s. Z + C * tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s) <=
                  tr_tensor_diagonal_scale_B s (t + 14))`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `Z + C:num` TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_large] THEN DISCH_THEN(X_CHOOSE_TAC `t0:num`) THEN
  EXISTS_TAC `t0:num` THEN X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_END; ARITH_RULE `t + 14 = 1 + (t + 13)`;
    SPECL [`s:tr_tensor_diagonal_scale`; `1`; `t + 13`] TR_TENSOR_DIAGONAL_SCALE_B_ADD] THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `t + 13`] TR_TENSOR_DIAGONAL_SCALE_B_POS) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s (t + 13)`,`u:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s 1`,`v:num`) THEN
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `(Z + C) * u` THEN ASM_SMT_TAC[RIGHT_ADD_DISTRIB;
    TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL; LE_MULT_RCANCEL]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_INITIAL_SLACK = prove
 (`!m t. tr_tensor_diagonal_grammar_large
           (\s. tr_tensor_diagonal_scale_B s m * 2 EXP (tr_tensor_diagonal_scale_B s t) <=
                2 EXP (tr_tensor_diagonal_scale_B s (t + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_large] THEN EXISTS_TAC `m:num` THEN
  X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN STRIP_TAC THEN
  SUBGOAL_THEN `m * tr_tensor_diagonal_scale_T s + 1 <= tr_tensor_diagonal_scale_B s 1` MP_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `a < b ==> a + 1 <= b`) THEN
    TRANS_TAC LET_TRANS `tr_tensor_diagonal_scale_T s EXP 2` THEN ASM_SMT_TAC[EXP_2;
      LE_MULT_RCANCEL;
      TR_TENSOR_DIAGONAL_GRAMMAR_COST_BELOW];
    ALL_TAC] THEN
  SUBST1_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `m:num`] TR_TENSOR_DIAGONAL_SCALE_B_EQ) THEN
  SUBST1_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `t:num`; `1`] TR_TENSOR_DIAGONAL_SCALE_B_ADD) THEN
  REWRITE_TAC[GSYM EXP_ADD; LE_EXP; ARITH_EQ] THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `t:num`] TR_TENSOR_DIAGONAL_SCALE_B_POS) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s 1`,`v:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s t`,`u:num`) THEN
  SPEC_TAC(`m * tr_tensor_diagonal_scale_T s`,`a:num`) THEN
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `u * (a + 1)` THEN ASM_SMT_TAC[LEFT_ADD_DISTRIB;
    TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LE_MUL; LE_MULT_LCANCEL]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_AREA_COST = prove
 (`!m. tr_tensor_diagonal_grammar_cost 5 (\s. tr_tensor_diagonal_grammar_params_area m s (tr_tensor_diagonal_scale_T s))`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_area] THEN
  MP_TAC(SPECL [`2`; `2`; `\s. 12 EXP tr_tensor_diagonal_scale_T s`; `\s. tr_tensor_diagonal_scale_B s m`]
         TR_TENSOR_DIAGONAL_GRAMMAR_COST_MUL) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_COST_B; ARITH_RULE `2 + 2 + 1 = 5`] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`1`; `\s:tr_tensor_diagonal_scale. 12`] TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_T) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_COST_CONST; ARITH_RULE `1 + 1 = 2`]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CAP_COST = prove
 (`!p t. tr_tensor_diagonal_grammar_cost 5 (\s. tr_tensor_diagonal_grammar_params_cap p t s (tr_tensor_diagonal_scale_T s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_params_cap] THEN
  MP_TAC(SPECL [`2`; `2`; `\s. (tr_tensor_diagonal_grammar_params_K p + 2) EXP tr_tensor_diagonal_scale_T s`;
                `\s. tr_tensor_diagonal_scale_B s (t + 50)`] TR_TENSOR_DIAGONAL_GRAMMAR_COST_MUL) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_COST_B; ARITH_RULE `2 + 2 + 1 = 5`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_T; TR_TENSOR_DIAGONAL_GRAMMAR_COST_CONST]);;

let gstep_fix th = CONV_RULE (RATOR_CONV (RAND_CONV NUM_REDUCE_CONV)) (BETA_RULE th);;

let gstep_add a b = gstep_fix (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_ADD (CONJ a b));;

let gstep_mul a b = gstep_fix (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_MUL (CONJ a b));;

let gstep_pow a n = gstep_fix (SPEC n (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW a));;

let gstep_powaux a l = gstep_fix (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_AUX (CONJ a l));;

let gstep_const t = SPEC t TR_TENSOR_DIAGONAL_GRAMMAR_COST_CONST;;

let gstep_close th =
  let d = rand(rator(concl th)) in
  let le = EQT_ELIM(NUM_REDUCE_CONV (mk_binop `(<=):num->num->bool` d `1000`)) in
  BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_CLOSE (CONJ th le));;

let TR_TENSOR_DIAGONAL_GRAMMAR_LABEL_SLACK = prove
 (`!p m t e.
     tr_tensor_diagonal_grammar_large
       (\s. tr_tensor_diagonal_grammar_overhead (tr_tensor_diagonal_grammar_params_K p) e
              (tr_tensor_diagonal_grammar_params_area m s (tr_tensor_diagonal_scale_T s))
              (tr_tensor_diagonal_grammar_params_cap p t s (tr_tensor_diagonal_scale_T s))
              (tr_tensor_diagonal_grammar_params_dim (tr_tensor_diagonal_scale_T s)) <=
            2 EXP (tr_tensor_diagonal_scale_B s 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_overhead; LET_DEF; LET_END_DEF] THEN
  (fun (asl,w) ->
    let area = SPEC `m:num` TR_TENSOR_DIAGONAL_GRAMMAR_AREA_COST
    and cap = SPECL [`p:tr_tensor_diagonal_grammar_params`; `t:num`] TR_TENSOR_DIAGONAL_GRAMMAR_CAP_COST in
    let one = gstep_const `1` and two = gstep_const `2` in
    let prof = gstep_mul (gstep_add area one)
                 (gstep_mul two (gstep_mul (gstep_const `tr_tensor_diagonal_grammar_params_K p + 1`)
                    (gstep_powaux (gstep_add (gstep_mul two cap) one) TR_TENSOR_DIAGONAL_GRAMMAR_DIM_BOUND))) in
    let cert = gstep_mul (gstep_pow (gstep_add area (gstep_add area two)) `1000`)
                         (gstep_pow (gstep_add area two) `e:num`) in
    let label = gstep_mul prof cert in
    let total = gstep_pow (gstep_add (gstep_mul label (gstep_pow (gstep_mul label (gstep_const `4`)) `4`)) two)
                  `tr_tensor_diagonal_grammar_params_K p` in
    ACCEPT_TAC (gstep_close total) (asl,w)));;

let gstep_powt a = gstep_fix (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_COST_POW_T a);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LARGE_MONO = prove
 (`!P Q. tr_tensor_diagonal_grammar_large P /\ (!s. tr_tensor_diagonal_scale s /\ P s ==> Q s)
         ==> tr_tensor_diagonal_grammar_large Q`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_large] THEN MESON_TAC[]);;

let gstep_large_from th =
  MATCH_MP_TAC (MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LARGE_MONO) th) THEN
  GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN DISCH_TAC;;

let TR_TENSOR_DIAGONAL_GRAMMAR_DEPTH_SLACK = prove
 (`!p z t.
     tr_tensor_diagonal_grammar_large
       (\s. tr_tensor_diagonal_grammar_params_depth p
              (tr_tensor_diagonal_grammar_params_width t s (tr_tensor_diagonal_scale_T s))
              (tr_tensor_diagonal_grammar_params_quota p z s 0) <= tr_tensor_diagonal_scale_D s)`,
  REPEAT GEN_TAC THEN
  (fun (asl,w) ->
    let x = gstep_mul (gstep_const `2 * tr_tensor_diagonal_grammar_params_L p`)
              (gstep_mul (gstep_const `2`) (SPEC `t + 13` TR_TENSOR_DIAGONAL_GRAMMAR_COST_B)) in
    let y = gstep_mul (gstep_powt (gstep_const `tr_tensor_diagonal_grammar_params_a p`))
              (gstep_mul (SPEC `z:num` TR_TENSOR_DIAGONAL_GRAMMAR_COST_B) (SPEC `1` TR_TENSOR_DIAGONAL_GRAMMAR_COST_B)) in
    gstep_large_from (gstep_close (gstep_mul x y)) (asl,w)) THEN
  SUBGOAL_THEN `2 EXP (tr_tensor_diagonal_scale_B s 1) <= tr_tensor_diagonal_scale_N s` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_N; tr_tensor_diagonal_scale_L; LE_EXP; ARITH_EQ] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_END; tr_tensor_diagonal_grammar_params_depth;
              tr_tensor_diagonal_grammar_patch_bits; tr_tensor_diagonal_grammar_params_quota;
              tr_tensor_diagonal_grammar_params_terminals; SUB_0; tr_tensor_diagonal_scale_D; EXP_2] THEN
  TRANS_TAC LE_TRANS
   `tr_tensor_diagonal_scale_N s *
    ((2 * tr_tensor_diagonal_grammar_params_L p) * (2 * tr_tensor_diagonal_scale_B s (t + 13))) *
    (tr_tensor_diagonal_grammar_params_a p EXP tr_tensor_diagonal_scale_T s *
     (tr_tensor_diagonal_scale_B s z * tr_tensor_diagonal_scale_B s 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN REWRITE_TAC[MULT_AC];
    ASM_SMT_TAC[LE_MULT_LCANCEL]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LARGE_AND = prove
 (`!P Q. tr_tensor_diagonal_grammar_large P /\ tr_tensor_diagonal_grammar_large Q
         ==> tr_tensor_diagonal_grammar_large (\s. P s /\ Q s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_large]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN = prove
 (`!p m z t e.
     tr_tensor_diagonal_grammar_params p /\ tr_tensor_diagonal_grammar_params_a p = 2 EXP (m + 1) /\
     (?W. !w. W <= w
              ==> tr_tensor_diagonal_patch_can_expand (tr_tensor_diagonal_grammar_params_K p)
                    (tr_tensor_diagonal_grammar_params_M p) (tr_tensor_diagonal_grammar_params_L p)
                    (tr_tensor_diagonal_grammar_params_H p) w)
     ==> ?T0. !s. tr_tensor_diagonal_scale s /\ T0 <= tr_tensor_diagonal_scale_T s
                  ==> tr_tensor_diagonal_grammar_params_plan p m z t s e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `W:num`))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_large (\s. tr_tensor_diagonal_grammar_params_plan p m z t s e)` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[tr_tensor_diagonal_grammar_large]] THEN
  (fun (asl,w) ->
    let facts =
     [SPEC `4 * tr_tensor_diagonal_grammar_params_a p * tr_tensor_diagonal_grammar_params_K p`
        TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B;
      SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_INITIAL_SLACK;
      SPEC `12 * tr_tensor_diagonal_grammar_params_K p` TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B;
      SPECL [`t:num`; `(tr_tensor_diagonal_grammar_params_H p + tr_tensor_diagonal_grammar_params_M p) * 2`;
             `tr_tensor_diagonal_grammar_params_K p * tr_tensor_diagonal_grammar_params_q p EXP tr_tensor_diagonal_grammar_params_K p +
              tr_tensor_diagonal_grammar_params_B p`] TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_SLACK;
      SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_DEPTH_SLACK;
      SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_LABEL_SLACK;
      SPEC `W:num` TR_TENSOR_DIAGONAL_GRAMMAR_LARGE_B;
      TR_TENSOR_DIAGONAL_GRAMMAR_DIM_BOUND;
      SPECL [`t:num`; `tr_tensor_diagonal_grammar_params_K p + 1`; `3`] TR_TENSOR_DIAGONAL_GRAMMAR_WIDTH_SLACK;
      gstep_close (SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CAP_COST)] in
    let th = end_itlist (fun a b -> BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_STEP_LARGE_AND (CONJ a b))) facts in
    gstep_large_from th (asl,w)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_B s 1 <= tr_tensor_diagonal_scale_B s (t + 1) /\
                tr_tensor_diagonal_scale_B s (t + 14) <= tr_tensor_diagonal_scale_B s (t + 50) /\
                tr_tensor_diagonal_scale_B s (t + 14) <= tr_tensor_diagonal_scale_B s (t + 100)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_params_plan; LE_TRANS;
    tr_tensor_diagonal_grammar_params_buffer; tr_tensor_diagonal_grammar_patch_bits; LE_EXP;
    tr_tensor_diagonal_grammar_params_can_patch; TR_TENSOR_DIAGONAL_GRAMMAR_COST_BELOW]);;

(* ------------------------------------------------------------------------- *)
(* The assembly step: the patch rule implies compression.                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_PATCH_IMPLIES_COMPRESSION_ASSEMBLY_STEP = prove
 (`tr_tensor_diagonal_patch_rule ==> tr_tensor_diagonal_has_compression`,
  REWRITE_TAC[tr_tensor_diagonal_has_compression;
              tr_tensor_diagonal_patch_rule] THEN
  LABEL_TAC "sep" TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP THEN
  DISCH_THEN(LABEL_TAC "patch") THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `z:num`; `t:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "sep" (MP_TAC o SPEC `12 * 2 EXP (m + 1)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num` (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep")))) THEN
  REMOVE_THEN "patch" (MP_TAC o SPEC `K:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exp"))) THEN
  ABBREV_TAC `p = tr_tensor_diagonal_grammar_mk_params (2 EXP (m + 1)) K M` THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_params] THEN
    REMOVE_THEN "exp" (MP_TAC o SPECL [`tr_tensor_diagonal_grammar_params_L p`; `tr_tensor_diagonal_grammar_params_H p`]) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_ML; TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_LH;
      tr_tensor_diagonal_grammar_params; EXP_LT_0; tr_tensor_diagonal_grammar_params_a;
        tr_tensor_diagonal_grammar_params_K; tr_tensor_diagonal_grammar_params_M];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `T0:num`) THEN EXISTS_TAC `T0:num` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_PARAMS_PLAN_COMPRESS;
    tr_tensor_diagonal_grammar_params_rate; tr_tensor_diagonal_grammar_params; EXP_LT_0;
      tr_tensor_diagonal_grammar_params_a; tr_tensor_diagonal_grammar_params_K]);;
