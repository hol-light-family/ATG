(* ========================================================================= *)
(* The public laws of the probe calculus, part A: worlds, typing and tap     *)
(* supply (the laws of beal_pc_world_typed, beal_pc_world_at_seq,            *)
(* beal_pc_world_at, beal_pc_world_assigns and of the shifted worlds), and   *)
(* worlds and probe logic (the laws of beal_pc_world_has, the lattice of     *)
(* probes and the typing of the operations on probes). No definition. Parts  *)
(* B and C are Beal/beal_probe_calculus_reading_laws_b.ml and                *)
(* Beal/beal_probe_calculus_reading_laws_c.ml;                               *)
(* Beal/beal_probe_calculus_reading_laws.ml loads the three.                 *)
(*                                                                           *)
(* The laws, in the order of the file (MAP2 is map with two arguments; _PI   *)
(* and _IXPI are the two forms of the law of tuples; _SUP_P is the law of    *)
(* the finite sup):                                                          *)
(* . BEAL_PC_WORLD_TYPED_MONO; BEAL_PC_WORLD_AT_COOL,                        *)
(*   BEAL_PC_WORLD_AT_SEQ_COOL_ON, BEAL_PC_WORLD_AT_COOL_ON;                 *)
(* . BEAL_PC_WORLD_TYPED_CONST, _OF_FACTORS, _CONGR, _MAP, _MAP2, _PI;       *)
(*   BEAL_PC_WORLD_AT_SEQ_CONST, _CONGR, _MAP, _PAIR, _MAP2, _PI;            *)
(*   BEAL_PC_WORLD_AT_CONST, _OF_FACTORS, _CONGR, _MAP, _PAIR, _MAP2, _PI,   *)
(*   _IXPI;                                                                  *)
(* . BEAL_PC_WORLD_TYPED_SUB, _MUL, then the same two for                    *)
(*   BEAL_PC_WORLD_AT_SEQ_... and for BEAL_PC_WORLD_AT_...;                  *)
(* . BEAL_PC_WORLD_ASSIGNS_ZERO, _TYPED, _MAP, _ATOM, _PROD, _PI;            *)
(* . BEAL_PC_WORLD_SHIFT_SEQ_ZERO, _SHIFT_ZERO, _SHIFT_SEQ_SHIFT_SEQ,        *)
(*   _SHIFT_SHIFT, _SHIFT_SEQ_TYPED, _SHIFT_TYPED, _SHIFT_SEQ_AT_SEQ,        *)
(*   _SHIFT_AT; BEAL_PC_WORLD_SHIFT_SEQ, BEAL_PC_WORLD_SHIFT (a shifted      *)
(*   world is a world of the same series: needed to use any law with         *)
(*   beal_pc_world at a shifted world);                                      *)
(* . BEAL_PC_PROBE_GROUPS (beal_pc_probe L si X P ==> beal_pc_groups X),     *)
(*   BEAL_PC_PROBE_LE_IFF; BEAL_PC_WORLD_HAS_MONO, _HAS_TYPED, _HAS_CONGR,   *)
(*   _HAS_CONST, _HAS_ZERO, _HAS_ADD, _HAS_NEG, _HAS_SUB, _HAS_SUM,          *)
(*   _HAS_SUP, _HAS_INF, _HAS_SUP_P, _HAS_TAP_SEQ, _HAS_TAP,                 *)
(*   _HAS_SHIFT_SEQ, _HAS_SHIFT, _HAS_PULL, _HAS_TRANSFER, _HAS_RES,         *)
(*   _HAS_PI, _HAS_OF_APPROX;                                                *)
(* . the lattice of probes: BEAL_PC_PROBE_LE_REFL, _LE_TRANS, _LE_ANTISYM,   *)
(*   _LE_SUP_LEFT, _LE_SUP_RIGHT, _SUP_LE, _INF_LE_LEFT, _INF_LE_RIGHT,      *)
(*   _LE_INF;                                                                *)
(* . the typing of the operations on probes whose characterizing law is in   *)
(*   this part: BEAL_PC_PROBE_SUP, _INF, _FSUP, _TAP_SEQ, _TAP,              *)
(*   _SHIFT_SEQ, _SHIFT, _PULL, _TRANSFER, _RES, _PI.                        *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (all public constants of  *)
(* the probe calculus; it loads the model) and, by the needs lines below,    *)
(* the files of the model whose statements the proofs cite. The statements   *)
(* mention public constants only (beal_pc_...).                              *)
(* The proofs. 33 of the proofs use only the public definitions,             *)
(* BEAL_PC_PROBE_NORMAL and other statements of this file (laws of           *)
(* beal_pc_world_at from those of beal_pc_world_at_seq, _MAP2 from _PAIR and *)
(* _MAP, the algebraic laws from _CONST, _MAP, _MAP2 and _PI, the laws of    *)
(* inf from BEAL_PC_WORLD_HAS_ZERO and BEAL_PC_WORLD_HAS_ADD). Three proofs  *)
(* unfold definitions of the model (beal_pci_...) and use the theorems on    *)
(* the filter of charts (BEAL_PCI_WORLD_CHARTS_MONO, _CHARTS_TRUE,           *)
(* _CHARTS_AND, BEAL_PCI_WORLD_ADM_OF_FACTORS, _ADM_PAIR) and a helper lemma *)
(* of this file (beal_pc_rl_assigns_iff: a lower-case name, not a law):      *)
(* BEAL_PC_WORLD_TYPED_MONO, _ASSIGNS_ATOM, _ASSIGNS_PROD (these two from    *)
(* the laws of beal_pc_world_at and beal_pc_rl_assigns_iff). The other 53    *)
(* are proved from the statement of the model with the same name,            *)
(* BEAL_PC_... from BEAL_PCI_...: four primitive laws of                     *)
(* beal_pc_world_at_seq (BEAL_PC_WORLD_AT_SEQ_COOL_ON, _CONST, _PAIR, _PI),  *)
(* BEAL_PC_WORLD_SHIFT_SEQ_AT_SEQ, the supply laws (BEAL_PC_WORLD_HAS_CONGR, *)
(* _HAS_CONST, _HAS_ADD, _HAS_NEG, _HAS_TAP_SEQ, _HAS_SHIFT_SEQ, _HAS_PULL,  *)
(* _HAS_TRANSFER, _HAS_PI, _HAS_OF_APPROX), 8 typings (BEAL_PC_PROBE_SUP,    *)
(* _INF, _FSUP, _TAP_SEQ, _SHIFT_SEQ, _PULL, _TRANSFER, _PI), and 30 laws    *)
(* that follow from these in the model as they would here: laws of           *)
(* beal_pc_world_typed (_CONST, _OF_FACTORS, _CONGR, _MAP, _MAP2, _PI,       *)
(* _SUB), of beal_pc_world_at_seq and beal_pc_world_at (_AT_COOL,            *)
(* _AT_SEQ_CONGR, _AT_SEQ_MAP, _AT_OF_FACTORS, _AT_MAP, _AT_IXPI), of        *)
(* beal_pc_world_assigns (_ZERO, _TYPED, _MAP, _PI), of the shifted world    *)
(* (BEAL_PC_WORLD_SHIFT_SEQ, _SHIFT_SEQ_ZERO, _SHIFT_SEQ_SHIFT_SEQ,          *)
(* _SHIFT_SEQ_TYPED), BEAL_PC_PROBE_GROUPS, BEAL_PC_WORLD_HAS_ZERO,          *)
(* _HAS_SUB, _HAS_SUM, _HAS_TAP, _HAS_RES, BEAL_PC_PROBE_TAP, _SHIFT, _RES.  *)
(* 44 ARE the internal statement (BEAL_PC_RLA_CITE_TAC, below).              *)
(* BEAL_PC_WORLD_HAS_TAP_SEQ, _HAS_TAP, _HAS_TRANSFER, _HAS_PI, _HAS_RES and *)
(* BEAL_PC_PROBE_RES follow from it by rewriting with their own hypotheses   *)
(* (the internal statement has the normalization inside the equivalence;     *)
(* BEAL_PC_RLA_CITE_ASM_TAC). The typing of sup and inf and                  *)
(* BEAL_PC_WORLD_HAS_OF_APPROX use the bridges BEAL_PCI_PROBE_SUP_PRED,      *)
(* BEAL_PCI_PROBE_INF_PRED (the internal sup and inf of probes are the sup   *)
(* and inf of predicates). Every law rests on its internal statement, which  *)
(* is proved in its file of the model.                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A world of the series L is W:beal_pc_world with beal_pc_world L W; a    *)
(*   series is L:beal_series with beal_pc_series L; eventually along the net *)
(*   of the series is eventually p (FST L). Both hypotheses are in every law *)
(*   about beal_pc_world_typed, beal_pc_world_at_seq, beal_pc_world_at,      *)
(*   beal_pc_world_assigns EXCEPT those that are proved here without them:   *)
(*   BEAL_PC_WORLD_TYPED_MONO, _TYPED_CONST, _TYPED_OF_FACTORS,              *)
(*   _TYPED_CONGR, _TYPED_MAP, _ASSIGNS_ZERO,                                *)
(*   _ASSIGNS_TYPED, _SHIFT_SEQ_TYPED, _SHIFT_TYPED and the equations        *)
(*   between shifted worlds hold for EVERY W and L. The others need them:    *)
(*   the charts of a world are directed only for a world of a series (the    *)
(*   laws _PAIR, _MAP2, _PI, and what follows from them), and the laws of    *)
(*   beal_pc_world_at_seq, beal_pc_world_at, beal_pc_world_assigns rest on   *)
(*   the laws of the cost.                                                   *)
(* - beal_pc_world_typed, beal_pc_world_at_seq, beal_pc_world_at are         *)
(*   polymorphic in the type of the values: x:I->beal_pc_samples->B. A       *)
(*   family of maps is f:I->B->C, a pair of values is the HOL pair. These    *)
(*   laws have no typing hypothesis for values or maps: none is meaningful   *)
(*   at a type variable.                                                     *)
(* - beal_pc_world_assigns takes x:beal_val. The laws that only transport it *)
(*   (BEAL_PC_WORLD_ASSIGNS_ZERO, _ASSIGNS_TYPED,                            *)
(*   _ASSIGNS_MAP) have NO hypothesis beal_pc_val (carriers) x and no typing *)
(*   of f (beal_pc_world_assigns is not normalized: it holds for a value     *)
(*   that leaves the carrier at indices outside the sets of the              *)
(*   ultrafilter). Where the conclusion or one side of an equivalence needs  *)
(*   the carrier, the typing is a hypothesis (BEAL_PC_WORLD_ASSIGNS_ATOM,    *)
(*   _ASSIGNS_PROD, _ASSIGNS_PI; the proofs use it).                         *)
(* - beal_pc_world_has W P x is P W x. A probe is a normalized predicate     *)
(*   (BEAL_PC_PROBE_NORMAL): P W x implies beal_pc_world L W, the typing of  *)
(*   x and beal_pc_world_typed. So a law with a hypothesis beal_pc_world_has *)
(*   W P x needs neither beal_pc_world L W nor the typing of x; a law that   *)
(*   concludes beal_pc_world_has W P x from hypotheses that can be vacuous   *)
(*   or do not imply them has them (BEAL_PC_WORLD_HAS_CONST, _HAS_ZERO,      *)
(*   _HAS_SUM at d = {}, _HAS_TAP_SEQ, _HAS_TAP, _HAS_PI at J = {}); the     *)
(*   typing of the value is a hypothesis of an equivalence exactly when one  *)
(*   side does not imply it (BEAL_PC_WORLD_HAS_CONGR, _HAS_INF,              *)
(*   _HAS_TAP_SEQ, _HAS_TAP, _HAS_TRANSFER, _HAS_PI).                        *)
(* - 0, -x, x + x', x - x' and the sums over a finite set d of world values  *)
(*   in a family of groups are beal_pc_val_zero X, beal_pc_val_neg X x,      *)
(*   beal_pc_val_add X x x', beal_pc_val_sub X x x', beal_pc_val_sum X d x   *)
(*   (X:I->(idx)group; d:B->bool with FINITE d).                             *)
(* - Finite index sets: a finite set J:idx->bool for beal_pc_probe_pi and    *)
(*   the products of environments (values in ixpi J, components ixapp J (x i *)
(*   w) j); a finite set of ANY type for the tuples of                       *)
(*   BEAL_PC_WORLD_TYPED_PI, _AT_SEQ_PI, _AT_PI and the index sets of the    *)
(*   sums.                                                                   *)
(* - A family of additive maps is f with group_homomorphism (X i,Y i) (f i). *)
(* - A constant asymptotic quantity e is \i. e; the order of asymptotic      *)
(*   quantities is beal_asym_le.                                             *)
(* - The laws of tuples have two forms. (1) BEAL_PC_WORLD_TYPED_PI,          *)
(*   _AT_SEQ_PI, _AT_PI: x:I->beal_pc_samples->K->B and a finite set         *)
(*   J:K->bool; the tuple is \i w. RESTRICTION J (x i w) (a function on K    *)
(*   that is ARB outside J: without the restriction the left side would      *)
(*   depend on the values of x outside J). (2) BEAL_PC_WORLD_AT_IXPI: x with *)
(*   values in ixpi J (the form that fits BEAL_PC_WORLD_HAS_PI and           *)
(*   BEAL_PC_WORLD_ASSIGNS_PI); it is a statement of the model.              *)
(* - BEAL_PC_WORLD_TYPED_SUB and the same for beal_pc_world_at_seq,          *)
(*   beal_pc_world_at are for the pointwise operation of a family            *)
(*   X:I->(idx)group, which may be ANY family (no hypothesis beal_pc_groups  *)
(*   X: the proofs are instances of the laws _MAP2). For other operations    *)
(*   and value types use the laws _CONST, _MAP, _MAP2, _PI directly.         *)
(* - BEAL_PC_WORLD_TYPED_MUL, _AT_SEQ_MUL, _AT_MUL: there is no              *)
(*   multiplication of world values in the interface, so they are stated for *)
(*   an arbitrary family of binary operations m:I->B->B->B (instances of the *)
(*   laws _MAP2).                                                            *)
(* - BEAL_PC_WORLD_HAS_SUM has FINITE d.                                     *)
(* - BEAL_PC_PROBE_LE_IFF, BEAL_PC_WORLD_HAS_MONO, _HAS_SUP, _HAS_SUP_P and  *)
(*   the order laws have NO hypothesis: they are the definitions of the      *)
(*   order and the sup of predicates. BEAL_PC_WORLD_HAS_SUP_P holds also for *)
(*   d = {}: beal_pc_probe_fsup {} P is the predicate that is true           *)
(*   everywhere, which is not a probe (BEAL_PC_PROBE_FSUP needs ~(d = {})).  *)
(*   BEAL_PC_WORLD_HAS_INF has only the typing of x.                         *)
(*                                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 90 of the 113 theorems of this file are kept. *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Beal/beal_probe_calculus_saturation_samples.ml";;
needs "Beal/beal_probe_calculus_saturation_chart.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_saturation_diamond.ml";;
needs "Beal/beal_probe_calculus_saturation_typing.ml";;
needs "Beal/beal_probe_calculus_saturation_assignments.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
needs "Beal/beal_probe_calculus_probe_linear.ml";;
needs "Beal/beal_probe_calculus_probe_lattice.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
needs "Beal/beal_probe_calculus_probe_defect.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Citation of the internal statements (the model of the probe calculus). A  *)
(* public constant is the internal constant at FST L, SND L                  *)
(* (Beal/beal_probe_calculus_definitions.ml). So a public law is the         *)
(* internal statement BEAL_PCI_... once the series L is split into the pair  *)
(* (u,L) and the public definitions are unfolded, together with some         *)
(* internal definitions (at, shift, tap, ...).                               *)
(*   BEAL_PC_RLA_CITE_TAC th: the law IS the internal statement th.          *)
(*   BEAL_PC_RLA_CITE_ASM_TAC th: the law follows from th by rewriting with  *)
(*   its own hypotheses (th has the normalization, world and typing of the   *)
(*   value, inside an equivalence; the law has it as a hypothesis).          *)
(* A theorem with hypotheses is refused (MATCH_ACCEPT_TAC would pass them    *)
(* on).                                                                      *)
(* ------------------------------------------------------------------------- *)

(* public constants that are internal constants at FST L, SND L, or are      *)
(* defined from such constants                                               *)
let beal_pc_rla_pubdefs =
 [beal_pc_world; beal_pc_world_typed; beal_pc_world_at_seq;
  beal_pc_world_at; beal_pc_world_assigns; beal_pc_world_has;
  beal_pc_world_shift_seq; beal_pc_world_shift; beal_pc_probe;
  beal_pc_probe_le; beal_pc_probe_fsup; beal_pc_probe_tap_seq;
  beal_pc_probe_tap; beal_pc_probe_shift_seq; beal_pc_probe_shift;
  beal_pc_probe_pull; beal_pc_probe_transfer; beal_pc_probe_pi;
  beal_pc_probe_prod; beal_pc_probe_res];;

(* internal definitions that are unfolded as well *)
let beal_pc_rla_intdefs =
 [beal_pci_world_at; beal_pci_world_shift; beal_pci_world_has;
  beal_pci_probe_le; beal_pci_probe_fsup; beal_pci_probe_tap;
  beal_pci_probe_shift];;

let BEAL_PC_RLA_CITE_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLA_CITE_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rla_pubdefs THEN REWRITE_TAC beal_pc_rla_intdefs THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE beal_pc_rla_intdefs th);;

let BEAL_PC_RLA_CITE_ASM_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_RLA_CITE_ASM_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_rla_pubdefs THEN REWRITE_TAC beal_pc_rla_intdefs THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REWRITE_RULE beal_pc_rla_intdefs th];;

(* ------------------------------------------------------------------------- *)
(* Worlds, typing, tap supply.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_WORLD_TYPED_MONO = prove
 (`!(L:beal_series) W si sj (x:I->beal_pc_samples->B).
        beal_pc_world_typed L W si x /\ beal_cone_sector_le si sj
        ==> beal_pc_world_typed L W sj x`,
  REWRITE_TAC[beal_pc_world_typed; beal_pci_world_typed] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO; beal_pci_ctx_typed;
    EVENTUALLY_MONO; BEAL_CONE_ENV_TYPED_MONO]);;

let BEAL_PC_WORLD_AT_COOL = prove
 (`!(L:beal_series) W a b (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\
        (!r. beal_cone_temp r b <= beal_cone_temp r a)
        ==> beal_pc_world_at L W b x`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_COOL);;

let BEAL_PC_WORLD_AT_SEQ_COOL_ON = prove
 (`!(L:beal_series) W si s t (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\ beal_pc_world_typed L W si x /\
        eventually
         (\i. !r. r IN beal_cone_sector_set si
                  ==> beal_cone_temp r (t i) <= beal_cone_temp r (s i))
         (FST L)
        ==> beal_pc_world_at_seq L W t x`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_COOL_ON);;

let BEAL_PC_WORLD_AT_COOL_ON = prove
 (`!(L:beal_series) W si a b (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\ beal_pc_world_typed L W si x /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r b <= beal_cone_temp r a)
        ==> beal_pc_world_at L W b x`,
  REWRITE_TAC[beal_pc_world_at] THEN ASM_SMT_TAC[BEAL_PC_WORLD_AT_SEQ_COOL_ON;
    ALWAYS_EVENTUALLY]);;

let BEAL_PC_WORLD_TYPED_CONST = prove
 (`!(L:beal_series) W si (f:I->B).
        beal_pc_world_typed L W si (\i w. f i)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_CONST);;

let BEAL_PC_WORLD_TYPED_OF_FACTORS = prove
 (`!(L:beal_series) W si (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_world_typed L W si x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) (FST L)
        ==> beal_pc_world_typed L W si y`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_OF_FACTORS);;

let BEAL_PC_WORLD_TYPED_CONGR = prove
 (`!(L:beal_series) W si (x:I->beal_pc_samples->B) x'.
        beal_pc_world_typed L W si x /\
        eventually (\i. x i = x' i) (FST L)
        ==> beal_pc_world_typed L W si x'`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_CONGR);;

let BEAL_PC_WORLD_TYPED_MAP = prove
 (`!(L:beal_series) W si (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pc_world_typed L W si x
        ==> beal_pc_world_typed L W si (\i w. f i (x i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_MAP);;

(* map with two arguments *)
let BEAL_PC_WORLD_TYPED_MAP2 = prove
 (`!(L:beal_series) W si (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C) (f:I->B->C->D).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_typed L W si x /\ beal_pc_world_typed L W si y
        ==> beal_pc_world_typed L W si (\i w. f i (x i w) (y i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_MAP2);;

(* The law of tuples, for function-valued values: J is a finite set of any   *)
(* type K, the value is the tuple restricted to J                            *)
let BEAL_PC_WORLD_TYPED_PI = prove
 (`!(L:beal_series) W si (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J
        ==> (beal_pc_world_typed L W si (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pc_world_typed L W si (\i w. x i w j))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_PI);;

let BEAL_PC_WORLD_AT_SEQ_CONST = prove
 (`!(L:beal_series) W s (f:I->B).
        beal_pc_series L /\ beal_pc_world L W
        ==> beal_pc_world_at_seq L W s (\i w. f i)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_CONST);;

let BEAL_PC_WORLD_AT_SEQ_CONGR = prove
 (`!(L:beal_series) W s (x:I->beal_pc_samples->B) x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\
        eventually (\i. x i = x' i) (FST L)
        ==> beal_pc_world_at_seq L W s x'`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_CONGR);;

let BEAL_PC_WORLD_AT_SEQ_MAP = prove
 (`!(L:beal_series) W s (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x
        ==> beal_pc_world_at_seq L W s (\i w. f i (x i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_MAP);;

let BEAL_PC_WORLD_AT_SEQ_PAIR = prove
 (`!(L:beal_series) W s (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\ beal_pc_world_at_seq L W s y
        ==> beal_pc_world_at_seq L W s (\i w. x i w,y i w)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_PAIR);;

(* map with two arguments *)
let BEAL_PC_WORLD_AT_SEQ_MAP2 = prove
 (`!(L:beal_series) W s (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C) (f:I->B->C->D).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\ beal_pc_world_at_seq L W s y
        ==> beal_pc_world_at_seq L W s (\i w. f i (x i w) (y i w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `s:I->real^2`;
    `\(i:I) (w:beal_pc_samples). (x i w:B),(y i w:C)`;
    `\(i:I) (p:B#C). (f:I->B->C->D) i (FST p) (SND p)`]
   BEAL_PC_WORLD_AT_SEQ_MAP) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_AT_SEQ_PAIR]);;

(* The law of tuples, for function-valued values *)
let BEAL_PC_WORLD_AT_SEQ_PI = prove
 (`!(L:beal_series) W s (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J
        ==> (beal_pc_world_at_seq L W s (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pc_world_at_seq L W s (\i w. x i w j))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_SEQ_PI);;

let BEAL_PC_WORLD_AT_CONST = prove
 (`!(L:beal_series) W a (f:I->B).
        beal_pc_series L /\ beal_pc_world L W
        ==> beal_pc_world_at L W a (\i w. f i)`,
  ASM_SIMP_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_CONST]);;

let BEAL_PC_WORLD_AT_OF_FACTORS = prove
 (`!(L:beal_series) W a (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\
        eventually (\i. !w v. x i w = x i v ==> y i w = y i v) (FST L)
        ==> beal_pc_world_at L W a y`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_OF_FACTORS);;

let BEAL_PC_WORLD_AT_CONGR = prove
 (`!(L:beal_series) W a (x:I->beal_pc_samples->B) x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\
        eventually (\i. x i = x' i) (FST L)
        ==> beal_pc_world_at L W a x'`,
  ASM_SIMP_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_CONGR]);;

let BEAL_PC_WORLD_AT_MAP = prove
 (`!(L:beal_series) W a (x:I->beal_pc_samples->B) (f:I->B->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x
        ==> beal_pc_world_at L W a (\i w. f i (x i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_MAP);;

let BEAL_PC_WORLD_AT_PAIR = prove
 (`!(L:beal_series) W a (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\ beal_pc_world_at L W a y
        ==> beal_pc_world_at L W a (\i w. x i w,y i w)`,
  ASM_SMT_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_PAIR]);;

(* map with two arguments *)
let BEAL_PC_WORLD_AT_MAP2 = prove
 (`!(L:beal_series) W a (x:I->beal_pc_samples->B)
    (y:I->beal_pc_samples->C) (f:I->B->C->D).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\ beal_pc_world_at L W a y
        ==> beal_pc_world_at L W a (\i w. f i (x i w) (y i w))`,
  ASM_SMT_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_MAP2]);;

(* The law of tuples, for function-valued values *)
let BEAL_PC_WORLD_AT_PI = prove
 (`!(L:beal_series) W a (J:K->bool) (x:I->beal_pc_samples->K->B).
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J
        ==> (beal_pc_world_at L W a (\i w. RESTRICTION J (x i w)) <=>
             !j. j IN J ==> beal_pc_world_at L W a (\i w. x i w j))`,
  ASM_SIMP_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_PI]);;

(* The law of tuples, for values in the codes ixpi J of tuples *)
let BEAL_PC_WORLD_AT_IXPI = prove
 (`!(L:beal_series) W a (J:K->bool) (X:K->I->idx->bool) x.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. X j i)) x
        ==> (beal_pc_world_at L W a x <=>
             !j. j IN J
                 ==> beal_pc_world_at L W a (\i w. ixapp J (x i w) j))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_AT_IXPI);;

let BEAL_PC_WORLD_TYPED_SUB = prove
 (`!(L:beal_series) W si (X:I->(idx)group) x x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_typed L W si x /\ beal_pc_world_typed L W si x'
        ==> beal_pc_world_typed L W si (beal_pc_val_sub X x x')`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_TYPED_SUB);;

(* For any family of binary operations *)
let BEAL_PC_WORLD_TYPED_MUL = prove
 (`!(L:beal_series) W si (m:I->B->B->B) (x:I->beal_pc_samples->B) x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_typed L W si x /\ beal_pc_world_typed L W si x'
        ==> beal_pc_world_typed L W si (\i w. m i (x i w) (x' i w))`,
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC BEAL_PC_WORLD_TYPED_MAP2);;

let BEAL_PC_WORLD_AT_SEQ_SUB = prove
 (`!(L:beal_series) W s (X:I->(idx)group) x x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\ beal_pc_world_at_seq L W s x'
        ==> beal_pc_world_at_seq L W s (beal_pc_val_sub X x x')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_val_sub] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `s:I->real^2`; `x:beal_val`;
    `x':beal_val`;
    `\(i:I) a b. group_mul ((X:I->(idx)group) i) a (group_inv (X i) b)`]
   BEAL_PC_WORLD_AT_SEQ_MAP2) THEN
  REWRITE_TAC[]);;

(* For any family of binary operations *)
let BEAL_PC_WORLD_AT_SEQ_MUL = prove
 (`!(L:beal_series) W s (m:I->B->B->B) (x:I->beal_pc_samples->B) x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at_seq L W s x /\ beal_pc_world_at_seq L W s x'
        ==> beal_pc_world_at_seq L W s (\i w. m i (x i w) (x' i w))`,
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC BEAL_PC_WORLD_AT_SEQ_MAP2);;

let BEAL_PC_WORLD_AT_SUB = prove
 (`!(L:beal_series) W a (X:I->(idx)group) x x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\ beal_pc_world_at L W a x'
        ==> beal_pc_world_at L W a (beal_pc_val_sub X x x')`,
  ASM_SMT_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_SUB]);;

(* For any family of binary operations *)
let BEAL_PC_WORLD_AT_MUL = prove
 (`!(L:beal_series) W a (m:I->B->B->B) (x:I->beal_pc_samples->B) x'.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_at L W a x /\ beal_pc_world_at L W a x'
        ==> beal_pc_world_at L W a (\i w. m i (x i w) (x' i w))`,
  ASM_SMT_TAC[beal_pc_world_at; BEAL_PC_WORLD_AT_SEQ_MUL]);;

let BEAL_PC_WORLD_ASSIGNS_ZERO = prove
 (`!(L:beal_series) W A x.
        beal_pc_world_assigns L W A x
        ==> beal_pc_world_at L W (vec 0) x`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_ASSIGNS_ZERO);;

(* HELPER LEMMA (not a law: it mentions the model): beal_pc_world_assigns is *)
(* beal_pci_world_local and beal_pc_world_at at 0. Two laws of               *)
(* beal_pc_world_assigns below (_ATOM, _PROD) are proved from it, the laws   *)
(* of beal_pc_world_at and the model.                                        *)
let beal_pc_rl_assigns_iff = prove
 (`!(L:beal_series) W A x.
        beal_pc_series L /\ beal_pc_world L W
        ==> (beal_pc_world_assigns L W A x <=>
             beal_pci_world_local (FST L) (SND L) W A x /\
             beal_pc_world_at L W (vec 0) x)`,
  REWRITE_TAC[beal_pc_world_assigns; beal_pci_world_assigns;
              beal_pci_world_local; beal_pc_world_at; beal_pc_world_at_seq;
              beal_pci_world_at_seq; beal_pci_ctx_assigns] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_CHARTS_MONO;
    BEAL_PCI_WORLD_CHARTS_AND; beal_pc_world]);;

let BEAL_PC_WORLD_ASSIGNS_TYPED = prove
 (`!(L:beal_series) W A si x (f:I->idx->B).
        beal_pc_world_assigns L W A x /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L)
        ==> beal_pc_world_typed L W si (\i w. f i (x i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_ASSIGNS_TYPED);;

let BEAL_PC_WORLD_ASSIGNS_MAP = prove
 (`!(L:beal_series) W A B x f.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_assigns L W A x /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) (FST L)
        ==> beal_pc_world_assigns L W B (\i w. f i (x i w))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_ASSIGNS_MAP);;

let BEAL_PC_WORLD_ASSIGNS_ATOM = prove
 (`!(L:beal_series) W si (X:I->idx->bool) x.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_val X x
        ==> (beal_pc_world_assigns L W
               (\i. beal_cone_env_atom si (X i)) x <=>
             beal_pc_world_typed L W si x /\
             beal_pc_world_at L W (vec 0) x)`,
  ASM_SIMP_TAC[beal_pc_rl_assigns_iff; beal_pci_world_local;
    beal_pc_world_typed; beal_pci_world_typed; beal_pci_ctx_local;
    beal_pci_ctx_typed; beal_pci_chart_eval; beal_pc_val;
    BEAL_CONE_ENV_LOCAL_ATOM]);;

let BEAL_PC_WORLD_ASSIGNS_PROD = prove
 (`!(L:beal_series) W A B z.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                               (beal_cone_env_carrier (B i))) z
        ==> (beal_pc_world_assigns L W
               (\i. beal_cone_env_prod (A i) (B i)) z <=>
             beal_pc_world_assigns L W A (\i w. ixfst (z i w)) /\
             beal_pc_world_assigns L W B (\i w. ixsnd (z i w)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`;
        `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
        `A:I->beal_env`; `z:beal_val`; `\i:I. ixfst`]
       BEAL_PC_WORLD_ASSIGNS_MAP) THEN
      ASM_REWRITE_TAC[BEAL_CONE_ENV_LOCAL_FST; EVENTUALLY_TRUE];
      MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`;
        `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
        `B:I->beal_env`; `z:beal_val`; `\i:I. ixsnd`]
       BEAL_PC_WORLD_ASSIGNS_MAP) THEN
      ASM_REWRITE_TAC[BEAL_CONE_ENV_LOCAL_SND; EVENTUALLY_TRUE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_series (FST(L:beal_series),SND L) /\
    beal_pci_world (FST L) (SND L) (W:beal_pc_world)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM beal_pc_world]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pc_rl_assigns_iff; BEAL_PCI_WORLD_LOCAL_PROD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i w. ixpair (ixfst ((z:beal_val) i w)) (ixsnd (z i w)) = z i w`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `vec 0:real^2`;
    `\(i:I) (w:beal_pc_samples). ixfst ((z:beal_val) i w)`;
    `\(i:I) (w:beal_pc_samples). ixsnd ((z:beal_val) i w)`;
    `\i:I. ixpair`] BEAL_PC_WORLD_AT_MAP2) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* The index set is a finite set J of idx *)
let BEAL_PC_WORLD_ASSIGNS_PI = prove
 (`!(L:beal_series) W J (A:idx->I->beal_env) x.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J /\
        beal_pc_val (\i. ixpi J (\j. beal_cone_env_carrier (A j i))) x
        ==> (beal_pc_world_assigns L W
               (\i. beal_cone_env_pi J (\j. A j i)) x <=>
             !j. j IN J
                 ==> beal_pc_world_assigns L W (A j)
                       (\i w. ixapp J (x i w) j))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_ASSIGNS_PI);;

let BEAL_PC_WORLD_SHIFT_SEQ_ZERO = prove
 (`!W:beal_pc_world. beal_pc_world_shift_seq W (\i. vec 0) = W`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_SHIFT_SEQ_ZERO);;

let BEAL_PC_WORLD_SHIFT_ZERO = prove
 (`!W:beal_pc_world. beal_pc_world_shift W (vec 0) = W`,
  REWRITE_TAC[beal_pc_world_shift; BEAL_PC_WORLD_SHIFT_SEQ_ZERO]);;

let BEAL_PC_WORLD_SHIFT_SEQ_SHIFT_SEQ = prove
 (`!(W:beal_pc_world) s t.
        beal_pc_world_shift_seq (beal_pc_world_shift_seq W s) t =
        beal_pc_world_shift_seq W (\i. s i + t i)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_SHIFT_SEQ_SHIFT_SEQ);;

let BEAL_PC_WORLD_SHIFT_SHIFT = prove
 (`!(W:beal_pc_world) a b.
        beal_pc_world_shift (beal_pc_world_shift W a) b =
        beal_pc_world_shift W (a + b)`,
  REWRITE_TAC[beal_pc_world_shift; BEAL_PC_WORLD_SHIFT_SEQ_SHIFT_SEQ]);;

let BEAL_PC_WORLD_SHIFT_SEQ_TYPED = prove
 (`!(L:beal_series) W s si (x:I->beal_pc_samples->B).
        beal_pc_world_typed L (beal_pc_world_shift_seq W s) si x <=>
        beal_pc_world_typed L W si x`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_SHIFT_SEQ_TYPED);;

let BEAL_PC_WORLD_SHIFT_TYPED = prove
 (`!(L:beal_series) W a si (x:I->beal_pc_samples->B).
        beal_pc_world_typed L (beal_pc_world_shift W a) si x <=>
        beal_pc_world_typed L W si x`,
  REWRITE_TAC[beal_pc_world_shift; BEAL_PC_WORLD_SHIFT_SEQ_TYPED]);;

let BEAL_PC_WORLD_SHIFT_SEQ_AT_SEQ = prove
 (`!(L:beal_series) W s t (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W
        ==> (beal_pc_world_at_seq L (beal_pc_world_shift_seq W t) s x <=>
             beal_pc_world_at_seq L W (\i. s i - t i) x)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_SHIFT_SEQ_AT_SEQ);;

let BEAL_PC_WORLD_SHIFT_AT = prove
 (`!(L:beal_series) W a b (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W
        ==> (beal_pc_world_at L (beal_pc_world_shift W b) a x <=>
             beal_pc_world_at L W (a - b) x)`,
  SIMP_TAC[beal_pc_world_shift; beal_pc_world_at;
    BEAL_PC_WORLD_SHIFT_SEQ_AT_SEQ]);;

(* A shifted world is a world of the same series *)
let BEAL_PC_WORLD_SHIFT_SEQ = prove
 (`!(L:beal_series) W s.
        beal_pc_world L (beal_pc_world_shift_seq W s) <=> beal_pc_world L W`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_SHIFT_SEQ);;

let BEAL_PC_WORLD_SHIFT = prove
 (`!(L:beal_series) W a.
        beal_pc_world L (beal_pc_world_shift W a) <=> beal_pc_world L W`,
  REWRITE_TAC[beal_pc_world_shift; BEAL_PC_WORLD_SHIFT_SEQ]);;
(* ------------------------------------------------------------------------- *)
(* Worlds and probe logic.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A probe is a probe on a family of finite abelian groups *)
let BEAL_PC_PROBE_GROUPS = prove
 (`!(L:beal_series) si X P. beal_pc_probe L si X P ==> beal_pc_groups X`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_GROUPS);;

let BEAL_PC_PROBE_LE_IFF = prove
 (`!P Q:beal_probe.
        beal_pc_probe_le P Q <=>
        !W x. beal_pc_world_has W Q x ==> beal_pc_world_has W P x`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_world_has]);;

let BEAL_PC_WORLD_HAS_MONO = prove
 (`!(W:beal_pc_world) P Q x.
        beal_pc_world_has W Q x /\ beal_pc_probe_le P Q
        ==> beal_pc_world_has W P x`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_world_has] THEN MESON_TAC[]);;

let BEAL_PC_WORLD_HAS_TYPED = prove
 (`!(L:beal_series) W si X P x.
        beal_pc_probe L si X P /\ beal_pc_world_has W P x
        ==> beal_pc_world_typed L W si x`,
  REWRITE_TAC[beal_pc_world_has] THEN MESON_TAC[BEAL_PC_PROBE_NORMAL]);;

let BEAL_PC_WORLD_HAS_CONGR = prove
 (`!(L:beal_series) W si X P x x'.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_world_has W P x /\
        beal_pc_val (\i. group_carrier (X i)) x' /\
        eventually (\i. x i = x' i) (FST L)
        ==> beal_pc_world_has W P x'`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_CONGR);;

let BEAL_PC_WORLD_HAS_CONST = prove
 (`!(L:beal_series) W si X P (f:I->idx).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_probe L si X P /\ (!i. f i IN group_carrier (X i))
        ==> beal_pc_world_has W P (\i w. f i)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_CONST);;

let BEAL_PC_WORLD_HAS_ZERO = prove
 (`!(L:beal_series) W si X P.
        beal_pc_series L /\ beal_pc_world L W /\ beal_pc_probe L si X P
        ==> beal_pc_world_has W P (beal_pc_val_zero X)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_ZERO);;

let BEAL_PC_WORLD_HAS_ADD = prove
 (`!(L:beal_series) W si X P x x'.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_world_has W P x /\ beal_pc_world_has W P x'
        ==> beal_pc_world_has W P (beal_pc_val_add X x x')`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_ADD);;

let BEAL_PC_WORLD_HAS_NEG = prove
 (`!(L:beal_series) W si X P x.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_world_has W P x
        ==> beal_pc_world_has W P (beal_pc_val_neg X x)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_NEG);;

let BEAL_PC_WORLD_HAS_SUB = prove
 (`!(L:beal_series) W si X P x x'.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_world_has W P x /\ beal_pc_world_has W P x'
        ==> beal_pc_world_has W P (beal_pc_val_sub X x x')`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_SUB);;

(* d = {} gives BEAL_PC_WORLD_HAS_ZERO: the world is a hypothesis *)
let BEAL_PC_WORLD_HAS_SUM = prove
 (`!(L:beal_series) W si X P (d:B->bool) x.
        beal_pc_series L /\ beal_pc_world L W /\ beal_pc_probe L si X P /\
        FINITE d /\ (!j. j IN d ==> beal_pc_world_has W P (x j))
        ==> beal_pc_world_has W P (beal_pc_val_sum X d x)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_SUM);;

let BEAL_PC_WORLD_HAS_SUP = prove
 (`!(W:beal_pc_world) P Q x.
        beal_pc_world_has W (beal_pc_probe_sup P Q) x <=>
        beal_pc_world_has W P x /\ beal_pc_world_has W Q x`,
  REWRITE_TAC[beal_pc_world_has; beal_pc_probe_sup]);;

let BEAL_PC_WORLD_HAS_INF = prove
 (`!(X:I->(idx)group) (W:beal_pc_world) P Q x.
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pc_world_has W (beal_pc_probe_inf X P Q) x <=>
             ?y. beal_pc_world_has W P y /\
                 beal_pc_world_has W Q (beal_pc_val_sub X x y))`,
  SIMP_TAC[beal_pc_world_has; beal_pc_probe_inf]);;

(* the finite sup *)
let BEAL_PC_WORLD_HAS_SUP_P = prove
 (`!(W:beal_pc_world) (d:B->bool) P x.
        beal_pc_world_has W (beal_pc_probe_fsup d P) x <=>
        !j. j IN d ==> beal_pc_world_has W (P j) x`,
  REWRITE_TAC[beal_pc_world_has; beal_pc_probe_fsup]);;

let BEAL_PC_WORLD_HAS_TAP_SEQ = prove
 (`!(L:beal_series) W si X s x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_world L W /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pc_world_has W (beal_pc_probe_tap_seq L si X s) x <=>
             beal_pc_world_typed L W si x /\
             beal_pc_world_at_seq L W s x)`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_TAP_SEQ);;

let BEAL_PC_WORLD_HAS_TAP = prove
 (`!(L:beal_series) W si X a x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_world L W /\
        beal_pc_val (\i. group_carrier (X i)) x
        ==> (beal_pc_world_has W (beal_pc_probe_tap L si X a) x <=>
             beal_pc_world_typed L W si x /\
             beal_pc_world_at L W a x)`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_TAP);;

let BEAL_PC_WORLD_HAS_SHIFT_SEQ = prove
 (`!(L:beal_series) W si X P s x.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> (beal_pc_world_has (beal_pc_world_shift_seq W s)
               (beal_pc_probe_shift_seq L si X P s) x <=>
             beal_pc_world_has W P x)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_SHIFT_SEQ);;

let BEAL_PC_WORLD_HAS_SHIFT = prove
 (`!(L:beal_series) W si X P a x.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> (beal_pc_world_has (beal_pc_world_shift W a)
               (beal_pc_probe_shift L si X P a) x <=>
             beal_pc_world_has W P x)`,
  REWRITE_TAC[beal_pc_world_shift; beal_pc_probe_shift] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC BEAL_PC_WORLD_HAS_SHIFT_SEQ);;

(* P a probe on Y, f a family of additive maps from X i to Y i *)
let BEAL_PC_WORLD_HAS_PULL = prove
 (`!(L:beal_series) W si X Y P a f x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> (beal_pc_world_has W (beal_pc_probe_pull L si X Y P a f) x <=>
             beal_pc_world_has W (beal_pc_probe_tap L si X a) x /\
             beal_pc_world_has W P (\i w. f i (x i w)))`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_WORLD_HAS_PULL);;

(* Q a probe on Y, P a probe on X *)
let BEAL_PC_WORLD_HAS_TRANSFER = prove
 (`!(L:beal_series) W si X Y P Q f y.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_val (\i. group_carrier (Y i)) y
        ==> (beal_pc_world_has W
               (beal_pc_probe_transfer L si X Y Q f P) y <=>
             ?x. beal_pc_world_has W P x /\
                 beal_pc_world_has W Q
                   (beal_pc_val_sub Y y (\i w. f i (x i w))))`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_TRANSFER);;

let BEAL_PC_WORLD_HAS_RES = prove
 (`!(L:beal_series) W si sj X P x.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_cone_sector_le sj si
        ==> (beal_pc_world_has W (beal_pc_probe_res L si X P sj) x <=>
             beal_pc_world_typed L W sj x /\ beal_pc_world_has W P x)`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_RES);;

(* The index set is a finite set J of idx (J = {} makes the right side true: *)
(* the world is a hypothesis)                                                *)
let BEAL_PC_WORLD_HAS_PI = prove
 (`!(L:beal_series) W si J (Y:idx->I->(idx)group) Q x.
        beal_pc_series L /\ beal_pc_world L W /\ FINITE J /\
        (!j. j IN J ==> beal_pc_probe L si (Y j) (Q j)) /\
        beal_pc_val (\i. ixpi J (\j. group_carrier (Y j i))) x
        ==> (beal_pc_world_has W (beal_pc_probe_pi L si J Y Q) x <=>
             !j. j IN J
                 ==> beal_pc_world_has W (Q j) (\i w. ixapp J (x i w) j))`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_WORLD_HAS_PI);;

(* Supply is closed under approximation in defect *)
let BEAL_PC_WORLD_HAS_OF_APPROX = prove
 (`!(L:beal_series) W si X P x.
        beal_pc_series L /\ beal_pc_probe L si X P /\
        beal_pc_world_typed L W si x /\
        (!e. &0 < e
             ==> ?Q. beal_pc_probe L si X Q /\ beal_pc_world_has W Q x /\
                     beal_asym_le (FST L) (beal_pc_probe_defect L si X P Q)
                                    (\i. e))
        ==> beal_pc_world_has W P x`,
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(I)net`; `L:I->beal_pm`] THEN
  REWRITE_TAC[beal_pc_probe; beal_pc_world_typed; beal_pc_world_has;
              beal_pc_probe_defect; beal_pc_probe_len; beal_pc_probe_sup] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[beal_pci_world_has]
    BEAL_PCI_WORLD_HAS_OF_APPROX) THEN
  MAP_EVERY EXISTS_TAC
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SIMP_TAC[beal_pci_probe_defect; BEAL_PCI_PROBE_SUP_PRED]);;

(* ------------------------------------------------------------------------- *)
(* The lattice of probes. The order, sup and inf are those of the            *)
(* predicates, so the order laws and the laws of sup are predicate logic;    *)
(* the laws of inf need the group laws of the supply.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_PROBE_LE_REFL = prove
 (`!P:beal_probe. beal_pc_probe_le P P`,
  REWRITE_TAC[beal_pc_probe_le]);;

let BEAL_PC_PROBE_LE_TRANS = prove
 (`!P Q R:beal_probe.
        beal_pc_probe_le P Q /\ beal_pc_probe_le Q R ==> beal_pc_probe_le P R`,
  REWRITE_TAC[beal_pc_probe_le] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_LE_ANTISYM = prove
 (`!P Q:beal_probe.
        beal_pc_probe_le P Q /\ beal_pc_probe_le Q P ==> P = Q`,
  REWRITE_TAC[beal_pc_probe_le; FUN_EQ_THM] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_LE_SUP_LEFT = prove
 (`!P Q:beal_probe. beal_pc_probe_le P (beal_pc_probe_sup P Q)`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup] THEN SIMP_TAC[]);;

let BEAL_PC_PROBE_LE_SUP_RIGHT = prove
 (`!P Q:beal_probe. beal_pc_probe_le Q (beal_pc_probe_sup P Q)`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup] THEN SIMP_TAC[]);;

let BEAL_PC_PROBE_SUP_LE = prove
 (`!P Q R:beal_probe.
        beal_pc_probe_le P R /\ beal_pc_probe_le Q R
        ==> beal_pc_probe_le (beal_pc_probe_sup P Q) R`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_sup] THEN MESON_TAC[]);;

let BEAL_PC_PROBE_INF_LE_LEFT = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_le (beal_pc_probe_inf X P Q) P`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_inf] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `x:beal_val` THEN
  SUBGOAL_THEN `beal_pc_val_sub X (x:beal_val) x = beal_pc_val_zero X`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_val_sub; beal_pc_val_zero; FUN_EQ_THM; GROUP_MUL_RINV;
     beal_pc_val];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ZERO; beal_pc_world_has]]);;

let BEAL_PC_PROBE_INF_LE_RIGHT = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe_le (beal_pc_probe_inf X P Q) Q`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_inf] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `Q:beal_probe`;
    `W:beal_pc_world`; `x:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `beal_pc_val_zero X:beal_val` THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_PC_WORLD_HAS_ZERO) THEN
    ASM_REWRITE_TAC[beal_pc_world_has];
    SUBGOAL_THEN
     `beal_pc_val_sub X (x:beal_val) (beal_pc_val_zero X) = x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[beal_pc_val_sub; beal_pc_val_zero; FUN_EQ_THM; GROUP_INV_ID;
      GROUP_MUL_RID; beal_pc_val]]);;

let BEAL_PC_PROBE_LE_INF = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
        beal_pc_probe L si X R /\
        beal_pc_probe_le R P /\ beal_pc_probe_le R Q
        ==> beal_pc_probe_le R (beal_pc_probe_inf X P Q)`,
  REWRITE_TAC[beal_pc_probe_le; beal_pc_probe_inf] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:beal_val` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `x:beal_val = beal_pc_val_add X (beal_pc_val_sub X x y) y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`; `P:beal_probe`;
      `W:beal_pc_world`; `y:beal_val`] BEAL_PC_PROBE_NORMAL) THEN
    ASM_SMT_TAC[beal_pc_val; beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM;
      GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_ADD; beal_pc_world_has]]);;

(* ------------------------------------------------------------------------- *)
(* The typing of the operations on probes whose characterizing law is in     *)
(* this part.                                                                *)
(* ------------------------------------------------------------------------- *)

(* the sup of two probes on X is a probe on X *)
let BEAL_PC_PROBE_SUP = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe L si X (beal_pc_probe_sup P Q)`,
  ASM_SMT_TAC[beal_pc_probe; beal_pc_probe_sup;
    BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_SUP]);;

(* the inf of two probes on X is a probe on X *)
let BEAL_PC_PROBE_INF = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pc_probe L si X (beal_pc_probe_inf X P Q)`,
  ASM_SMT_TAC[beal_pc_probe; beal_pc_probe_inf;
    BEAL_PCI_PROBE_INF_PRED; BEAL_PCI_PROBE_INF]);;

(* the finite sup is a probe (d not empty) *)
let BEAL_PC_PROBE_FSUP = prove
 (`!(L:beal_series) si X (d:B->bool) P.
        beal_pc_series L /\ FINITE d /\ ~(d = {}) /\
        (!j. j IN d ==> beal_pc_probe L si X (P j))
        ==> beal_pc_probe L si X (beal_pc_probe_fsup d P)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_FSUP);;

(* the tap at a sequence s is a probe on X *)
let BEAL_PC_PROBE_TAP_SEQ = prove
 (`!(L:beal_series) si X s.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_probe L si X (beal_pc_probe_tap_seq L si X s)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_TAP_SEQ);;

(* the tap at a is a probe on X *)
let BEAL_PC_PROBE_TAP = prove
 (`!(L:beal_series) si X a.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_probe L si X (beal_pc_probe_tap L si X a)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_TAP);;

(* a probe shifted by a sequence s is a probe *)
let BEAL_PC_PROBE_SHIFT_SEQ = prove
 (`!(L:beal_series) si X P s.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe L si X (beal_pc_probe_shift_seq L si X P s)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_SHIFT_SEQ);;

(* a probe shifted by a is a probe *)
let BEAL_PC_PROBE_SHIFT = prove
 (`!(L:beal_series) si X P a.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe L si X (beal_pc_probe_shift L si X P a)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_SHIFT);;

(* P a probe on Y, f i additive from X i to Y i: the pull is a probe on X *)
let BEAL_PC_PROBE_PULL = prove
 (`!(L:beal_series) si X Y P a f.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L si Y P /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe L si X (beal_pc_probe_pull L si X Y P a f)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_PULL);;

(* P a probe on X, Q a probe on Y: the transfer is a probe on Y *)
let BEAL_PC_PROBE_TRANSFER = prove
 (`!(L:beal_series) si X Y P Q f.
        beal_pc_series L /\
        beal_pc_probe L si X P /\ beal_pc_probe L si Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i))
        ==> beal_pc_probe L si Y (beal_pc_probe_transfer L si X Y Q f P)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_TRANSFER);;

(* beal_pc_probe_res of a probe is a probe at the sector sj, for every sj *)
let BEAL_PC_PROBE_RES = prove
 (`!(L:beal_series) si sj X P.
        beal_pc_series L /\ beal_pc_probe L si X P
        ==> beal_pc_probe L sj X (beal_pc_probe_res L si X P sj)`,
  BEAL_PC_RLA_CITE_ASM_TAC BEAL_PCI_PROBE_RES);;

(* the product of the probes Q j, j in J, is a probe on the tuples *)
let BEAL_PC_PROBE_PI = prove
 (`!(L:beal_series) si J (Y:idx->I->(idx)group) Q.
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_probe L si (Y j) (Q j))
        ==> beal_pc_probe L si (\i. beal_ix_pi_group J (\j. Y j i))
                          (beal_pc_probe_pi L si J Y Q)`,
  BEAL_PC_RLA_CITE_TAC BEAL_PCI_PROBE_PI);;

type_invention_error := false;;
