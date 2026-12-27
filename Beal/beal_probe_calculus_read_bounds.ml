(* ========================================================================= *)
(* The internal model of the probe calculus: the base context, the cost of   *)
(* a reading, the universal bound and the bound between readings.            *)
(*                                                                           *)
(*   beal_pci_ctx_base L A              the base context: the letter tapped  *)
(*                                      at zero                              *)
(*   beal_pci_read_cost u L A R         the cost of the reading R: its       *)
(*                                      evaluation in the base context       *)
(*   beal_pci_read_ub u L A R S d       the universal bound: in every        *)
(*                                      context that assigns a value, the    *)
(*                                      evaluation of R is at most that of   *)
(*                                      S plus d                             *)
(*   beal_pci_read_bound u L A R S d    the bound: for every reading T the   *)
(*                                      cost of the sup of R and T is at     *)
(*                                      most that of S and T plus d          *)
(*                                                                           *)
(* The theorems on them, BEAL_PCI_...:                                       *)
(*   _CTX_PRICE_BASE          by the cost law BEAL_CONE_COSTS_COST_TAP_ZERO  *)
(*   _CTX_ASSIGNS_BASE        from BEAL_PCI_CTX_AT_BODY                      *)
(*   _READ_COST_BOT           from BEAL_PCI_CTX_EVAL_BOT                     *)
(*   _READ_COST_MONO          from BEAL_PCI_CTX_EVAL_MONO                    *)
(*   _READ_COST_NONNEG        from BEAL_PCI_CTX_EVAL_NONNEG                  *)
(*   _READ_LE_IFF_UB_ZERO     BEAL_PCI_CTX_EVAL_MONO,                        *)
(*                            BEAL_PCI_READ_LE_OF_EVAL                       *)
(*   _READ_UB_COST            from BEAL_PCI_CTX_ASSIGNS_BASE                 *)
(*   _READ_UB_ZERO                                                           *)
(*   _READ_UB_REFL            no typing hypothesis                           *)
(*   _READ_UB_TRANS           no typing hypothesis                           *)
(*   _READ_UB_WEAKEN          no typing hypothesis                           *)
(*   _READ_UB_SUP_LEFT        from BEAL_PCI_CTX_EVAL_SUP                     *)
(*   _READ_UB_SUP_RIGHT       from BEAL_PCI_READ_UB_SUP_LEFT                 *)
(*   _READ_UB_SUP                                                            *)
(*   _READ_UB_BOUND                                                          *)
(*   _READ_BOUND_ZERO                                                        *)
(*   _READ_BOUND_TRANS        no typing hypothesis                           *)
(*   _READ_BOUND_MONO                                                        *)
(* and two more:                                                             *)
(* - BEAL_PCI_CTX_BASE_CLAUSES: the components of the base context (an       *)
(*   unfolding clause);                                                      *)
(* - BEAL_PCI_CTX_BASE: the base context is a context, on the carriers of A  *)
(*   (the bodies separate by BEAL_CONE_BODY_SEP_TAP).                        *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the header of                                   *)
(* Beal/beal_probe_calculus_raw_probes.ml. beal_pci_read_ub quantifies over  *)
(* the contexts on subsets of idx (THE UNIVERSE there). beal_pci_read_cost   *)
(* is a representative I->real; beal_pci_read_ub and beal_pci_read_bound     *)
(* are stated with beal_asym_le u.                                           *)
(* - Asymptotic arguments: 0 is \i. &0; d + e is \i. d i + e i.              *)
(* - The sup and the bot are the INTERNAL ones of                            *)
(*   Beal/beal_probe_calculus_read_logic.ml (beal_pci_read_sup u L A R S,    *)
(*   beal_pci_read_bot u L A); for readings they are the operations on       *)
(*   predicates (BEAL_PCI_READ_SUP_PRED, _BOT_PRED), which is how the public *)
(*   laws follow.                                                            *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_read u L A R   *)
(*   for every reading; beal_pc_envs A where no reading carries it.          *)
(* - The definition beal_pci_read_bound binds a variable named T (a HOL      *)
(*   constant): after unfolding it use X_GEN_TAC with another name, as the   *)
(*   proofs here do. A third reading is tt or U in the statements.           *)
(* - _READ_UB_REFL, _READ_UB_TRANS, _READ_UB_WEAKEN, _READ_BOUND_TRANS have  *)
(*   NO typing hypothesis: they are proved from the definitions of the two   *)
(*   bounds and the arithmetic of asymptotic values, for arbitrary           *)
(*   predicates.                                                             *)
(*                                                                           *)
(* The cost laws. No statement of this file mentions them. One proof uses a  *)
(* law: that of BEAL_PCI_CTX_PRICE_BASE uses BEAL_CONE_COSTS_COST_TAP_ZERO.  *)
(* So this file has the needs line of Beal/beal_cone.ml (which               *)
(* Beal/beal_probe_calculus_free_probes.ml below loads already).             *)
(* Inputs: Beal/beal_probe_calculus_read_evaluation.ml, Beal/beal_cone.ml    *)
(* (the cost laws). The proofs use BEAL_PCI_CTX_AT_BODY,                     *)
(* BEAL_PCI_CTX_ASSIGNS_EXT (Beal/beal_probe_calculus_free_probes.ml) and    *)
(* the theorems of Beal/beal_probe_calculus_read_evaluation.ml and           *)
(* Beal/beal_probe_calculus_read_logic.ml.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 39 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_evaluation.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The base context, costs, bounds.                                          *)
(* ------------------------------------------------------------------------- *)

(* The base context: the letter tapped at zero *)
let beal_pci_ctx_base = new_definition
 `beal_pci_ctx_base (L:I->beal_pm) (A:I->beal_env) =
    (A,(\i. beal_cone_body_tap (L i) (beal_cone_env_carrier (A i)) (vec 0)
              (\x:idx. x)))`;;

let beal_pci_read_cost = new_definition
 `beal_pci_read_cost (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                    (R:beal_probe) =
    beal_pci_ctx_eval u L (beal_pci_ctx_base L A) A R (\i x. x)`;;

(* The universal bound *)
let beal_pci_read_ub = new_definition
 `beal_pci_read_ub (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                  (R:beal_probe) (S:beal_probe) (d:I->real) <=>
    !G x. beal_pci_ctx u L G /\
          (!i c. c IN beal_pci_ctx_car G i
                 ==> x i c IN beal_cone_env_carrier (A i)) /\
          beal_pci_ctx_assigns u L G A x
          ==> beal_asym_le u (beal_pci_ctx_eval u L G A R x)
                             (\i. beal_pci_ctx_eval u L G A S x i + d i)`;;

(* The bound between readings *)
let beal_pci_read_bound = new_definition
 `beal_pci_read_bound (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                     (R:beal_probe) (S:beal_probe) (d:I->real) <=>
    !T. beal_pci_read u L A T
        ==> beal_asym_le u
              (beal_pci_read_cost u L A (beal_pci_read_sup u L A R T))
              (\i. beal_pci_read_cost u L A (beal_pci_read_sup u L A S T) i +
                   d i)`;;

(* ------------------------------------------------------------------------- *)
(* Typing: the base context is a context, on the carriers of A (the bodies   *)
(* separate by BEAL_CONE_BODY_SEP_TAP).                                      *)
(* ------------------------------------------------------------------------- *)

(* The components of the base context (unfolding clauses) *)
let BEAL_PCI_CTX_BASE_CLAUSES = prove
 (`!(L:I->beal_pm) A.
        beal_pci_ctx_env (beal_pci_ctx_base L A) = A /\
        beal_pci_ctx_body (beal_pci_ctx_base L A) =
        (\i. beal_cone_body_tap (L i) (beal_cone_env_carrier (A i)) (vec 0)
               (\x:idx. x)) /\
        beal_pci_ctx_car (beal_pci_ctx_base L A) =
        (\i. beal_cone_env_carrier (A i))`,
  REWRITE_TAC[beal_pci_ctx_base; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car]);;

let BEAL_PCI_CTX_BASE = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_ctx u L (beal_pci_ctx_base L A) /\
            beal_pci_ctx_car (beal_pci_ctx_base L A) =
            (\i. beal_cone_env_carrier (A i))`,
  ASM_SIMP_TAC[BEAL_PC_SERIES_PAIR; beal_pc_envs; beal_pci_ctx;
    beal_pci_ctx_car; beal_pci_ctx_body; beal_pci_ctx_base; BEAL_CONE_BODY_TAP;
    ALWAYS_EVENTUALLY; BEAL_CONE_BODY_SEP_TAP]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the cost and of the two bounds.                               *)
(* ------------------------------------------------------------------------- *)

(* By the cost law BEAL_CONE_COSTS_COST_TAP_ZERO the price of the base       *)
(* context is 0 at every index                                               *)
let BEAL_PCI_CTX_PRICE_BASE = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_asym_eq u (beal_pci_ctx_price L (beal_pci_ctx_base L A))
                           (\i. &0)`,
  ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; beal_pc_envs; beal_pci_ctx_price;
    beal_pci_ctx_car; beal_pci_ctx_body; beal_pci_ctx_env; beal_pci_ctx_base;
    FUN_EQ_THM; BEAL_CONE_COSTS_COST_TAP_ZERO; BEAL_ASYM_EQ_REFL]);;

let BEAL_PCI_CTX_ASSIGNS_BASE = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_ctx_assigns u L (beal_pci_ctx_base L A) A (\i x. x)`,
  ASM_SMT_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local;
    BEAL_PCI_CTX_BASE_CLAUSES; ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_ID;
    BEAL_PCI_CTX_AT_BODY; BEAL_PCI_CTX_BASE; BEAL_PC_SERIES_PAIR; beal_pc_envs;
    BEAL_CONE_BODY_TAP_ADD_SELF]);;

let BEAL_PCI_READ_COST_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_asym_eq u
              (beal_pci_read_cost u L A (beal_pci_read_bot u L A)) (\i. &0)`,
  ASM_SMT_TAC[beal_pci_read_cost; BEAL_PCI_CTX_EVAL_BOT; BEAL_PCI_CTX_BASE;
    BEAL_PCI_CTX_ASSIGNS_BASE]);;

let BEAL_PCI_READ_COST_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read_le R S
        ==> beal_asym_le u (beal_pci_read_cost u L A R)
                           (beal_pci_read_cost u L A S)`,
  ASM_SMT_TAC[beal_pci_read_cost; BEAL_PCI_CTX_EVAL_MONO; BEAL_PCI_READ_ENVS;
    BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE]);;

let BEAL_PCI_READ_COST_NONNEG = prove
 (`!(u:(I)net) (L:I->beal_pm) A R.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> beal_asym_le u (\i. &0) (beal_pci_read_cost u L A R)`,
  ASM_SMT_TAC[beal_pci_read_cost; BEAL_PCI_CTX_EVAL_NONNEG; BEAL_PCI_READ_ENVS;
    BEAL_PCI_CTX_BASE]);;

let BEAL_PCI_READ_LE_IFF_UB_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S
        ==> (beal_pci_read_le R S <=> beal_pci_read_ub u L A R S (\i. &0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_read_ub; REAL_ADD_RID; ETA_AX] THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_EVAL_MONO];
    DISCH_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_LE_OF_EVAL THEN
    MAP_EVERY EXISTS_TAC [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_PCI_READ_UB_COST = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read_ub u L A R S d
        ==> beal_asym_le u (beal_pci_read_cost u L A R)
                           (\i. beal_pci_read_cost u L A S i + d i)`,
  ASM_SIMP_TAC[beal_pci_read_cost; BEAL_PCI_READ_ENVS; beal_pci_read_ub;
    BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE]);;

let BEAL_PCI_READ_UB_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read_le R S
        ==> beal_pci_read_ub u L A R S (\i. &0)`,
  MESON_TAC[BEAL_PCI_READ_LE_IFF_UB_ZERO]);;

(* From the definition of beal_pci_read_ub, for any R *)
let BEAL_PCI_READ_UB_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) A R. beal_pci_read_ub u L A R R (\i. &0)`,
  REWRITE_TAC[beal_pci_read_ub; REAL_ADD_RID; ETA_AX; BEAL_ASYM_LE_REFL]);;

(* From the definition of beal_pci_read_ub, for any R, S, tt *)
let BEAL_PCI_READ_UB_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S tt d e.
        beal_pci_read_ub u L A R S d /\ beal_pci_read_ub u L A S tt e
        ==> beal_pci_read_ub u L A R tt (\i. d i + e i)`,
  REWRITE_TAC[beal_pci_read_ub] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:beal_pci_ctx`; `x:I->idx->idx`])) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* From the definition of beal_pci_read_ub *)
let BEAL_PCI_READ_UB_WEAKEN = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S d e.
        beal_pci_read_ub u L A R S d /\ beal_asym_le u d e
        ==> beal_pci_read_ub u L A R S e`,
  REWRITE_TAC[beal_pci_read_ub] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_READ_UB_SUP_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S tt d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A tt /\ beal_pci_read_ub u L A R S d
        ==> beal_pci_read_ub u L A (beal_pci_read_sup u L A tt R)
                                   (beal_pci_read_sup u L A tt S) d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `tt:beal_probe`; `R:beal_probe`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_SUP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `tt:beal_probe`; `S:beal_probe`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_SUP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A tt`; `x:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A tt`; `x:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST_EXT) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_REP] THEN
  ABBREV_TAC
   `H = beal_pci_ctx_request (L:I->beal_pm) G
          (beal_pci_read_rep (u:(I)net) L A tt) x` THEN
  DISCH_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`H:beal_pci_ctx`; `\i z. (x:I->idx->idx) i (ixfst z)`] o
   GEN_REWRITE_RULE I [beal_pci_read_ub]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
      ASM_SMT_TAC[BEAL_PCI_CTX_ASSIGNS_EXT]];
    DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_PCI_READ_UB_SUP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S tt d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A tt /\ beal_pci_read_ub u L A R S d
        ==> beal_pci_read_ub u L A (beal_pci_read_sup u L A R tt)
                                   (beal_pci_read_sup u L A S tt) d`,
  ASM_SMT_TAC[BEAL_PCI_READ_SUP_SYM; BEAL_PCI_READ_UB_SUP_LEFT]);;

let BEAL_PCI_READ_UB_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S R' S' d e.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A R' /\ beal_pci_read u L A S' /\
        beal_pci_read_ub u L A R S d /\ beal_pci_read_ub u L A R' S' e
        ==> beal_pci_read_ub u L A (beal_pci_read_sup u L A R R')
                                   (beal_pci_read_sup u L A S S')
                                   (\i. d i + e i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_UB_TRANS THEN
  EXISTS_TAC `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) A S R'` THEN
  ASM_SMT_TAC[BEAL_PCI_READ_UB_SUP_RIGHT; BEAL_PCI_READ_UB_SUP_LEFT]);;

let BEAL_PCI_READ_UB_BOUND = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read_ub u L A R S d
        ==> beal_pci_read_bound u L A R S d`,
  ASM_SIMP_TAC[beal_pci_read_bound; BEAL_PCI_READ_UB_COST; BEAL_PCI_READ_SUP;
    BEAL_PCI_READ_UB_SUP_RIGHT]);;

let BEAL_PCI_READ_BOUND_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read_le R S
        ==> beal_pci_read_bound u L A R S (\i. &0)`,
  ASM_SMT_TAC[BEAL_PCI_READ_UB_BOUND; BEAL_PCI_READ_UB_ZERO]);;

(* From the definition of beal_pci_read_bound, for any R, S, tt *)
let BEAL_PCI_READ_BOUND_TRANS = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S tt d e.
        beal_pci_read_bound u L A R S d /\ beal_pci_read_bound u L A S tt e
        ==> beal_pci_read_bound u L A R tt (\i. d i + e i)`,
  REWRITE_TAC[beal_pci_read_bound] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `U:beal_probe` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `U:beal_probe`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_READ_BOUND_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S R' S' d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A R' /\ beal_pci_read u L A S' /\
        beal_pci_read_bound u L A R S d /\
        beal_pci_read_le R' R /\ beal_pci_read_le S S'
        ==> beal_pci_read_bound u L A R' S' d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `R':beal_probe`; `R:beal_probe`]
        BEAL_PCI_READ_BOUND_ZERO) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `S:beal_probe`; `S':beal_probe`]
        BEAL_PCI_READ_BOUND_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `R:beal_probe`; `S:beal_probe`; `S':beal_probe`;
                 `d:I->real`; `\i:I. &0`] BEAL_PCI_READ_BOUND_TRANS) THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; ETA_AX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `R':beal_probe`; `R:beal_probe`; `S':beal_probe`;
                 `\i:I. &0`; `d:I->real`] BEAL_PCI_READ_BOUND_TRANS) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; ETA_AX]);;

type_invention_error := false;;
