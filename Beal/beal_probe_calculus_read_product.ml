(* ========================================================================= *)
(* Readings on a product of environments (left, right, the grid); costs of   *)
(* products and of finite products.                                          *)
(*                                                                           *)
(*   beal_pci_grid x y              the map of pairs with components x, y    *)
(*   beal_pci_read_left u L A B R   R, a reading on A, pulled back to the    *)
(*                                  product of A and B along ixfst           *)
(*   beal_pci_read_right u L A B S  S, a reading on B, pulled back to it     *)
(*                                  along ixsnd                              *)
(*   beal_pci_request_pi L J p      the product of the requests p j, j in J  *)
(*                                                                           *)
(* The theorems: BEAL_PCI_REQUEST_PI_CLAUSES (the three components of the    *)
(* product request, projections folded: rewrite with it, not with the        *)
(* definition); BEAL_PCI_REQUEST_PI (the product of requests is a request on *)
(* the tuples; from BEAL_PCI_RAW_PI of                                       *)
(* Beal/beal_probe_calculus_constructors.ml); BEAL_PCI_READ_LEFT,            *)
(* BEAL_PCI_READ_RIGHT (the typing of the two readings; BEAL_PCI_READ_COMAP  *)
(* of Beal/beal_probe_calculus_read_comap.ml is the typing of                *)
(* beal_pci_read_comap);                                                     *)
(* BEAL_PCI_CTX_EVAL_AGREE (the evaluation depends on the map only on the    *)
(* carriers of the context; from BEAL_PCI_CTX_INC_CONGR: the grid of two     *)
(* identity maps and the identity agree on the pairs only, which             *)
(* BEAL_PCI_READ_COST_ON_PROD and the cost law after it use); then           *)
(* BEAL_PCI_CTX_ASSIGNS_PROD, BEAL_PCI_CTX_BASE_PROD,                        *)
(* BEAL_PCI_CTX_EVAL_LEFT, _EVAL_SUP_RIGHT, _EVAL_PROD,                      *)
(* BEAL_PCI_READ_COST_ON_PROD, _COST_PROD,                                   *)
(* BEAL_PCI_CTX_BASE_PI, BEAL_PCI_READ_SUP_PI, BEAL_PCI_READ_COST_PI.        *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - beal_pci_read_left, beal_pci_read_right are the internal ones; the      *)
(*   public ones are defined from the public comap in                        *)
(*   Beal/beal_probe_calculus_definitions.ml and unfold to these.            *)
(* - The sup and the finite sup in the statements are the INTERNAL ones      *)
(*   (beal_pci_read_sup u L A R S, beal_pci_read_fsup u L A d R); the public *)
(*   laws have the operations on predicates and follow with the bridges      *)
(*   BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED of                       *)
(*   Beal/beal_probe_calculus_read_logic.ml.                                 *)
(* - Typing in the statements (as in                                         *)
(*   Beal/beal_probe_calculus_read_evaluation.ml): beal_pc_series (u,L);     *)
(*   beal_pci_ctx u L G for every context (G, H); beal_pci_read u L A R for  *)
(*   every reading; beal_pc_envs A where no reading carries the finiteness   *)
(*   and nonemptiness of the carriers; the maps x, y are typed on the        *)
(*   carriers of their contexts at every index. A third reading is tt (T is  *)
(*   a HOL constant).                                                        *)
(* - The index set of the finite products is a finite set J of idx; the      *)
(*   family A is A:idx->I->beal_env, used on J only; tuples are codes in     *)
(*   ixpi J, the projection is \i x. ixapp J x j, the sum is sum J.          *)
(* - BEAL_PCI_CTX_BASE_PROD, BEAL_PCI_CTX_BASE_PI: equations of contexts are *)
(*   equations of the pairs (environments, bodies); they need the price      *)
(*   models at every index and finite carriers (beal_pc_series,              *)
(*   beal_pc_envs).                                                          *)
(* - BEAL_PCI_READ_SUP_PI, BEAL_PCI_READ_COST_PI at J = {}: the finite sup   *)
(*   is the bottom and the product request is on the one-point group; both   *)
(*   sides of BEAL_PCI_READ_SUP_PI are normalized predicates, so the         *)
(*   equation is meaningful there.                                           *)
(* - BEAL_PCI_CTX_EVAL_SUP_RIGHT: beal_pc_envs A is explicit (it follows     *)
(*   from the reading on the product).                                       *)
(*                                                                           *)
(* The proofs. BEAL_PCI_READ_COST_PROD is proved                             *)
(* from BEAL_PCI_READ_COST_ON_PROD, the evaluation laws of this file at the  *)
(* two base contexts, BEAL_PCI_CTX_ASSIGNS_BASE and BEAL_PCI_CTX_BASE of     *)
(* Beal/beal_probe_calculus_read_bounds.ml. BEAL_PCI_CTX_BASE_PROD and       *)
(* BEAL_PCI_CTX_BASE_PI are exact equalities of the pairs: the bodies agree  *)
(* by BEAL_CONE_BODY_COMAP_TAP, BEAL_CONE_BODY_TAP_PAIR,                     *)
(* BEAL_CONE_BODY_TAP_CONGR and BEAL_PCI_TAP_IXPI.                           *)
(* BEAL_PCI_CTX_EVAL_SUP_RIGHT needs no BEAL_PCI_READ_COMAP_MK:              *)
(* beal_pci_read_right is by definition the reading of the pulled back       *)
(* request. BEAL_PCI_READ_SUP_PI is BEAL_PCI_READ_EXT with                   *)
(* BEAL_PCI_WORLD_SEES_FINSET_SUP, BEAL_PCI_WORLD_SEES_COMAP,                *)
(* BEAL_PCI_WORLD_SUPPLIES_PI, BEAL_PCI_WORLD_ASSIGNS_PI and holds at J = {} *)
(* without a case distinction.                                               *)
(* Auxiliary: the lemmas BEAL_PCI_READ_PRODUCT_ENVS_PROD, _ENVS_PI (products *)
(* of families of environments with finite nonempty carriers),               *)
(* _LOCAL_APP (the projection of a finite product of environments is local), *)
(* and the proof tools beal_pci_read_product_asym_tac                        *)
(* (BEAL_ASYM_LINARITH_TAC on the asymptotic assumptions after unfolding and *)
(* renaming the bound variables by the height of their abstraction, so that  *)
(* alpha-equivalent terms are identical) and beal_pci_read_product_cost_tac  *)
(* (the last step of the cost laws).                                         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_read_comap.ml.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_comap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_pci_grid = new_definition
 `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx) =
    \i z. ixpair (x i (ixfst z)) (y i (ixsnd z))`;;

(* A reading on A, on B, as a reading on the product of A and B *)
let beal_pci_read_left = new_definition
 `beal_pci_read_left (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                    (B:I->beal_env) (R:beal_probe) =
    beal_pci_read_comap u L A (\i. beal_cone_env_prod (A i) (B i)) R
                       (\i. ixfst)`;;

let beal_pci_read_right = new_definition
 `beal_pci_read_right (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                     (B:I->beal_env) (S:beal_probe) =
    beal_pci_read_comap u L B (\i. beal_cone_env_prod (A i) (B i)) S
                       (\i. ixsnd)`;;

let beal_pci_request_pi = new_definition
 `beal_pci_request_pi (L:I->beal_pm) (J:idx->bool)
                     (p:idx->beal_pci_request) =
    ((\i. beal_ix_pi_group J (\j. beal_pci_request_grp (p j) i)),
     beal_pci_raw_pi L J (\j. beal_pci_request_grp (p j))
                        (\j. beal_pci_request_raw (p j)),
     (\i x. ixfun J (\j. beal_pci_request_fun (p j) i (ixapp J x j))))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses and typing.                                             *)
(* ------------------------------------------------------------------------- *)

(* The components of the product request, projections folded *)
let BEAL_PCI_REQUEST_PI_CLAUSES = prove
 (`(!(L:I->beal_pm) J p.
        beal_pci_request_grp (beal_pci_request_pi L J p) =
        (\i. beal_ix_pi_group J (\j. beal_pci_request_grp (p j) i))) /\
   (!(L:I->beal_pm) J p.
        beal_pci_request_raw (beal_pci_request_pi L J p) =
        beal_pci_raw_pi L J (\j. beal_pci_request_grp (p j))
                            (\j. beal_pci_request_raw (p j))) /\
   (!(L:I->beal_pm) J p.
        beal_pci_request_fun (beal_pci_request_pi L J p) =
        (\i x. ixfun J (\j. beal_pci_request_fun (p j) i (ixapp J x j))))`,
  REWRITE_TAC[beal_pci_request_pi; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

(* The product of requests is a request on the tuples *)
let BEAL_PCI_REQUEST_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J (X:idx->I->idx->bool) p.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_request u L (X j) (p j))
        ==> beal_pci_request u L (\i. ixpi J (\j. X j i))
                             (beal_pci_request_pi L J p)`,
  ASM_SIMP_TAC[beal_pci_request; BEAL_PCI_REQUEST_PI_CLAUSES; BEAL_PCI_RAW_PI;
    BEAL_IX_PI_GROUP; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI]);;

(* beal_pci_read_left and beal_pci_read_right of a reading are readings on   *)
(* the product                                                               *)
let BEAL_PCI_READ_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R.
        beal_pci_read u L A R /\ beal_pc_envs B
        ==> beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i))
                          (beal_pci_read_left u L A B R)`,
  ASM_SMT_TAC[beal_pci_read_left; BEAL_PCI_READ_COMAP; BEAL_PCI_READ_ENVS; beal_pc_envs;
    BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPROD_FST_SND]);;

let BEAL_PCI_READ_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) A B S.
        beal_pc_envs A /\ beal_pci_read u L B S
        ==> beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i))
                          (beal_pci_read_right u L A B S)`,
  ASM_SMT_TAC[beal_pci_read_right; BEAL_PCI_READ_COMAP; BEAL_PCI_READ_ENVS;
    beal_pc_envs; BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPROD_FST_SND]);;

(* The evaluation of a reading depends on the map only on the carriers of    *)
(* the context (used for the grid of two identity maps in                    *)
(* BEAL_PCI_READ_COST_ON_PROD)                                               *)
let BEAL_PCI_CTX_EVAL_AGREE = prove
 (`!(u:(I)net) (L:I->beal_pm) G A R x x'.
        eventually (\i. !c. c IN beal_pci_ctx_car G i ==> x i c = x' i c) u
        ==> beal_asym_eq u (beal_pci_ctx_eval u L G A R x)
                           (beal_pci_ctx_eval u L G A R x')`,
  ASM_SMT_TAC[beal_pci_ctx_eval; beal_pci_ctx_charge; BEAL_PCI_CTX_INC_CONGR;
    EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file.                                                 *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting them and the goal with rw and making bound   *)
(* variables canonical                                                       *)
let beal_pci_read_product_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

let BEAL_PCI_CTX_ASSIGNS_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y
        ==> beal_pci_ctx_assigns u L (beal_pci_ctx_prod L G H)
              (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_grid x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_ctx_assigns] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `beal_pci_ctx_local (u:(I)net) (H:beal_pci_ctx) B y` THEN
    UNDISCH_TAC `beal_pci_ctx_local (u:(I)net) (G:beal_pci_ctx) A x` THEN
    REWRITE_TAC[beal_pci_ctx_local; BEAL_PCI_CTX_PROD_CLAUSES; beal_pci_grid;
                IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_local; BEAL_CONE_ENV_REL_IN;
      BEAL_CONE_ENV_PROD; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`;
      `\i:I. (vec 0:real^2)`;
      `\(i:I) (c:idx). (x:I->idx->idx) i (ixfst c)`;
      `\(i:I) (c:idx). (y:I->idx->idx) i (ixsnd c)`] BEAL_PCI_CTX_AT_PAIR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
          `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`; `\i:I. (vec 0:real^2)`;
          `x:I->idx->idx`; `\i:I. ixfst`] BEAL_PCI_CTX_AT_EXT) THEN
        ASM_SIMP_TAC[BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_PROD_EXT_LEFT];
        MP_TAC(ISPECL
         [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`;
          `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`; `\i:I. (vec 0:real^2)`;
          `y:I->idx->idx`; `\i:I. ixsnd`] BEAL_PCI_CTX_AT_EXT) THEN
        ASM_SIMP_TAC[BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_PROD_EXT_RIGHT]];
      ALL_TAC] THEN
    REWRITE_TAC[beal_pci_ctx_at] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_TAP_CONGR THEN
    REWRITE_TAC[beal_pci_grid; PAIR_EQ; TR_BASIC_IXPAIR]]);;

let BEAL_PCI_CTX_BASE_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) A B.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B
        ==> beal_pci_ctx_base L (\i. beal_cone_env_prod (A i) (B i)) =
            beal_pci_ctx_prod L (beal_pci_ctx_base L A) (beal_pci_ctx_base L B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pc_envs] THEN
  STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_PROD_CLAUSES;
              BEAL_PCI_CTX_BASE_CLAUSES; BEAL_CONE_ENV_PROD] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_TAP; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND;
    BEAL_CONE_BODY_TAP_PAIR; BEAL_CONE_BODY_TAP_CONGR]);;

(* The product of two families of environments with finite nonempty carriers *)
let BEAL_PCI_READ_PRODUCT_ENVS_PROD = prove
 (`!(A:I->beal_env) (B:I->beal_env).
        beal_pc_envs A /\ beal_pc_envs B
        ==> beal_pc_envs (\i. beal_cone_env_prod (A i) (B i))`,
  SIMP_TAC[beal_pc_envs; BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_EQ_EMPTY;
    TR_BASIC_FINITE_IXPROD]);;

let BEAL_PCI_CTX_EVAL_LEFT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y S.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_read u L A S /\ beal_pc_envs B /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pci_read_left u L A B S) (beal_pci_grid x y))
              (beal_pci_ctx_eval u L G A S x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pci_request] o
              MATCH_MP BEAL_PCI_READ_REP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`; `A:I->beal_env`;
    `S:beal_probe`; `\i:I. ixfst`;
    `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx)`]
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_PCI_CTX_PROD;
      BEAL_PCI_CTX_ASSIGNS_PROD; BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_request_grp (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S)`;
    `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `beal_pci_request_raw (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S)`;
    `\(i:I) (c:idx).
        beal_pci_request_fun (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S)
                             i ((x:I->idx->idx) i c)`]
   BEAL_PCI_CTX_INC_PROD_LEFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  beal_pci_read_product_asym_tac
   [beal_pci_read_left; beal_pci_ctx_eval; beal_pci_ctx_charge;
    beal_pci_grid; TR_BASIC_IXPAIR]);;

(* Telescope with a reading only on the right *)
let BEAL_PCI_CTX_EVAL_SUP_RIGHT = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y tt R.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pc_envs A /\ beal_pci_read u L B tt /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i))
                    (beal_pci_read_right u L A B tt) R)
                 (beal_pci_grid x y))
              (\i. beal_pci_ctx_eval u L H B tt y i +
                   beal_pci_ctx_eval u L
                     (beal_pci_ctx_prod L G
                        (beal_pci_ctx_request L H
                           (beal_pci_read_rep u L B tt) y))
                     (\i. beal_cone_env_prod (A i) (B i)) R
                     (beal_pci_grid x (\i z. y i (ixfst z))) i)`,
  let qs = vsubst [`beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B tt`,
                   `q:beal_pci_request`] in
  let rtm = qs `\(i:I) (c:idx).
                  beal_pci_request_fun (q:beal_pci_request) i
                                       ((y:I->idx->idx) i c)` in
  let rs = vsubst [rtm,`r:I->idx->idx`] o qs in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (B:I->beal_env)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`; `tt:beal_probe`]
                BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pci_request]) THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) L (beal_pci_ctx_prod L (G:beal_pci_ctx) H)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD]; ALL_TAC] THEN
  (* the request of the right reading *)
  SUBGOAL_THEN (qs
   `beal_pci_request (u:(I)net) L
      (\i. beal_cone_env_carrier (beal_cone_env_prod ((A:I->beal_env) i)
                                                     ((B:I->beal_env) i)))
      (beal_pci_request_comap (q:beal_pci_request) (\i:I. ixsnd))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_REQUEST_COMAP THEN
    EXISTS_TAC `\i:I. beal_cone_env_carrier ((B:I->beal_env) i)` THEN
    BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
    `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`;
    `beal_pci_request_comap (q:beal_pci_request) (\i:I. ixsnd)`;
    `R:beal_probe`; `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx)`])
   BEAL_PCI_CTX_EVAL_MK_SUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_PROD] THEN
    REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
    `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `beal_pci_request_raw (q:beal_pci_request)`; `r:I->idx->idx`])
   BEAL_PCI_CTX_INC_PROD_RIGHT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
    `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `beal_pci_request_raw (q:beal_pci_request)`; `r:I->idx->idx`])
   BEAL_PCI_CTX_PROD_ATT_RIGHT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
    `H:beal_pci_ctx`; `beal_pci_request_raw (q:beal_pci_request)`;
    `r:I->idx->idx`]) BEAL_PCI_CTX_ATT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
    `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx) H`;
    `beal_pci_request_raw (q:beal_pci_request)`;
    `\(i:I) (p:idx). (r:I->idx->idx) i (ixsnd p)`]) BEAL_PCI_CTX_ATT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES] THEN
    REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
    `beal_pci_ctx_prod (L:I->beal_pm) (G:beal_pci_ctx)
       (beal_pci_ctx_att L (beal_pci_request_grp (q:beal_pci_request)) H
          (beal_pci_request_raw q) r)`;
    `beal_pci_ctx_att (L:I->beal_pm) (beal_pci_request_grp (q:beal_pci_request))
       (beal_pci_ctx_prod L (G:beal_pci_ctx) H) (beal_pci_request_raw q)
       (\(i:I) (p:idx). (r:I->idx->idx) i (ixsnd p))`;
    `\(i:I) (p:idx). ixpair (ixfst (ixfst p)) (ixpair (ixsnd (ixfst p)) (ixsnd p))`;
    `R:beal_probe`;
    `beal_pci_grid (x:I->idx->idx) (\(i:I) (z:idx). (y:I->idx->idx) i (ixfst z))`])
   BEAL_PCI_CTX_ISO_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    DISCH_TAC] THEN
  beal_pci_read_product_asym_tac
   [beal_pci_read_right; beal_pci_read_comap; beal_pci_ctx_eval;
    beal_pci_ctx_charge; beal_pci_ctx_request;
    BEAL_PCI_REQUEST_COMAP_CLAUSES; beal_pci_grid; TR_BASIC_IXPAIR]);;

let BEAL_PCI_CTX_EVAL_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y S tt.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_read u L A S /\ beal_pci_read u L B tt /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i))
                    (beal_pci_read_left u L A B S)
                    (beal_pci_read_right u L A B tt))
                 (beal_pci_grid x y))
              (\i. beal_pci_ctx_eval u L G A S x i +
                   beal_pci_ctx_eval u L H B tt y i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
    `beal_pci_read_left (u:(I)net) (L:I->beal_pm) A B S`;
    `beal_pci_read_right (u:(I)net) (L:I->beal_pm) A B tt`]
   BEAL_PCI_READ_SUP_SYM) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT; BEAL_PCI_READ_ENVS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`; `y:I->idx->idx`;
    `tt:beal_probe`; `beal_pci_read_left (u:(I)net) (L:I->beal_pm) A B S`]
   BEAL_PCI_CTX_EVAL_SUP_RIGHT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_LEFT; BEAL_PCI_READ_ENVS]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((B:I->beal_env) i)`; `H:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B tt`; `y:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_REP]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((B:I->beal_env) i)`; `H:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B tt`; `y:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST_EXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_REP]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`;
    `beal_pci_ctx_request (L:I->beal_pm) H
       (beal_pci_read_rep (u:(I)net) L B tt) y`;
    `B:I->beal_env`; `y:I->idx->idx`; `\i:I. ixfst`]
   BEAL_PCI_CTX_ASSIGNS_EXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_request (L:I->beal_pm) H
       (beal_pci_read_rep (u:(I)net) L B tt) y`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`;
    `\(i:I) (d:idx). (y:I->idx->idx) i (ixfst d)`; `S:beal_probe`]
   BEAL_PCI_CTX_EVAL_LEFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_ENVS] THEN REPEAT GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    DISCH_TAC] THEN
  beal_pci_read_product_asym_tac []);;

(* The last step of the cost laws below: unfold the costs and close by       *)
(* asymptotic arithmetic (also used by                                       *)
(* Beal/beal_probe_calculus_read_fresh.ml)                                   *)
let beal_pci_read_product_cost_tac : tactic =
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[beal_pci_read_cost] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[];;

(* from BEAL_PCI_CTX_BASE_PROD and the agreement of the maps *)
let BEAL_PCI_READ_COST_ON_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R
        ==> beal_asym_eq u
              (beal_pci_read_cost u L (\i. beal_cone_env_prod (A i) (B i)) R)
              (beal_pci_ctx_eval u L
                 (beal_pci_ctx_prod L (beal_pci_ctx_base L A)
                                      (beal_pci_ctx_base L B))
                 (\i. beal_cone_env_prod (A i) (B i)) R
                 (beal_pci_grid (\i x. x) (\i x. x)))`,
  ASM_SMT_TAC[beal_pci_read_cost; BEAL_PCI_CTX_BASE_PROD; BEAL_PCI_CTX_EVAL_AGREE;
    ALWAYS_EVENTUALLY; BEAL_PCI_CTX_PROD_CLAUSES; beal_pci_grid;
    TR_BASIC_IXPROD_FST_SND]);;

(* BEAL_PCI_READ_COST_ON_PROD, BEAL_PCI_CTX_EVAL_PROD, _CTX_ASSIGNS_BASE *)
let BEAL_PCI_READ_COST_PROD = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R S.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L B S
        ==> beal_asym_eq u
              (beal_pci_read_cost u L (\i. beal_cone_env_prod (A i) (B i))
                 (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i))
                    (beal_pci_read_left u L A B R)
                    (beal_pci_read_right u L A B S)))
              (\i. beal_pci_read_cost u L A R i +
                   beal_pci_read_cost u L B S i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `B:I->beal_env`;
                 `beal_pci_read_sup (u:(I)net) (L:I->beal_pm)
                    (\i. beal_cone_env_prod (A i) (B i))
                    (beal_pci_read_left u L A B R)
                    (beal_pci_read_right u L A B S)`]
                BEAL_PCI_READ_COST_ON_PROD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_SUP; BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`;
                 `beal_pci_ctx_base (L:I->beal_pm) A`;
                 `beal_pci_ctx_base (L:I->beal_pm) B`;
                 `A:I->beal_env`; `B:I->beal_env`;
                 `\(i:I) (x:idx). x`; `\(i:I) (x:idx). x`;
                 `R:beal_probe`; `S:beal_probe`] BEAL_PCI_CTX_EVAL_PROD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE]; DISCH_TAC] THEN
  beal_pci_read_product_cost_tac);;

let BEAL_PCI_CTX_BASE_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J (A:idx->I->beal_env).
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pc_envs (A j))
        ==> beal_pci_ctx_base L (\i. beal_cone_env_pi J (\j. A j i)) =
            beal_pci_ctx_pi L J (\j. beal_pci_ctx_base L (A j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PC_SERIES_PAIR; beal_pc_envs] THEN
  STRIP_TAC THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_PI_CLAUSES;
              BEAL_PCI_CTX_BASE_CLAUSES] THEN
  ABS_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_CONE_ENV_PI th]) THEN
  MP_TAC(ISPECL
   [`(L:I->beal_pm) i`;
    `ixpi J (\j:idx. beal_cone_env_carrier ((A:idx->I->beal_env) j i))`;
    `J:idx->bool`;
    `\j:idx. beal_cone_env_carrier ((A:idx->I->beal_env) j i)`;
    `vec 0:real^2`; `\x:idx. x`] BEAL_PCI_TAP_IXPI) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAP;
    TR_BASIC_FINITE_IXPI; TR_BASIC_IXAPP_IN_IXPI]);;

(* The finite product of families of environments with finite nonempty       *)
(* carriers                                                                  *)
let BEAL_PCI_READ_PRODUCT_ENVS_PI = prove
 (`!J (A:idx->I->beal_env).
        FINITE J /\ (!j. j IN J ==> beal_pc_envs (A j))
        ==> beal_pc_envs (\i. beal_cone_env_pi J (\j. A j i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_envs] THEN ASM_SMT_TAC[BEAL_CONE_ENV_PI;
    TR_BASIC_IXPI_EQ_EMPTY; TR_BASIC_FINITE_IXPI]);;

(* The projection of a finite product of environments is local *)
let BEAL_PCI_READ_PRODUCT_LOCAL_APP = prove
 (`!J (A:idx->beal_env) j.
        FINITE J /\ j IN J
        ==> beal_cone_env_local (beal_cone_env_pi J A) (A j)
                                (\x. ixapp J x j)`,
  ASM_SIMP_TAC[beal_cone_env_local; BEAL_CONE_ENV_PI]);;

let BEAL_PCI_READ_SUP_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J (A:idx->I->beal_env) R.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_read u L (A j) (R j))
        ==> beal_pci_read_fsup u L (\i. beal_cone_env_pi J (\j. A j i)) J
              (\j. beal_pci_read_comap u L (A j)
                     (\i. beal_cone_env_pi J (\j. A j i)) (R j)
                     (\i x. ixapp J x j)) =
            beal_pci_read_mk u L (\i. beal_cone_env_pi J (\j. A j i))
              (beal_pci_request_pi L J
                 (\j. beal_pci_read_rep u L (A j) (R j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j:idx. j IN J ==> beal_pc_envs ((A:idx->I->beal_env) j)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PI]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:idx. j IN J
            ==> beal_pci_request (u:(I)net) (L:I->beal_pm)
                  (\i. beal_cone_env_carrier ((A:idx->I->beal_env) j i))
                  (beal_pci_read_rep u L (A j) (R j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_REP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j (i:I) x.
        j IN J /\
        x IN ixpi J (\j. beal_cone_env_carrier ((A:idx->I->beal_env) j i))
        ==> ixapp J x j IN beal_cone_env_carrier (A j i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_FSUP; BEAL_PCI_READ_COMAP; BEAL_CONE_ENV_PI];
    ASM_SIMP_TAC[BEAL_PCI_READ_MK; BEAL_CONE_ENV_PI; BEAL_PCI_REQUEST_PI];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_CONE_ENV_PI th]) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_PCI_WORLD_SEES_FINSET_SUP] THEN
    REWRITE_TAC[BEAL_PCI_WORLD_SEES_MK; BEAL_PCI_REQUEST_PI_CLAUSES] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_CONE_ENV_PI th]) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:(A,I)beal_pc_world`; `J:idx->bool`;
      `\j:idx. beal_pci_request_grp
                (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A j) (R j))`;
      `\j:idx. beal_pci_request_raw
                (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A j) (R j))`;
      `\(i:I) (w:(A,I)beal_pc_samples).
          ixfun (J:idx->bool) (\j. beal_pci_request_fun
                         (beal_pci_read_rep (u:(I)net) (L:I->beal_pm)
                                            (A j) (R j))
                         i (ixapp J ((x:beal_val) i w) j))`]
     BEAL_PCI_WORLD_SUPPLIES_PI) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[beal_pci_request];
        REWRITE_TAC[beal_pc_val] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP TR_BASIC_IXFUN_IN_IXPI th]) THEN
        ASM_SMT_TAC[beal_pci_request]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(j:idx) IN J` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `W:(A,I)beal_pc_world`;
      `\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)`;
      `(A:idx->I->beal_env) j`; `(R:idx->beal_probe) j`;
      `\(i:I) (x:idx). ixapp (J:idx->bool) x j`; `x:beal_val`]
     BEAL_PCI_WORLD_SEES_COMAP) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_ENV_PI; ALWAYS_EVENTUALLY; BEAL_PCI_READ_PRODUCT_LOCAL_APP];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_CONE_ENV_PI th]) THEN
    ASM_REWRITE_TAC[beal_pc_val] THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `(A:idx->I->beal_env) j`;
      `(R:idx->beal_probe) j`] BEAL_PCI_READ_MK_REP) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[BEAL_PCI_WORLD_SEES_MK] THEN
    MP_TAC(SPEC_ALL BEAL_PCI_WORLD_ASSIGNS_PI) THEN
    ASM_SIMP_TAC[beal_pc_val; TR_BASIC_IXAPP_IXFUN]]);;

let BEAL_PCI_READ_COST_PI = prove
 (`!(u:(I)net) (L:I->beal_pm) J (A:idx->I->beal_env) R.
        beal_pc_series (u,L) /\ FINITE J /\
        (!j. j IN J ==> beal_pci_read u L (A j) (R j))
        ==> beal_asym_eq u
              (beal_pci_read_cost u L (\i. beal_cone_env_pi J (\j. A j i))
                 (beal_pci_read_fsup u L (\i. beal_cone_env_pi J (\j. A j i)) J
                    (\j. beal_pci_read_comap u L (A j)
                           (\i. beal_cone_env_pi J (\j. A j i)) (R j)
                           (\i x. ixapp J x j))))
              (\i. sum J (\j. beal_pci_read_cost u L (A j) (R j) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j:idx. j IN J ==> beal_pc_envs ((A:idx->I->beal_env) j)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_SUP_PI] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)`;
    `beal_pci_ctx_base (L:I->beal_pm)
       (\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))`;
    `beal_pci_request_pi (L:I->beal_pm) J
       (\j:idx. beal_pci_read_rep (u:(I)net) L (A j) (R j))`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_MK) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE; BEAL_PCI_READ_REP;
      BEAL_PCI_READ_PRODUCT_ENVS_PI; BEAL_CONE_ENV_PI; BEAL_PCI_REQUEST_PI];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `J:idx->bool`;
    `\j:idx. beal_pci_request_grp
              (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A j) (R j))`;
    `\j:idx. beal_pci_ctx_base (L:I->beal_pm) ((A:idx->I->beal_env) j)`;
    `\j:idx. beal_pci_request_raw
              (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A j) (R j))`;
    `\j:idx. beal_pci_request_fun
              (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) (A j) (R j))`]
   BEAL_PCI_CTX_INC_PI) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_BASE; beal_pci_request; BEAL_PCI_READ_REP];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_BASE_PI) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun eq ->
    beal_pci_read_product_asym_tac
     [beal_pci_read_cost; beal_pci_ctx_eval; beal_pci_ctx_charge;
      BEAL_PCI_REQUEST_PI_CLAUSES; eq; ETA_AX]));;

type_invention_error := false;;
