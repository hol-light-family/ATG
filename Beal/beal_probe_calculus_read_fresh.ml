(* ========================================================================= *)
(* Decoupling of evaluations and costs on fresh letters                      *)
(* (BEAL_PCI_READ_UB_FRESH).                                                 *)
(*                                                                           *)
(* This file defines nothing. The theorems:                                  *)
(*   BEAL_PCI_CTX_EVAL_SUP_COMAP, _CTX_EVAL_UNLOCK, _CTX_EVAL_DECOUPLE,      *)
(*   _CTX_EVAL_DECOUPLE_P, BEAL_PCI_READ_COST_DECOUPLE,                      *)
(*   _READ_COST_DECOUPLE_P, _READ_UB_FRESH.                                  *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - Typing in the statements (as in                                         *)
(*   Beal/beal_probe_calculus_read_product.ml): beal_pc_series (u,L);        *)
(*   beal_pci_ctx u L G, beal_pci_ctx u L H for the two contexts;            *)
(*   beal_pci_read u L A R for every reading, on A, on B or on the product   *)
(*   \i. beal_cone_env_prod (A i) (B i); the maps x, y typed on the carriers *)
(*   of their contexts at every index.                                       *)
(* - The order is beal_pci_read_le (R <= S is: S W x ==> R W x); sup and bot *)
(*   are the internal ones (beal_pci_read_sup, beal_pci_read_bot). The       *)
(*   public laws BEAL_PC_READ_COST_DECOUPLE, _COST_DECOUPLE_P, _UB_FRESH of  *)
(*   Beal/beal_probe_calculus_reading_laws_c.ml (BEAL_PC_READ_BOUND_FRESH is *)
(*   proved there from them) follow with the bridges BEAL_PCI_READ_SUP_PRED, *)
(*   BEAL_PCI_READ_BOT_PRED of Beal/beal_probe_calculus_read_logic.ml; the   *)
(*   hypotheses stand in the order of the public statements.                 *)
(* - The quantity d + (e - the cost of tt) is                                *)
(*   \i. d i + (e i - beal_pci_read_cost u L B tt i).                        *)
(* - BEAL_PCI_CTX_EVAL_SUP_COMAP: the map f of the comap (from the letters   *)
(*   of A to those of B) is typed on the carriers at every index, so that    *)
(*   beal_pci_read_comap u L B A tt f is a reading on A; no locality of f is *)
(*   assumed (the evaluation of a comap, BEAL_PCI_CTX_EVAL_COMAP, needs      *)
(*   none). That the representative of tt is filled is                       *)
(*   beal_pci_ctx_fills u L G (beal_pci_read_rep u L B tt)                   *)
(*   (\i z. f i (x i z)).                                                    *)
(*                                                                           *)
(* Proofs. BEAL_PCI_CTX_EVAL_SUP_COMAP: BEAL_PCI_CTX_EVAL_SUP,               *)
(* BEAL_PCI_CTX_EVAL_COMAP in the request context                            *)
(* (BEAL_PCI_EVALUATION_REQUEST_FACTS) and the definition of                 *)
(* beal_pci_ctx_supplies at the extension BEAL_PCI_CTX_REQUEST_EXT.          *)
(* BEAL_PCI_CTX_EVAL_UNLOCK: the bound t0 of BEAL_PCI_CTX_SUPPLIES_SHIFT_UP, *)
(* and t = max t0 0; the assignment survives the shift by                    *)
(* BEAL_PCI_CTX_AT_SHIFT and _AT_COOL; then BEAL_PCI_CTX_EVAL_LEFT,          *)
(* _CTX_EVAL_MONO, _CTX_EVAL_SUP_COMAP (the supply extended along the second *)
(* projection: BEAL_PCI_CTX_SUPPLIES_EXT, _PROD_EXT_RIGHT) and               *)
(* BEAL_PCI_CTX_INC_PROD_SHIFT_LE. BEAL_PCI_CTX_EVAL_DECOUPLE: R is the sup  *)
(* of the right reading of tt and R as predicates (BEAL_PCI_READ_SUP_PRED),  *)
(* BEAL_PCI_CTX_EVAL_SUP_RIGHT, BEAL_PCI_CTX_EVAL_UNLOCK in the request      *)
(* context. BEAL_PCI_CTX_EVAL_DECOUPLE_P: the swap of the factors is the     *)
(* explicit map \i p. ixpair (ixsnd p) (ixfst p) (BEAL_PCI_CTX_ISO_SWAP,     *)
(* BEAL_PCI_ENV_IS_ISO_SWAP); the three pulled back readings are identified  *)
(* by BEAL_PCI_READ_COMAP_COMAP and TR_BASIC_IXPAIR (the maps are equal as   *)
(* HOL terms after rewriting). BEAL_PCI_READ_UB_FRESH:                       *)
(* the sups are rearranged with BEAL_PCI_READ_SUP_ASSOC, _SUP_IDEM, _SUP_BOT *)
(* and on the predicates (BEAL_PCI_READ_SUP_PRED). Every chain of asymptotic *)
(* relations is closed by the helper beal_pci_read_product_asym_tac of       *)
(* Beal/beal_probe_calculus_read_product.ml.                                 *)
(*                                                                           *)
(* The cost laws (Beal/beal_cone.ml). No statement of this file mentions     *)
(* them and no proof of the file cites one: the proofs use them through      *)
(* BEAL_PCI_CTX_EVAL_SUP, _CTX_EVAL_COMAP, _CTX_EVAL_LEFT,                   *)
(* _CTX_EVAL_SUP_RIGHT, _CTX_EVAL_MONO, _CTX_SUPPLIES_SHIFT_UP and           *)
(* _CTX_INC_PROD_SHIFT_LE (Beal/beal_probe_calculus_decoupling.ml),          *)
(* _CTX_ISO_SWAP (Beal/beal_probe_calculus_context.ml), _CTX_AT_COOL,        *)
(* BEAL_PCI_READ_COMAP_MONO, _READ_COMAP_COMAP, _READ_COMAP_SUP. The file    *)
(* has no needs line for Beal/beal_cone.ml (it is loaded by the files        *)
(* below: Beal/beal_probe_calculus_free_probes.ml). Inputs:                  *)
(* Beal/beal_probe_calculus_read_product.ml. One tactic:                     *)
(* beal_pci_read_fresh_decouple_tac. Arithmetic priority: real.              *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_product.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Decoupling on fresh letters.                                              *)
(* ------------------------------------------------------------------------- *)

(* Advice that has already been supplied does not change evaluation even     *)
(* when combined with another demand                                         *)
let BEAL_PCI_CTX_EVAL_SUP_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) G A B R tt f x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\ beal_pci_read u L B tt /\
        (!i a. a IN beal_cone_env_carrier (A i)
               ==> f i a IN beal_cone_env_carrier (B i)) /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x /\
        beal_pci_ctx_fills u L G (beal_pci_read_rep u L B tt)
                           (\i z. f i (x i z))
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A
                 (beal_pci_read_sup u L A R (beal_pci_read_comap u L B A tt f))
                 x)
              (beal_pci_ctx_eval u L G A R x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_REP) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `R:beal_probe`; `beal_pci_read_comap (u:(I)net) (L:I->beal_pm) B A tt f`;
    `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_SUP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_COMAP; BEAL_PCI_READ_ENVS];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R`; `x:I->idx->idx`]
   BEAL_PCI_EVALUATION_REQUEST_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_request (L:I->beal_pm) G
       (beal_pci_read_rep (u:(I)net) L A R) x`;
    `A:I->beal_env`; `B:I->beal_env`; `tt:beal_probe`; `f:I->idx->idx`;
    `\(i:I) (z:idx). (x:I->idx->idx) i (ixfst z)`] BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_ENVS]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R`; `x:I->idx->idx`]
   BEAL_PCI_CTX_REQUEST_EXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC
   `beal_pci_ctx_fills (u:(I)net) (L:I->beal_pm) G
      (beal_pci_read_rep u L B tt)
      (\i z. (f:I->idx->idx) i ((x:I->idx->idx) i z))` THEN
  REWRITE_TAC[beal_pci_ctx_fills; beal_pci_ctx_supplies] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_pci_ctx_request (L:I->beal_pm) G
       (beal_pci_read_rep (u:(I)net) L A R) x`; `\i:I. ixfst`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_product_asym_tac [beal_pci_ctx_eval; beal_pci_ctx_charge]);;

let BEAL_PCI_CTX_EVAL_UNLOCK = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y R S U.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pci_read u L A S /\ beal_pci_read u L B U /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y /\
        beal_pci_read_le (beal_pci_read_left u L A B S)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) R
             (beal_pci_read_right u L A B U))
        ==> beal_asym_le u
              (beal_pci_ctx_eval u L G A S x)
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i)) R (beal_pci_grid x y))`,
  let qs = vsubst [`beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B U`,
                   `q:beal_pci_request`;
                   `beal_pci_read_rep (u:(I)net) (L:I->beal_pm)
                      (\i. beal_cone_env_prod (A i) (B i)) R`,
                   `r:beal_pci_request`] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`; `U:beal_probe`]
                BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pci_request]) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`;
                 `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
                 `R:beal_probe`] BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pci_request]) THEN
  (* go high enough on the right that the advice U is supplied *)
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
    `H:beal_pci_ctx`; `beal_pci_request_raw (q:beal_pci_request)`;
    `\(i:I) (z:idx). beal_pci_request_fun (q:beal_pci_request) i
                       ((y:I->idx->idx) i z)`])
   BEAL_PCI_CTX_SUPPLIES_SHIFT_UP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:I->real`
   (MP_TAC o SPEC `\i:I. max ((t0:I->real) i) (&0)`)) THEN
  ABBREV_TAC `t = \i:I. max ((t0:I->real) i) (&0)` THEN
  SUBGOAL_THEN `(!i:I. t0 i <= t i) /\ (!i:I. &0 <= t i)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `H' = beal_pci_ctx_shift (L:I->beal_pm) H (\i. beal_cone_up (t i))` THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) L H' /\
    beal_pci_ctx_car (H':beal_pci_ctx) = beal_pci_ctx_car (H:beal_pci_ctx) /\
    beal_pci_ctx_env (H':beal_pci_ctx) = beal_pci_ctx_env (H:beal_pci_ctx)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H'" THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_SHIFT; BEAL_PCI_CTX_SHIFT_CLAUSES];
    ALL_TAC] THEN
  (* the assignment on the right survives the shift *)
  SUBGOAL_THEN `beal_pci_ctx_assigns (u:(I)net) L (H':beal_pci_ctx) B y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `beal_pci_ctx_assigns (u:(I)net) L (H:beal_pci_ctx) B y` THEN
    ASM_REWRITE_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "H'" THEN ASM_SIMP_TAC[BEAL_PCI_CTX_AT_SHIFT] THEN
    DISCH_TAC THEN MATCH_MP_TAC BEAL_PCI_CTX_AT_COOL THEN
    EXISTS_TAC `\i:I. (vec 0:real^2)` THEN ASM_SMT_TAC[ALWAYS_EVENTUALLY;
      BEAL_CONE_TEMP_SUB; BEAL_CONE_TEMP_UP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. c IN beal_pci_ctx_car (H':beal_pci_ctx) i
          ==> (y:I->idx->idx) i c IN beal_cone_env_carrier ((B:I->beal_env) i)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G H') /\
    beal_pci_ctx u L (beal_pci_ctx_prod L G H)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_assigns (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G H')
      (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_grid x y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_ASSIGNS_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. c IN beal_pci_ctx_car (beal_pci_ctx_prod (L:I->beal_pm) G H') i
          ==> beal_pci_grid (x:I->idx->idx) (y:I->idx->idx) i c IN
              beal_cone_env_carrier
                ((\i. beal_cone_env_prod ((A:I->beal_env) i) (B i)) i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    ALL_TAC] THEN
  (* the evaluation of S is that of its left reading on the product *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H':beal_pci_ctx`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`; `y:I->idx->idx`;
    `S:beal_probe`] BEAL_PCI_CTX_EVAL_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* BEAL_PCI_CTX_EVAL_MONO along the hypothesis *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H'`;
    `beal_pci_read_left (u:(I)net) (L:I->beal_pm) A B S`;
    `beal_pci_read_sup (u:(I)net) (L:I->beal_pm)
       (\i. beal_cone_env_prod (A i) (B i)) R
       (beal_pci_read_right u L A B U)`;
    `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx)`]
   BEAL_PCI_CTX_EVAL_MONO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT; BEAL_PCI_READ_SUP];
    DISCH_TAC] THEN
  (* BEAL_PCI_CTX_EVAL_SUP_COMAP: the advice is supplied in the shifted      *)
  (* context                                                                 *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_prod (L:I->beal_pm) G H'`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) (B i)`; `B:I->beal_env`;
    `R:beal_probe`; `U:beal_probe`; `\i:I. ixsnd`;
    `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx)`]
   BEAL_PCI_CTX_EVAL_SUP_COMAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [BEAL_PC_TYPING_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[beal_pci_ctx_fills; beal_pci_grid; TR_BASIC_IXPAIR] THEN
    MP_TAC(ISPECL (map qs
     [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (q:beal_pci_request)`;
      `H':beal_pci_ctx`; `beal_pci_ctx_prod (L:I->beal_pm) G H'`;
      `beal_pci_request_raw (q:beal_pci_request)`;
      `\(i:I) (z:idx). beal_pci_request_fun (q:beal_pci_request) i
                         ((y:I->idx->idx) i z)`; `\i:I. ixsnd`])
     BEAL_PCI_CTX_SUPPLIES_EXT) THEN
    ASM_SIMP_TAC[BEAL_PCI_CTX_PROD_EXT_RIGHT];
    DISCH_TAC] THEN
  (* BEAL_PCI_CTX_INC_PROD_SHIFT_LE brings the right factor back down *)
  SUBGOAL_THEN
   `!i p. p IN ixprod (beal_pci_ctx_car (G:beal_pci_ctx) i)
                      (beal_pci_ctx_car (H:beal_pci_ctx) i)
          ==> beal_pci_grid (x:I->idx->idx) (y:I->idx->idx) i p IN
              beal_cone_env_carrier
                (beal_cone_env_prod ((A:I->beal_env) i) (B i))`
  ASSUME_TAC THENL
   [BEAL_PC_TYPING_TAC[beal_pci_grid];
    ALL_TAC] THEN
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_request_grp (r:beal_pci_request)`;
    `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `beal_pci_request_raw (r:beal_pci_request)`;
    `\(i:I) (z:idx). beal_pci_request_fun (r:beal_pci_request) i
                       (beal_pci_grid (x:I->idx->idx) (y:I->idx->idx) i z)`;
    `t:I->real`]) BEAL_PCI_CTX_INC_PROD_SHIFT_LE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  beal_pci_read_product_asym_tac
   [beal_pci_read_right; beal_pci_ctx_eval; beal_pci_ctx_charge]);;

let BEAL_PCI_CTX_EVAL_DECOUPLE = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y R S tt U.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pci_read u L A S /\ beal_pci_read u L B tt /\
        beal_pci_read u L B U /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y /\
        beal_pci_read_le (beal_pci_read_right u L A B tt) R /\
        beal_pci_read_le (beal_pci_read_left u L A B S)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) R
             (beal_pci_read_right u L A B U))
        ==> beal_asym_le u
              (\i. beal_pci_ctx_eval u L G A S x i +
                   beal_pci_ctx_eval u L H B tt y i)
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i)) R (beal_pci_grid x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`; `tt:beal_probe`]
                BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_read (u:(I)net) (L:I->beal_pm)
      (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_read_right u L A B tt)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_RIGHT]; ALL_TAC] THEN
  (* by the hypothesis, the sup of the right reading of tt and R is R *)
  SUBGOAL_THEN
   `beal_pci_read_sup (u:(I)net) (L:I->beal_pm)
      (\i. beal_cone_env_prod (A i) (B i))
      (beal_pci_read_right u L A B tt) R = R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_SUP_PRED; FUN_EQ_THM; beal_pci_read_le];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_EVAL_SUP_RIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`; `H:beal_pci_ctx`;
    `beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B tt`; `y:I->idx->idx`]
   BEAL_PCI_EVALUATION_REQUEST_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_request (L:I->beal_pm) H
       (beal_pci_read_rep (u:(I)net) L B tt) y`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`;
    `\(i:I) (z:idx). (y:I->idx->idx) i (ixfst z)`;
    `R:beal_probe`; `S:beal_probe`; `U:beal_probe`]
   BEAL_PCI_CTX_EVAL_UNLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  beal_pci_read_product_asym_tac []);;

let BEAL_PCI_CTX_EVAL_DECOUPLE_P = prove
 (`!(u:(I)net) (L:I->beal_pm) G H A B x y R S tt U.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\ beal_pci_ctx u L H /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pci_read u L A S /\ beal_pci_read u L B tt /\
        beal_pci_read u L A U /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i c. c IN beal_pci_ctx_car H i
               ==> y i c IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x /\ beal_pci_ctx_assigns u L H B y /\
        beal_pci_read_le (beal_pci_read_left u L A B S) R /\
        beal_pci_read_le (beal_pci_read_right u L A B tt)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) R
             (beal_pci_read_left u L A B U))
        ==> beal_asym_le u
              (\i. beal_pci_ctx_eval u L G A S x i +
                   beal_pci_ctx_eval u L H B tt y i)
              (beal_pci_ctx_eval u L (beal_pci_ctx_prod L G H)
                 (\i. beal_cone_env_prod (A i) (B i)) R (beal_pci_grid x y))`,
  let ss = vsubst
   [`\(i:I) (p:idx). ixpair (ixsnd p) (ixfst p)`,`sw:I->idx->idx`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i) ((B:I->beal_env) i)`,
    `AB:I->beal_env`;
    `\i:I. beal_cone_env_prod ((B:I->beal_env) i) ((A:I->beal_env) i)`,
    `BA:I->beal_env`] in
  let rs = vsubst
   [ss `beal_pci_read_comap (u:(I)net) (L:I->beal_pm) AB BA R sw`,
    `R':beal_probe`] o ss in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN (ss `beal_pc_envs (AB:I->beal_env) /\ beal_pc_envs (BA:I->beal_env)`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD]; ALL_TAC] THEN
  (* the swap of the two factors: typing and locality *)
  SUBGOAL_THEN
   `(!i p. p IN beal_cone_env_carrier
                 (beal_cone_env_prod ((B:I->beal_env) i) ((A:I->beal_env) i))
           ==> ixpair (ixsnd p) (ixfst p) IN
               beal_cone_env_carrier (beal_cone_env_prod (A i) (B i))) /\
    (!i:I. beal_cone_env_local
             (beal_cone_env_prod ((B:I->beal_env) i) ((A:I->beal_env) i))
             (beal_cone_env_prod (A i) (B i))
             (\p. ixpair (ixsnd p) (ixfst p))) /\
    (!i p. p IN beal_cone_env_carrier
                 (beal_cone_env_prod ((A:I->beal_env) i) ((B:I->beal_env) i))
           ==> ixfst p IN beal_cone_env_carrier (A i) /\
               ixsnd p IN beal_cone_env_carrier (B i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [BEAL_PC_TYPING_TAC[];
      ASM_SMT_TAC[BEAL_CONE_ENV_IS_ISO_LOCAL; BEAL_PCI_ENV_IS_ISO_SWAP];
      BEAL_PC_TYPING_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (rs
   `beal_pci_read (u:(I)net) (L:I->beal_pm) BA R'`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_READ_COMAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_read (u:(I)net) (L:I->beal_pm)
      (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_read_left u L A B S) /\
    beal_pci_read u L
      (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_read_left u L A B U) /\
    beal_pci_read u L
      (\i. beal_cone_env_prod (A i) (B i)) (beal_pci_read_right u L A B tt)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT]; ALL_TAC] THEN
  (* the three pulled back readings (BEAL_PCI_READ_COMAP_COMAP along the     *)
  (* swap)                                                                   *)
  SUBGOAL_THEN (ss
   `beal_pci_read_comap (u:(I)net) (L:I->beal_pm) AB BA
      (beal_pci_read_left u L A B S) sw = beal_pci_read_right u L B A S /\
    beal_pci_read_comap u L AB BA
      (beal_pci_read_left u L A B U) sw = beal_pci_read_right u L B A U /\
    beal_pci_read_comap u L AB BA
      (beal_pci_read_right u L A B tt) sw = beal_pci_read_left u L B A tt`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_pci_read_left; beal_pci_read_right; BEAL_PCI_READ_COMAP_COMAP;
      TR_BASIC_IXPAIR; ETA_AX; ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_FST;
      BEAL_CONE_ENV_LOCAL_SND];
    ALL_TAC] THEN
  (* the two hypotheses of BEAL_PCI_CTX_EVAL_DECOUPLE in the swapped         *)
  (* situation                                                               *)
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `AB:I->beal_env`; `BA:I->beal_env`;
    `beal_pci_read_left (u:(I)net) (L:I->beal_pm) A B S`; `R:beal_probe`;
    `sw:I->idx->idx`]) BEAL_PCI_READ_COMAP_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `AB:I->beal_env`; `BA:I->beal_env`;
    `beal_pci_read_right (u:(I)net) (L:I->beal_pm) A B tt`;
    `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) AB R
       (beal_pci_read_left u L A B U)`;
    `sw:I->idx->idx`]) BEAL_PCI_READ_COMAP_MONO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_SUP; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `AB:I->beal_env`; `BA:I->beal_env`;
    `R:beal_probe`; `beal_pci_read_left (u:(I)net) (L:I->beal_pm) A B U`;
    `sw:I->idx->idx`]) BEAL_PCI_READ_COMAP_SUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* BEAL_PCI_CTX_EVAL_DECOUPLE with the factors exchanged *)
  MP_TAC(ISPECL (map rs
   [`u:(I)net`; `L:I->beal_pm`; `H:beal_pci_ctx`; `G:beal_pci_ctx`;
    `B:I->beal_env`; `A:I->beal_env`; `y:I->idx->idx`; `x:I->idx->idx`;
    `R':beal_probe`; `tt:beal_probe`; `S:beal_probe`; `U:beal_probe`])
   BEAL_PCI_CTX_EVAL_DECOUPLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the evaluation of the pulled back reading on the swapped product        *)
  (* (BEAL_PCI_CTX_EVAL_COMAP, _CTX_ISO_SWAP, _CTX_ISO_EVAL)                 *)
  SUBGOAL_THEN
   `(!i c. c IN beal_pci_ctx_car (beal_pci_ctx_prod (L:I->beal_pm) H G) i
           ==> beal_pci_grid (y:I->idx->idx) (x:I->idx->idx) i c IN
               beal_cone_env_carrier
                 (beal_cone_env_prod ((B:I->beal_env) i) ((A:I->beal_env) i))) /\
    (!i c. c IN beal_pci_ctx_car (beal_pci_ctx_prod (L:I->beal_pm) G H) i
           ==> beal_pci_grid (x:I->idx->idx) (y:I->idx->idx) i c IN
               beal_cone_env_carrier
                 (beal_cone_env_prod ((A:I->beal_env) i) ((B:I->beal_env) i)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    ALL_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_prod (L:I->beal_pm) H G`;
    `BA:I->beal_env`; `AB:I->beal_env`; `R:beal_probe`; `sw:I->idx->idx`;
    `beal_pci_grid (y:I->idx->idx) (x:I->idx->idx)`])
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD; BEAL_PCI_CTX_ASSIGNS_PROD];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `AB:I->beal_env`;
    `beal_pci_ctx_prod (L:I->beal_pm) G H`;
    `beal_pci_ctx_prod (L:I->beal_pm) H G`; `sw:I->idx->idx`; `R:beal_probe`;
    `beal_pci_grid (x:I->idx->idx) (y:I->idx->idx)`])
   BEAL_PCI_CTX_ISO_EVAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_ISO_SWAP; BEAL_PCI_CTX_PROD];
    DISCH_TAC] THEN
  beal_pci_read_product_asym_tac [beal_pci_grid; TR_BASIC_IXPAIR]);;

(* The proof of the two cost laws below from the evaluation laws at the two *)
(* base contexts (OCaml helper)                                              *)
let beal_pci_read_fresh_decouple_tac (th:thm) : tactic =
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `B:I->beal_env`;
                 `R:beal_probe`] BEAL_PCI_READ_COST_ON_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`;
                 `beal_pci_ctx_base (L:I->beal_pm) A`;
                 `beal_pci_ctx_base (L:I->beal_pm) B`;
                 `A:I->beal_env`; `B:I->beal_env`;
                 `\(i:I) (x:idx). x`; `\(i:I) (x:idx). x`;
                 `R:beal_probe`; `S:beal_probe`; `tt:beal_probe`;
                 `D:beal_probe`] th) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE]; DISCH_TAC] THEN
  beal_pci_read_product_cost_tac;;

(* The first cost law (from BEAL_PCI_READ_COST_ON_PROD,                      *)
(* BEAL_PCI_CTX_EVAL_DECOUPLE, BEAL_PCI_CTX_ASSIGNS_BASE)                    *)
let BEAL_PCI_READ_COST_DECOUPLE = prove
 (`!(u:(I)net) (L:I->beal_pm) A B S tt R D.
        beal_pc_series (u,L) /\
        beal_pci_read u L A S /\ beal_pci_read u L B tt /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pci_read u L B D /\
        beal_pci_read_le (beal_pci_read_right u L A B tt) R /\
        beal_pci_read_le (beal_pci_read_left u L A B S)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) R
             (beal_pci_read_right u L A B D))
        ==> beal_asym_le u
              (\i. beal_pci_read_cost u L A S i + beal_pci_read_cost u L B tt i)
              (beal_pci_read_cost u L (\i. beal_cone_env_prod (A i) (B i)) R)`,
  beal_pci_read_fresh_decouple_tac BEAL_PCI_CTX_EVAL_DECOUPLE);;

(* The second cost law (likewise from BEAL_PCI_CTX_EVAL_DECOUPLE_P) *)
let BEAL_PCI_READ_COST_DECOUPLE_P = prove
 (`!(u:(I)net) (L:I->beal_pm) A B S tt R D.
        beal_pc_series (u,L) /\
        beal_pci_read u L A S /\ beal_pci_read u L B tt /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) R /\
        beal_pci_read u L A D /\
        beal_pci_read_le (beal_pci_read_left u L A B S) R /\
        beal_pci_read_le (beal_pci_read_right u L A B tt)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) R
             (beal_pci_read_left u L A B D))
        ==> beal_asym_le u
              (\i. beal_pci_read_cost u L A S i + beal_pci_read_cost u L B tt i)
              (beal_pci_read_cost u L (\i. beal_cone_env_prod (A i) (B i)) R)`,
  beal_pci_read_fresh_decouple_tac BEAL_PCI_CTX_EVAL_DECOUPLE_P);;

let BEAL_PCI_READ_UB_FRESH = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R S D tt E d e.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A D /\ beal_pci_read u L B tt /\
        beal_pci_read u L (\i. beal_cone_env_prod (A i) (B i)) E /\
        beal_pci_read_ub u L (\i. beal_cone_env_prod (A i) (B i)) E
          (beal_pci_read_bot u L (\i. beal_cone_env_prod (A i) (B i))) e /\
        beal_pci_read_le (beal_pci_read_right u L A B tt)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i)) E
             (beal_pci_read_left u L A B D)) /\
        beal_pci_read_ub u L (\i. beal_cone_env_prod (A i) (B i))
          (beal_pci_read_left u L A B R)
          (beal_pci_read_sup u L (\i. beal_cone_env_prod (A i) (B i))
             (beal_pci_read_left u L A B S) E) d
        ==> beal_pci_read_ub u L A R S
              (\i. d i + (e i - beal_pci_read_cost u L B tt i))`,
  let ss = vsubst
   [`\i:I. beal_cone_env_prod ((A:I->beal_env) i) ((B:I->beal_env) i)`,
    `AB:I->beal_env`] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_PCI_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN (ss `beal_pc_envs (AB:I->beal_env)`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD]; ALL_TAC] THEN
  SUBGOAL_THEN (ss
   `beal_pci_read (u:(I)net) (L:I->beal_pm) AB (beal_pci_read_left u L A B R) /\
    beal_pci_read u L AB (beal_pci_read_left u L A B S) /\
    beal_pci_read u L AB (beal_pci_read_left u L A B D) /\
    beal_pci_read u L AB (beal_pci_read_right u L A B tt) /\
    beal_pci_read u L AB (beal_pci_read_bot u L AB)`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_LEFT; BEAL_PCI_READ_RIGHT; BEAL_PCI_READ_BOT];
    ALL_TAC] THEN
  SUBGOAL_THEN (ss
   `beal_pci_read (u:(I)net) (L:I->beal_pm) AB
      (beal_pci_read_sup u L AB (beal_pci_read_left u L A B R) E) /\
    beal_pci_read u L AB
      (beal_pci_read_sup u L AB (beal_pci_read_left u L A B S) E)`)
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_READ_SUP]; ALL_TAC] THEN
  (* beal_pci_read_ub for the sup of the left reading of R and E, the left   *)
  (* reading of S and d + e                                                  *)
  SUBGOAL_THEN (ss
   `beal_pci_read_ub (u:(I)net) (L:I->beal_pm) AB
      (beal_pci_read_sup u L AB (beal_pci_read_left u L A B R) E)
      (beal_pci_read_left u L A B S) (\i. d i + e i)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_READ_UB_TRANS THEN
    EXISTS_TAC (ss
     `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) AB
        (beal_pci_read_left u L A B S) E`) THEN
    ASM_SMT_TAC[BEAL_PCI_READ_UB_SUP_RIGHT; BEAL_PCI_READ_SUP_ASSOC;
      BEAL_PCI_READ_SUP_IDEM; BEAL_PCI_READ_UB_SUP_LEFT; BEAL_PCI_READ_SUP_BOT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the base context on the fresh letters *)
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`]
                BEAL_PCI_CTX_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`]
                BEAL_PCI_CTX_ASSIGNS_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `H = beal_pci_ctx_base (L:I->beal_pm) B` THEN
  SUBGOAL_THEN
   `!i c. c IN beal_pci_ctx_car (H:beal_pci_ctx) i
          ==> (\(i:I) (x:idx). x) i c IN
              beal_cone_env_carrier ((B:I->beal_env) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G H)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_CTX_PROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_assigns (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_prod L G H)
      (\i. beal_cone_env_prod (A i) (B i))
      (beal_pci_grid x (\(i:I) (x:idx). x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_ASSIGNS_PROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. c IN beal_pci_ctx_car (beal_pci_ctx_prod (L:I->beal_pm) G H) i
          ==> beal_pci_grid (x:I->idx->idx) (\(i:I) (x:idx). x) i c IN
              beal_cone_env_carrier
                ((\i. beal_cone_env_prod ((A:I->beal_env) i) (B i)) i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_PROD_CLAUSES; BEAL_CONE_ENV_PROD] THEN
    REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[beal_pci_grid];
    ALL_TAC] THEN
  (* the bound above at the product context and the grid of x and the        *)
  (* identity                                                                *)
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`beal_pci_ctx_prod (L:I->beal_pm) G H`;
    `beal_pci_grid (x:I->idx->idx) (\(i:I) (x:idx). x)`] o
   GEN_REWRITE_RULE I [beal_pci_read_ub] o
   check (fun th ->
     let h,args = strip_comb(concl th) in
     is_const h && fst(dest_const h) = "beal_pci_read_ub" &&
     is_abs(last args))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`; `\(i:I) (x:idx). x`;
    `S:beal_probe`] BEAL_PCI_CTX_EVAL_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map ss
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `H:beal_pci_ctx`;
    `A:I->beal_env`; `B:I->beal_env`; `x:I->idx->idx`; `\(i:I) (x:idx). x`;
    `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) AB
       (beal_pci_read_left u L A B R) E`;
    `R:beal_probe`; `tt:beal_probe`; `D:beal_probe`])
   BEAL_PCI_CTX_EVAL_DECOUPLE_P) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_SUP_PRED;
     beal_pci_read_le];
    DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let h,_ = strip_comb(concl th) in
    is_const h && (fst(dest_const h) = "beal_asym_le" ||
                   fst(dest_const h) = "beal_asym_eq")))) THEN
  EXPAND_TAC "H" THEN REPEAT DISCH_TAC THEN
  beal_pci_read_product_asym_tac [beal_pci_read_cost]);;

type_invention_error := false;;
