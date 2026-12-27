(* ========================================================================= *)
(* A reading realizes a family of bodies; realization of sups, comaps and    *)
(* taps; the request of a body (part of the internal model of the probe      *)
(* calculus).                                                                *)
(*                                                                           *)
(*   beal_pci_read_realizes u L A R b   the family of bodies b realizes the  *)
(*                                      price increments of the reading R    *)
(*   beal_pci_request_of_body L Y b f   the request of a body                *)
(* Theorems:                                                                 *)
(*   BEAL_PCI_REQUEST_OF_BODY_CLAUSES: the components of the request of a    *)
(*     body, projections folded;                                             *)
(*   BEAL_PCI_REQUEST_OF_BODY: the request of a valid family of bodies is a  *)
(*     request (from BEAL_PCI_RAW_OF_BODY of                                 *)
(*     Beal/beal_probe_calculus_constructors.ml);                            *)
(*   contexts: BEAL_PCI_CTX_REQUEST_MORE, _CTX_FREE_PRICE_ADD,               *)
(*     _CTX_FREE_CHARGE;                                                     *)
(*   realization: BEAL_PCI_READ_REALIZES_EVAL_SUP, _BOT, _SUP, _FINSET_SUP,  *)
(*     _COST, _COMAP, _ADD_TAP_ZERO_IFF, _ADD_TAP_ZERO, _CONGR, _OF_FRAME,   *)
(*     _UB, _LE, _MK_OF_BODY.                                                *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - beal_pci_read_realizes quantifies over the contexts on subsets of idx.  *)
(* - A family of bodies is b:I->beal_body typed at EVERY index:              *)
(*   !i. beal_cone_body (L i) (carrier) (b i) (as in the public laws of      *)
(*   Beal/beal_probe_calculus_tensor_action.ml). The order b i <= c i of     *)
(*   bodies is SUBSET; the zero body is beal_cone_body_zero; a finite sum is *)
(*   beal_cone_body_sum over d:K->bool with FINITE d.                        *)
(* - The sup, bot and finite sup in the statements are the INTERNAL ones;    *)
(*   the public laws (operations on predicates) follow with the bridges      *)
(*   BEAL_PCI_READ_SUP_PRED, BEAL_PCI_READ_BOT_PRED of                       *)
(*   Beal/beal_probe_calculus_read_logic.ml.                                 *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_ctx u L G;     *)
(*   beal_pci_read u L A R for every reading; beal_pc_envs A where no        *)
(*   reading carries it; beal_pci_request u L X p; the map x is typed on the *)
(*   carriers of G at every index.                                           *)
(* - Maps into an arbitrary type (BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO_IFF,   *)
(*   _ADD_TAP_ZERO) are f:I->idx->B without typing.                          *)
(* - The request of a body: Y:I->(idx)group with beal_pc_groups Y, b a valid *)
(*   family of bodies on the carriers of Y, f typed from the letters to Y.   *)
(* - BEAL_PCI_CTX_REQUEST_MORE is an equation of contexts, that is of pairs; *)
(*   the carrier of the request context is written out as ixprod             *)
(*   (carrier of G) (seed carrier of the request).                           *)
(* - BEAL_PCI_READ_REALIZES_CONGR, _OF_FRAME, _UB, _LE: the second family of *)
(*   bodies is typed at every index like the first.                          *)
(*   BEAL_PCI_READ_REALIZES_CONGR would hold without any typing.             *)
(* - BEAL_PCI_READ_REALIZES_UB: the bound is the sequence d itself.          *)
(*                                                                           *)
(* Proofs. BEAL_PCI_CTX_REQUEST_MORE is an exact equality of the pairs (one  *)
(* call of BEAL_PC_BODY_TAC). Equations of contexts or of families of bodies *)
(* are proved by BEAL_PCI_CTX_EQ, the unfolding clauses and                  *)
(* BEAL_PC_BODY_TAC, and are handed to the arithmetic step as rewrite rules. *)
(* BEAL_PCI_READ_REALIZES_FINSET_SUP is the induction over the finite set    *)
(* with BEAL_PCI_READ_FSUP_CLAUSES and BEAL_CONE_BODY_SUM_CLAUSES.           *)
(* BEAL_PCI_READ_REALIZES_UB is a pointwise bound of costs                   *)
(* (BEAL_CONE_BODY_FRAME_LE_COST of Beal/beal_cone_limit.ml) followed by     *)
(* asymptotic arithmetic; BEAL_PCI_READ_REALIZES_LE uses                     *)
(* BEAL_CONE_BODY_FRAME_LE_OF_LE of Beal/beal_cone_limit.ml.                 *)
(* Lemma: BEAL_PCI_READ_REALIZATION_PRICE_LE (the price of adding a pulled   *)
(* back body is monotone for the frame order beal_pci_fle: the step of       *)
(* BEAL_PCI_READ_REALIZES_OF_FRAME). Two OCaml helpers:                      *)
(* beal_pci_read_realization_asym_gen_tac and                                *)
(* beal_pci_read_realization_asym_tac (BEAL_ASYM_LINARITH_TAC on the         *)
(* asymptotic assumptions, and on given eventual facts, after unfolding and  *)
(* renaming the bound variables by the height of their abstraction, so that  *)
(* alpha-equivalent terms are identical).                                    *)
(* Inputs: Beal/beal_probe_calculus_read_comap.ml; Beal/beal_cone.ml (the    *)
(* cost laws) and Beal/beal_cone_costs_b.ml (no load cycle: the cone files   *)
(* load no probe file).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_comap.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The body b realizes the price increments of the reading R *)
let beal_pci_read_realizes = new_definition
 `beal_pci_read_realizes (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                        (R:beal_probe) (b:I->beal_body) <=>
    !G x. beal_pci_ctx u L G /\
          (!i c. c IN beal_pci_ctx_car G i
                 ==> x i c IN beal_cone_env_carrier (A i)) /\
          beal_pci_ctx_assigns u L G A x
          ==> beal_asym_eq u (beal_pci_ctx_eval u L G A R x)
                (\i. beal_pci_ctx_price L
                       (beal_pci_ctx_more L G
                          (\i. beal_cone_body_comap (L i)
                                 (beal_cone_env_carrier (A i))
                                 (beal_pci_ctx_car G i) (b i) (x i))) i -
                     beal_pci_ctx_price L G i)`;;

(* The request of a body *)
let beal_pci_request_of_body = new_definition
 `beal_pci_request_of_body (L:I->beal_pm) (Y:I->(idx)group) (b:I->beal_body)
                          (f:I->idx->idx) =
    (Y,beal_pci_raw_of_body L Y b,f)`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses and typing.                                             *)
(* ------------------------------------------------------------------------- *)

(* The components of the request of a body, projections folded *)
let BEAL_PCI_REQUEST_OF_BODY_CLAUSES = prove
 (`(!(L:I->beal_pm) Y b f.
        beal_pci_request_grp (beal_pci_request_of_body L Y b f) = Y) /\
   (!(L:I->beal_pm) Y b f.
        beal_pci_request_raw (beal_pci_request_of_body L Y b f) =
        beal_pci_raw_of_body L Y b) /\
   (!(L:I->beal_pm) Y b f.
        beal_pci_request_fun (beal_pci_request_of_body L Y b f) = f)`,
  REWRITE_TAC[beal_pci_request_of_body; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

(* The request of a valid family of bodies is a request (X is any family of  *)
(* sets)                                                                     *)
let BEAL_PCI_REQUEST_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) (X:I->idx->bool) Y b f.
        beal_pc_series (u,L) /\ beal_pc_groups Y /\
        (!i. beal_cone_body (L i) (group_carrier (Y i)) (b i)) /\
        beal_pc_valid (u,L) Y b /\
        (!i x. x IN X i ==> f i x IN group_carrier (Y i))
        ==> beal_pci_request u L X (beal_pci_request_of_body L Y b f)`,
  ASM_SMT_TAC[beal_pci_request; BEAL_PCI_REQUEST_OF_BODY_CLAUSES;
    BEAL_PCI_RAW_OF_BODY]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (OCaml helpers).                                 *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions and the further facts ths (eventual facts at the indices),    *)
(* after rewriting all of them and the goal with rw and making bound         *)
(* variables canonical                                                       *)
let beal_pci_read_realization_asym_gen_tac = BEAL_ASYM_CANON_ARITH_TAC;;

let beal_pci_read_realization_asym_tac (rw:thm list) : tactic =
  beal_pci_read_realization_asym_gen_tac rw [];;

let BEAL_PCI_CTX_REQUEST_MORE = prove
 (`!(u:(I)net) (L:I->beal_pm) X G p x b.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i))
        ==> beal_pci_ctx_request L (beal_pci_ctx_more L G b) p x =
            beal_pci_ctx_more L (beal_pci_ctx_request L G p x)
              (\i. beal_cone_body_comap (L i) (beal_pci_ctx_car G i)
                     (ixprod (beal_pci_ctx_car G i)
                             (beal_pci_raw_car (beal_pci_request_raw p) i))
                     (b i) ixfst)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_request] THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_EQ; beal_pci_ctx_request;
                  BEAL_PCI_CTX_MORE_CLAUSES; BEAL_PCI_CTX_ATT_CLAUSES;
                    BEAL_PCI_CTX_ATT] THEN
  ABS_TAC THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_CTX_FREE_PRICE_ADD = prove
 (`!(u:(I)net) (L:I->beal_pm) G b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (c i)) /\
        beal_pci_ctx_free u L G b
        ==> beal_asym_eq u
              (beal_pci_ctx_price L
                 (beal_pci_ctx_more L G
                    (\i. beal_cone_body_add (L i) (beal_pci_ctx_car G i)
                           (b i) (c i))))
              (beal_pci_ctx_price L (beal_pci_ctx_more L G c))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx) c`;
    `b:I->beal_body`; `\(i:I) (x:idx). x`] BEAL_PCI_CTX_FREE_EXT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_MORE_EXT];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx) c`;
    `\i:I. beal_cone_body_comap ((L:I->beal_pm) i)
             (beal_pci_ctx_car (G:beal_pci_ctx) i) (beal_pci_ctx_car G i)
             ((b:I->beal_body) i) (\x. x)`] BEAL_PCI_CTX_FREE_PRICE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_MORE_CLAUSES; BEAL_PCI_CTX_MORE] THEN GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_MORE_CLAUSES] THEN ABS_TAC THEN
  BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_CTX_FREE_CHARGE = prove
 (`!(u:(I)net) (L:I->beal_pm) X G b p x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (beal_pci_ctx_car G i) (b i)) /\
        beal_pci_ctx_free u L G b /\
        beal_pci_request u L X p /\
        (!i c. c IN beal_pci_ctx_car G i ==> x i c IN X i)
        ==> beal_asym_eq u
              (beal_pci_ctx_charge L (beal_pci_ctx_more L G b) p x)
              (beal_pci_ctx_charge L G p x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_REQUEST_MORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_REQUEST_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_request (L:I->beal_pm) (G:beal_pci_ctx) p x`;
    `b:I->beal_body`; `\i:I. ixfst`] BEAL_PCI_CTX_FREE_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_request (L:I->beal_pm) (G:beal_pci_ctx) p x`;
    `\i:I. beal_cone_body_comap ((L:I->beal_pm) i)
             (beal_pci_ctx_car (G:beal_pci_ctx) i)
             (ixprod (beal_pci_ctx_car G i)
                     (beal_pci_raw_car
                        (beal_pci_request_raw (p:beal_pci_request)) i))
             ((b:I->beal_body) i) ixfst`] BEAL_PCI_CTX_FREE_PRICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BEAL_PCI_FACTS_TAC THEN GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_FREE_PRICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun eq ->
    if is_eq(concl eq) && free_in `beal_pci_ctx_request (L:I->beal_pm)` (concl eq)
    then beal_pci_read_realization_asym_tac
          [beal_pci_ctx_charge; beal_pci_ctx_inc;
           REWRITE_RULE[beal_pci_ctx_request] eq; beal_pci_ctx_request]
    else failwith "eq"));;

(* A sup can be evaluated by adding the realizing body first *)
let BEAL_PCI_READ_REALIZES_EVAL_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A G R S b x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pci_read_realizes u L A R b /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_sup u L A R S) x)
              (\i. beal_pci_ctx_eval u L G A R x i +
                   beal_pci_ctx_eval u L
                     (beal_pci_ctx_more L G
                        (\i. beal_cone_body_comap (L i)
                               (beal_cone_env_carrier (A i))
                               (beal_pci_ctx_car G i) (b i) (x i)))
                     A S x i)`,
  let qs = vsubst [`beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A S`,
                   `q:beal_pci_request`] in
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `S:beal_probe`]
                BEAL_PCI_READ_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_SUP_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
                 `S:beal_probe`; `R:beal_probe`; `x:I->idx->idx`]
                BEAL_PCI_CTX_EVAL_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `q:beal_pci_request`; `x:I->idx->idx`]) BEAL_PCI_CTX_REQUEST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `q:beal_pci_request`; `x:I->idx->idx`]) BEAL_PCI_CTX_REQUEST_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map qs
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_request (L:I->beal_pm) (G:beal_pci_ctx)
                          (q:beal_pci_request) x`;
    `A:I->beal_env`; `x:I->idx->idx`; `\i:I. ixfst`])
   BEAL_PCI_CTX_ASSIGNS_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* the realization in the given context and in the request context *)
  FIRST_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`] o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL (map qs
    [`beal_pci_ctx_request (L:I->beal_pm) (G:beal_pci_ctx)
                           (q:beal_pci_request) x`;
     `\(i:I) (d:idx). (x:I->idx->idx) i (ixfst d)`]) o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN BEAL_PC_TYPING_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  (* the two contexts agree (BEAL_PCI_CTX_REQUEST_MORE, a comap of a comap) *)
  SUBGOAL_THEN (qs
   `beal_pci_ctx_more (L:I->beal_pm)
      (beal_pci_ctx_request L (G:beal_pci_ctx) (q:beal_pci_request) x)
      (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
             (ixprod (beal_pci_ctx_car G i)
                     (beal_pci_raw_car (beal_pci_request_raw q) i))
             (b i) (\d. x i (ixfst d))) =
    beal_pci_ctx_request L
      (beal_pci_ctx_more L G
         (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                (beal_pci_ctx_car G i) (b i) (x i))) q x`)
   (fun eq ->
      beal_pci_read_realization_asym_tac
       [beal_pci_ctx_eval; beal_pci_ctx_charge; beal_pci_ctx_inc;
        REWRITE_RULE[beal_pci_ctx_request] eq; beal_pci_ctx_request]) THENL
   [MP_TAC(ISPECL (map qs
     [`u:(I)net`; `L:I->beal_pm`;
      `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
      `q:beal_pci_request`; `x:I->idx->idx`;
      `\i:I. beal_cone_body_comap ((L:I->beal_pm) i)
               (beal_cone_env_carrier ((A:I->beal_env) i))
               (beal_pci_ctx_car (G:beal_pci_ctx) i) ((b:I->beal_body) i)
               ((x:I->idx->idx) i)`]) BEAL_PCI_CTX_REQUEST_MORE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_CTX_FACTS o
      check (free_in `beal_pci_ctx_request (L:I->beal_pm)` o concl)) THEN
    ASM_REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_MORE_CLAUSES] THEN
    ABS_TAC THEN AP_TERM_TAC THEN BEAL_PC_BODY_TAC[]]);;

let BEAL_PCI_READ_REALIZES_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read_realizes u L A (beal_pci_read_bot u L A)
              (\i. beal_cone_body_zero (L i) (beal_cone_env_carrier (A i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_EVAL_BOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ZERO] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `\i:I. beal_cone_body_zero ((L:I->beal_pm) i)
                               (beal_pci_ctx_car (G:beal_pci_ctx) i)`]
   BEAL_PCI_CTX_FREE_PRICE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_FREE_ZERO] THEN GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    DISCH_TAC] THEN
  beal_pci_read_realization_asym_tac []);;

let BEAL_PCI_READ_REALIZES_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S b c.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pci_read_realizes u L A R b /\ beal_pci_read_realizes u L A S c
        ==> beal_pci_read_realizes u L A (beal_pci_read_sup u L A R S)
              (\i. beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                     (b i) (c i))`,
  let cs = vsubst
   [`\i:I. beal_cone_body_comap ((L:I->beal_pm) i)
             (beal_cone_env_carrier ((A:I->beal_env) i))
             (beal_pci_ctx_car (G:beal_pci_ctx) i) ((b:I->beal_body) i)
             ((x:I->idx->idx) i)`,`cb:I->beal_body`] in
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BEAL_PCI_FACTS_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_REALIZES_EVAL_SUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]
   (GEN_REWRITE_RULE I [beal_pci_read_realizes]
     (ASSUME `beal_pci_read_realizes (u:(I)net) (L:I->beal_pm) A R b`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (cs
   `!i:I. beal_cone_body ((L:I->beal_pm) i)
            (beal_pci_ctx_car (G:beal_pci_ctx) i) ((cb:I->beal_body) i)`)
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (map cs
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `cb:I->beal_body`])
   BEAL_PCI_CTX_MORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map cs
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `cb:I->beal_body`])
   BEAL_PCI_CTX_MORE_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map cs
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`;
    `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx) cb`;
    `A:I->beal_env`; `x:I->idx->idx`; `\(i:I) (x:idx). x`])
   BEAL_PCI_CTX_ASSIGNS_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ETA_AX] THEN DISCH_TAC] THEN
  MP_TAC(SPECL (map cs
    [`beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx) cb`;
     `x:I->idx->idx`])
   (GEN_REWRITE_RULE I [beal_pci_read_realizes]
     (ASSUME `beal_pci_read_realizes (u:(I)net) (L:I->beal_pm) A S c`))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES];
    REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES] THEN DISCH_TAC] THEN
  SUBGOAL_THEN (cs
   `beal_pci_ctx_more (L:I->beal_pm)
      (beal_pci_ctx_more L (G:beal_pci_ctx) cb)
      (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
             (beal_pci_ctx_car G i) (c i) (x i)) =
    beal_pci_ctx_more L G
      (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
             (beal_pci_ctx_car G i)
             (beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                                 (b i) (c i)) (x i))`)
   (fun eq -> beal_pci_read_realization_asym_tac [eq]) THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_MORE_CLAUSES] THEN ABS_TAC THEN
  BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_READ_REALIZES_FINSET_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A (d:K->bool) R b.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d ==> beal_pci_read u L A (R j)) /\
        (!j i. j IN d
               ==> beal_cone_body (L i) (beal_cone_env_carrier (A i))
                                  (b j i)) /\
        (!j. j IN d ==> beal_pci_read_realizes u L A (R j) (b j))
        ==> beal_pci_read_realizes u L A (beal_pci_read_fsup u L A d R)
              (\i. beal_cone_body_sum (L i) (beal_cone_env_carrier (A i))
                     d (\j. b j i))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_pc_series ((u:(I)net),(L:I->beal_pm))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `beal_pc_envs (A:I->beal_env)` THEN ASM_REWRITE_TAC[] THEN
  BEAL_PCI_FACTS_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`d:K->bool`,`d:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SIMP_TAC[BEAL_PCI_READ_FSUP_CLAUSES;
    BEAL_CONE_BODY_SUM_CLAUSES; BEAL_PCI_READ_REALIZES_BOT;
    BEAL_PCI_READ_REALIZES_SUP; ETA_AX; IN_INSERT; BEAL_PCI_READ_FSUP;
    BEAL_CONE_BODY_SUM]);;

let BEAL_PCI_READ_REALIZES_COST = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pci_read_realizes u L A R b
        ==> beal_asym_eq u (beal_pci_read_cost u L A R)
              (\i. beal_cone_body_cost (L i) (beal_cone_env_carrier (A i))
                     (beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                        (beal_cone_body_tap (L i)
                           (beal_cone_env_carrier (A i)) (vec 0) (\x:idx. x))
                        (b i))
                     (A i))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  FIRST_ASSUM(MP_TAC o SPECL
    [`beal_pci_ctx_base (L:I->beal_pm) A`; `\(i:I) (x:idx). x`] o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_BASE; BEAL_PCI_CTX_ASSIGNS_BASE];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_PRICE_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_body_comap ((L:I->beal_pm) i)
            (beal_cone_env_carrier ((A:I->beal_env) i))
            (beal_cone_env_carrier (A i)) ((b:I->beal_body) i) (\x. x) = b i`
   (fun eq ->
      beal_pci_read_realization_asym_tac
       [beal_pci_read_cost; beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES;
        BEAL_PCI_CTX_BASE_CLAUSES; eq]) THEN
  GEN_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_COMAP_ID THEN ASM_REWRITE_TAC[]);;

let BEAL_PCI_READ_REALIZES_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R b f.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\ beal_pc_envs B /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        beal_pci_read_realizes u L A R b /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u
        ==> beal_pci_read_realizes u L B (beal_pci_read_comap u L A B R f)
              (\i. beal_cone_body_comap (L i)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_env_carrier (B i)) (b i) (f i))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `B:I->beal_env`;
    `A:I->beal_env`; `R:beal_probe`; `f:I->idx->idx`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
    [`G:beal_pci_ctx`; `\(i:I) (z:idx). (f:I->idx->idx) i (x i z)`] o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_MAP]; REWRITE_TAC[] THEN
  DISCH_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_body_comap ((L:I->beal_pm) i)
            (beal_cone_env_carrier ((B:I->beal_env) i))
            (beal_pci_ctx_car (G:beal_pci_ctx) i)
            (beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
               (beal_cone_env_carrier (B i)) (b i) (f i)) (x i) =
          beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
            (beal_pci_ctx_car G i) (b i) (\z. f i (x i z))`
   (fun eq -> beal_pci_read_realization_asym_tac [eq]) THEN
  GEN_TAC THEN BEAL_PC_BODY_TAC[]);;

let BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i))
        ==> (beal_pci_read_realizes u L A R
               (\i. beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                      (beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
                                          (vec 0) (f i))
                      (b i)) <=>
             beal_pci_read_realizes u L A R b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_realizes] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
  STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  SUBGOAL_THEN
   `beal_asym_eq (u:(I)net)
     (beal_pci_ctx_price (L:I->beal_pm)
        (beal_pci_ctx_more L (G:beal_pci_ctx)
           (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                  (beal_pci_ctx_car G i)
                  (beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
                                         (vec 0) ((f:I->idx->B) i))
                     (b i))
                  (x i))))
     (beal_pci_ctx_price L
        (beal_pci_ctx_more L G
           (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                  (beal_pci_ctx_car G i) (b i) (x i))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_TAP;
      BEAL_CONE_BODY_COMAP_TAP] THEN
    MATCH_MP_TAC BEAL_PCI_CTX_FREE_PRICE_ADD THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN CONJ_TAC THENL
     [GEN_TAC THEN BEAL_PC_TYPING_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PCI_CTX_AT_MAP; beal_pci_ctx_assigns; beal_pci_ctx_at];
    EQ_TAC THEN DISCH_TAC THEN beal_pci_read_realization_asym_tac []]);;

(* From the equivalence BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO_IFF *)
let BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        beal_pci_read_realizes u L A R b
        ==> beal_pci_read_realizes u L A R
              (\i. beal_cone_body_add (L i) (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (L i)
                        (beal_cone_env_carrier (A i)) (vec 0) (f i))
                     (b i))`,
  ASM_SIMP_TAC[BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO_IFF]);;

let BEAL_PCI_READ_REALIZES_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b c.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pci_read_realizes u L A R b /\
        eventually (\i. b i = c i) u
        ==> beal_pci_read_realizes u L A R c`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`] o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx)
       (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
              (beal_pci_ctx_car G i) (b i) (x i))`;
    `beal_pci_ctx_more (L:I->beal_pm) (G:beal_pci_ctx)
       (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
              (beal_pci_ctx_car G i) (c i) (x i))`]
   BEAL_PCI_CTX_PRICE_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_MORE_CLAUSES; EVENTUALLY_MONO];
    DISCH_TAC] THEN
  beal_pci_read_realization_asym_tac []);;

(* The price of adding a pulled back body is monotone for the frame order    *)
(* (BEAL_PCI_CTX_PRICE_LE_OF_FLE with BEAL_PCI_FLE_COMAP and                 *)
(* BEAL_PCI_FLE_ADD_LEFT: the step of the proof of                           *)
(* BEAL_PCI_READ_REALIZES_OF_FRAME)                                          *)
let BEAL_PCI_READ_REALIZATION_PRICE_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) (X:I->idx->bool) G b c x.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        (!i. beal_cone_body (L i) (X i) (b i)) /\
        (!i. beal_cone_body (L i) (X i) (c i)) /\
        (!i d. d IN beal_pci_ctx_car G i ==> x i d IN X i) /\
        beal_pci_fle u L X b c
        ==> beal_asym_le u
              (beal_pci_ctx_price L
                 (beal_pci_ctx_more L G
                    (\i. beal_cone_body_comap (L i) (X i)
                           (beal_pci_ctx_car G i) (b i) (x i))))
              (beal_pci_ctx_price L
                 (beal_pci_ctx_more L G
                    (\i. beal_cone_body_comap (L i) (X i)
                           (beal_pci_ctx_car G i) (c i) (x i))))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MATCH_MP_TAC BEAL_PCI_CTX_PRICE_LE_OF_FLE THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_MORE THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC BEAL_PCI_CTX_MORE THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    BEAL_PC_TYPING_TAC[];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_car (G:beal_pci_ctx)`;
      `\i:I. beal_cone_body_comap ((L:I->beal_pm) i) ((X:I->idx->bool) i)
               (beal_pci_ctx_car (G:beal_pci_ctx) i) ((b:I->beal_body) i)
               ((x:I->idx->idx) i)`;
      `\i:I. beal_cone_body_comap ((L:I->beal_pm) i) ((X:I->idx->bool) i)
               (beal_pci_ctx_car (G:beal_pci_ctx) i) ((c:I->beal_body) i)
               ((x:I->idx->idx) i)`;
      `beal_pci_ctx_body (G:beal_pci_ctx)`] BEAL_PCI_FLE_ADD_LEFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      GEN_TAC THEN BEAL_PC_TYPING_TAC[];
      ASM_SMT_TAC[BEAL_PCI_FLE_COMAP]]]);;

let BEAL_PCI_READ_REALIZES_OF_FRAME = prove
 (`!(u:(I)net) (L:I->beal_pm) A R b c.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pci_read_realizes u L A R b /\
        (!e. &0 < e
             ==> eventually
                  (\i. beal_cone_body_frame_le (L i)
                         (beal_cone_env_carrier (A i)) (b i) (c i) e /\
                       beal_cone_body_frame_le (L i)
                         (beal_cone_env_carrier (A i)) (c i) (b i) e) u)
        ==> beal_pci_read_realizes u L A R c`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`] o
    GEN_REWRITE_RULE I [beal_pci_read_realizes]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_fle (u:(I)net) (L:I->beal_pm)
                 (\i. beal_cone_env_carrier ((A:I->beal_env) i)) b c /\
    beal_pci_fle u L (\i. beal_cone_env_carrier (A i)) c b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_fle; EVENTUALLY_MONO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `b:I->beal_body`; `c:I->beal_body`; `x:I->idx->idx`]
   BEAL_PCI_READ_REALIZATION_PRICE_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`; `G:beal_pci_ctx`;
    `c:I->beal_body`; `b:I->beal_body`; `x:I->idx->idx`]
   BEAL_PCI_READ_REALIZATION_PRICE_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  beal_pci_read_realization_asym_tac []);;

let BEAL_PCI_READ_REALIZES_UB = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S b c d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pci_read_realizes u L A R b /\ beal_pci_read_realizes u L A S c /\
        eventually
         (\i. beal_cone_body_frame_le (L i) (beal_cone_env_carrier (A i))
                                      (b i) (c i) (d i)) u
        ==> beal_pci_read_ub u L A R S d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]
   (GEN_REWRITE_RULE I [beal_pci_read_realizes]
     (ASSUME `beal_pci_read_realizes (u:(I)net) (L:I->beal_pm) A R b`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`G:beal_pci_ctx`; `x:I->idx->idx`]
   (GEN_REWRITE_RULE I [beal_pci_read_realizes]
     (ASSUME `beal_pci_read_realizes (u:(I)net) (L:I->beal_pm) A S c`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (beal_pci_ctx_price (L:I->beal_pm)
         (beal_pci_ctx_more L (G:beal_pci_ctx)
            (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                   (beal_pci_ctx_car G i) (b i) (x i))))
      (\i. beal_pci_ctx_price L
             (beal_pci_ctx_more L G
                (\i. beal_cone_body_comap (L i) (beal_cone_env_carrier (A i))
                       (beal_pci_ctx_car G i) (c i) (x i))) i + d i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_ASYM_PRE_EV THEN BEAL_PCI_FACTS_TAC THEN
    BEAL_PCI_EVENTUALLY_TAC THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
    REWRITE_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_COST THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [BEAL_PC_TYPING_TAC[];
      BEAL_PC_TYPING_TAC[];
      MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_LEFT THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [BEAL_PC_TYPING_TAC[];
        BEAL_PC_TYPING_TAC[];
        MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_COMAP THEN ASM_SIMP_TAC[]];
      MATCH_MP_TAC BEAL_CONE_BODY_SEP_ADD_RIGHT THEN ASM_REWRITE_TAC[] THEN
      BEAL_PC_TYPING_TAC[];
      MATCH_MP_TAC BEAL_CONE_BODY_SEP_ADD_RIGHT THEN ASM_REWRITE_TAC[] THEN
      BEAL_PC_TYPING_TAC[]];
    beal_pci_read_realization_asym_tac []]);;

(* From BEAL_PCI_READ_REALIZES_UB, BEAL_PCI_READ_LE_IFF_UB_ZERO and          *)
(* BEAL_CONE_BODY_FRAME_LE_OF_LE                                             *)
let BEAL_PCI_READ_REALIZES_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S b c.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        beal_pci_read_realizes u L A R b /\ beal_pci_read_realizes u L A S c /\
        eventually (\i. b i SUBSET c i) u
        ==> beal_pci_read_le R S`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_LE_IFF_UB_ZERO] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_REALIZES_UB; EVENTUALLY_MONO;
    BEAL_CONE_BODY_FRAME_LE_OF_LE; BEAL_PC_SERIES_PAIR]);;

let BEAL_PCI_READ_REALIZES_MK_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) A Y b f.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_groups Y /\
        (!i. beal_cone_body (L i) (group_carrier (Y i)) (b i)) /\
        beal_pc_valid (u,L) Y b /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i))
        ==> beal_pci_read_realizes u L A
              (beal_pci_read_mk u L A (beal_pci_request_of_body L Y b f))
              (\i. beal_cone_body_comap (L i) (group_carrier (Y i))
                     (beal_cone_env_carrier (A i)) (b i) (f i))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [beal_pci_read_realizes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `beal_pci_request_of_body (L:I->beal_pm) Y b f`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_MK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_REQUEST_OF_BODY];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `Y:I->(idx)group`; `G:beal_pci_ctx`;
    `b:I->beal_body`; `\(i:I) (z:idx). (f:I->idx->idx) i (x i z)`]
   BEAL_PCI_CTX_INC_OF_BODY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
  BEAL_PCI_FACTS_TAC THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_body_comap ((L:I->beal_pm) i)
            (beal_cone_env_carrier ((A:I->beal_env) i))
            (beal_pci_ctx_car (G:beal_pci_ctx) i)
            (beal_cone_body_comap (L i) (group_carrier ((Y:I->(idx)group) i))
               (beal_cone_env_carrier (A i)) (b i) (f i)) (x i) =
          beal_cone_body_comap (L i) (group_carrier (Y i))
            (beal_pci_ctx_car G i) (b i) (\z. f i (x i z))`
   (fun eq ->
      beal_pci_read_realization_asym_tac
       [beal_pci_ctx_charge; BEAL_PCI_REQUEST_OF_BODY_CLAUSES; eq]) THEN
  GEN_TAC THEN BEAL_PC_BODY_TAC[]);;

type_invention_error := false;;
