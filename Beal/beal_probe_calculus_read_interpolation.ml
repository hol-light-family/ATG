(* ========================================================================= *)
(* Blends of rigs and the interpolation relation between readings (joint     *)
(* convexity of the cost).                                                   *)
(*                                                                           *)
(*   beal_pci_read_blend u L A t R0 R1 Rm B r0 r1 rm                         *)
(*                                     a blend: the data B, r0, r1, rm       *)
(*   beal_pci_read_interp u L A t R0 R1 Rm                                   *)
(*                                     the interpolation relation            *)
(*                                                                           *)
(* The theorems (on the right the main statements a proof rests on):         *)
(*   BEAL_PCI_CTX_PRICE_SLIDE           BEAL_CONE_COSTS_COST_SLIDE           *)
(*   BEAL_PCI_MIX_EQ                                                         *)
(*   BEAL_PCI_CTX_PRICE_SHIFT_MIX       BEAL_CONE_COSTS_DRIFT_MIX            *)
(*   BEAL_PCI_READ_BLEND_EVAL           BEAL_PCI_CTX_PRICE_SLIDE             *)
(*   BEAL_PCI_READ_INTERP_EVAL          BEAL_PCI_READ_BLEND_EVAL             *)
(*   BEAL_PCI_READ_BLEND_INTERP                                              *)
(*   BEAL_PCI_READ_BLEND_REFL           BEAL_PCI_READ_MODELS_TICKET          *)
(*   BEAL_PCI_READ_BLEND_SUP            BEAL_PCI_READ_MODELS_SUP             *)
(*   BEAL_PCI_READ_INTERP_COST          BEAL_PCI_READ_INTERP_EVAL            *)
(*   BEAL_PCI_READ_INTERP_LE_SUP        BEAL_PCI_READ_LE_OF_EVAL             *)
(*   BEAL_PCI_READ_INTERP_REFL          BEAL_PCI_READ_BLEND_REFL             *)
(*   BEAL_PCI_READ_INTERP_SUP           BEAL_PCI_READ_BLEND_SUP              *)
(*   BEAL_PCI_READ_INTERP_OF_SLIDE      BEAL_PCI_READ_MODELS_BASIC           *)
(*   BEAL_PCI_READ_INTERP_TAP           BEAL_PCI_READ_INTERP_OF_SLIDE        *)
(*   BEAL_PCI_READ_INTERP_TICKET_SHIFT  BEAL_PCI_CTX_PRICE_SHIFT_MIX         *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; asymptotic quantities are  *)
(* representatives I->real with beal_asym_eq u, beal_asym_le u) are in the   *)
(* header of Beal/beal_probe_calculus_raw_probes.ml.                         *)
(* - A blend is a predicate on its data B, r0, r1, rm: three rigs on B that  *)
(*   model the three readings, with a slide of their bodies and the fee of   *)
(*   rm the mix of the fees of r0 and r1; the slide of the three bodies      *)
(*   holds eventually. A blend as a hypothesis is the predicate at           *)
(*   universally quantified data; that there is a blend is the existence of  *)
(*   the data. In beal_pci_read_interp the readings S0, S1, Sm are typed     *)
(*   inside the existential.                                                 *)
(* - The scalar action and the sum of asymptotic quantities are pointwise:   *)
(*   (1 - t) x + t y is \i. (&1 - t) * x i + t * y i; the constant e is      *)
(*   \i. e; t in [0,1] is &0 <= t /\ t <= &1; sites are a, b, c:real^2 with  *)
(*   c = (&1 - t) % a + t % b.                                               *)
(* - The sup of readings is the internal beal_pci_read_sup u L A R S of      *)
(*   Beal/beal_probe_calculus_read_logic.ml; for readings it is the          *)
(*   operation on predicates (BEAL_PCI_READ_SUP_PRED), which is how the      *)
(*   public laws BEAL_PC_READ_INTERP_... follow.                             *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_read u L A R   *)
(*   for every reading; beal_pc_envs A where no reading carries it;          *)
(*   beal_pci_ctx u L G with x typed on its carriers into the carriers of A  *)
(*   for the evaluations; the bodies b, c, bm of                             *)
(*   BEAL_PCI_READ_INTERP_OF_SLIDE are bodies at every index.                *)
(* - BEAL_PCI_CTX_PRICE_SLIDE: that the three contexts have the same         *)
(*   environments is two equations between beal_pci_ctx_env (as in           *)
(*   BEAL_PCI_CTX_PRICE_MID of Beal/beal_probe_calculus_decoupling.ml); the  *)
(*   slide is on the carriers of Gm.                                         *)
(* - BEAL_PCI_READ_BLEND_EVAL, _READ_BLEND_INTERP, _READ_BLEND_SUP: the      *)
(*   readings are typed by hypotheses (the predicate beal_pci_read_blend     *)
(*   does not say it). BEAL_PCI_READ_BLEND_INTERP has no hypothesis          *)
(*   beal_pc_series (u,L) (proved without).                                  *)
(*                                                                           *)
(* The cost laws (Beal/beal_cone.ml). No statement of this file mentions     *)
(* them. Two proofs cite laws: BEAL_PCI_CTX_PRICE_SLIDE uses                 *)
(* BEAL_CONE_COSTS_COST_SLIDE and BEAL_PCI_CTX_PRICE_SHIFT_MIX uses          *)
(* BEAL_CONE_COSTS_DRIFT_MIX. So this file has the needs line of             *)
(* Beal/beal_cone.ml (no cycle: no file in its needs closure is a probe      *)
(* file, and it is already loaded by                                         *)
(* Beal/beal_probe_calculus_free_probes.ml below). Inputs:                   *)
(* Beal/beal_probe_calculus_read_model.ml,                                   *)
(* Beal/beal_probe_calculus_read_raise.ml and Beal/beal_cone.ml.             *)
(*                                                                           *)
(* Lemmas: BEAL_PCI_READ_INTERPOLATION_MIX_ARITH, _BLEND_ARITH,              *)
(* _INTERP_ARITH, _FEE_ARITH, _LE_SUP_ARITH (the linear arithmetic of        *)
(* BEAL_PCI_CTX_PRICE_SHIFT_MIX, BEAL_PCI_READ_BLEND_EVAL,                   *)
(* _READ_INTERP_EVAL, _READ_BLEND_SUP, _READ_INTERP_LE_SUP on variables for  *)
(* the sequences, with the symbolic coefficients &1 - t and t scaled by      *)
(* BEAL_ASYM_EQ_LMUL, BEAL_ASYM_LE_LMUL; they are instantiated with ISPECL,  *)
(* so that alpha-equivalent sequences are identified by the kernel) and the  *)
(* OCaml test beal_pci_read_interpolation_has (picks the assumption that     *)
(* mentions a constant).                                                     *)
(* Proofs. The blend data are explicit witnesses: the ticket rigs of a       *)
(* representing request on its seed environments (BEAL_PCI_READ_BLEND_REFL,  *)
(* _READ_INTERP_TICKET_SHIFT), the join rigs on the product environments     *)
(* (_READ_BLEND_SUP), the basic rigs on the unit atoms                       *)
(* (_READ_INTERP_OF_SLIDE).                                                  *)
(*                                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 26 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_model.ml";;
needs "Beal/beal_probe_calculus_read_raise.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* A blend of R0, R1, Rm at t: the data (B, r0, r1, rm); the conditions are  *)
(* the three rigs, that they model the readings, the slide and the fee       *)
let beal_pci_read_blend = new_definition
 `beal_pci_read_blend (u:(I)net) (L:I->beal_pm) (A:I->beal_env) (t:real)
                     (R0:beal_probe) (R1:beal_probe) (Rm:beal_probe)
                     (B:I->beal_env) (r0:beal_pci_rig) (r1:beal_pci_rig)
                     (rm:beal_pci_rig) <=>
    beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B r0 /\
    beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B r1 /\
    beal_pci_rig u L (\i. beal_cone_env_carrier (A i)) B rm /\
    beal_pci_read_models u L A B R0 r0 /\
    beal_pci_read_models u L A B R1 r1 /\
    beal_pci_read_models u L A B Rm rm /\
    eventually
     (\i. beal_cone_body_slide (L i) t
            (ixprod (beal_cone_env_carrier (A i)) (beal_cone_env_carrier (B i)))
            (beal_pci_rig_body r0 i) (beal_pci_rig_body r1 i)
            (beal_pci_rig_body rm i)) u /\
    beal_asym_eq u (beal_pci_rig_fee rm)
      (\i. (&1 - t) * beal_pci_rig_fee r0 i + t * beal_pci_rig_fee r1 i)`;;

(* The interpolation relation *)
let beal_pci_read_interp = new_definition
 `beal_pci_read_interp (u:(I)net) (L:I->beal_pm) (A:I->beal_env) (t:real)
                      (R0:beal_probe) (R1:beal_probe) (Rm:beal_probe) <=>
    !e. &0 < e
        ==> ?S0 S1 Sm.
              beal_pci_read u L A S0 /\ beal_pci_read u L A S1 /\
              beal_pci_read u L A Sm /\
              (?B r0 r1 rm. beal_pci_read_blend u L A t S0 S1 Sm B r0 r1 rm) /\
              beal_pci_read_ub u L A S0 R0 (\i. e) /\
              beal_pci_read_ub u L A S1 R1 (\i. e) /\
              beal_pci_read_ub u L A Rm Sm (\i. e)`;;

(* ------------------------------------------------------------------------- *)
(* Prices of contexts under slides and mixed shifts.                         *)
(* ------------------------------------------------------------------------- *)

(* The price under a slide (three contexts with the same environments).      *)
(* From the cost law BEAL_CONE_COSTS_COST_SLIDE.                             *)
let BEAL_PCI_CTX_PRICE_SLIDE = prove
 (`!(u:(I)net) (L:I->beal_pm) G0 G1 Gm t.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G0 /\ beal_pci_ctx u L G1 /\
        beal_pci_ctx u L Gm /\ &0 <= t /\ t <= &1 /\
        beal_pci_ctx_env G0 = beal_pci_ctx_env Gm /\
        beal_pci_ctx_env G1 = beal_pci_ctx_env Gm /\
        eventually
         (\i. beal_cone_body_slide (L i) t (beal_pci_ctx_car Gm i)
                (beal_pci_ctx_body G0 i) (beal_pci_ctx_body G1 i)
                (beal_pci_ctx_body Gm i)) u
        ==> beal_asym_le u (beal_pci_ctx_price L Gm)
              (\i. (&1 - t) * beal_pci_ctx_price L G0 i +
                   t * beal_pci_ctx_price L G1 i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_ctx; BEAL_PC_SERIES_PAIR; beal_pci_ctx_price; beal_pci_ctx_car;
    beal_pci_ctx_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(fun th ->
    try REWRITE_RULE[ASSUME `FST(G0:beal_pci_ctx) = FST(Gm:beal_pci_ctx)`;
                     ASSUME `FST(G1:beal_pci_ctx) = FST(Gm:beal_pci_ctx)`] th
    with Failure _ -> th) THEN
  MATCH_MP_TAC BEAL_ASYM_PRE_EV THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   ((=) `eventually:(I->bool)->(I)net->bool` o fst o strip_comb o concl))) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_CONE_COSTS_COST_SLIDE]);;

let BEAL_PCI_MIX_EQ = prove
 (`!(u:(I)net) t x. beal_asym_eq u (\i. (&1 - t) * x i + t * x i) x`,
  REWRITE_TAC[REAL_ARITH `(&1 - t) * x + t * x:real = x`; ETA_AX;
              BEAL_ASYM_EQ_REFL]);;

(* The linear arithmetic of BEAL_PCI_CTX_PRICE_SHIFT_MIX, on variables (the  *)
(* tactic does not identify alpha-equivalent sequences; the coefficients     *)
(* &1 - t and t are symbolic, any sign: BEAL_ASYM_EQ_LMUL)                   *)
let BEAL_PCI_READ_INTERPOLATION_MIX_ARITH = prove
 (`!(u:(I)net) t pc pa pb p dc da db.
        beal_asym_eq u pc (\i. p i + dc i) /\
        beal_asym_eq u pa (\i. p i + da i) /\
        beal_asym_eq u pb (\i. p i + db i) /\
        (!i. dc i = (&1 - t) * da i + t * db i)
        ==> beal_asym_eq u pc (\i. (&1 - t) * pa i + t * pb i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `&1 - t`; `pa:I->real`;
                 `\i:I. (p:I->real) i + da i`] BEAL_ASYM_EQ_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `t:real`; `pb:I->real`;
                 `\i:I. (p:I->real) i + db i`] BEAL_ASYM_EQ_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_eq (u:(I)net) pc (\i. p i + dc i)`;
    ASSUME `beal_asym_eq (u:(I)net) (\i. (&1 - t) * pa i)
                         (\i. (&1 - t) * (p i + da i))`;
    ASSUME `beal_asym_eq (u:(I)net) (\i. t * pb i) (\i. t * (p i + db i))`;
    ASSUME `!i:I. dc i = (&1 - t) * da i + t * db i`]);;

(* The price under a mixed shift (any real t) *)
let BEAL_PCI_CTX_PRICE_SHIFT_MIX = prove
 (`!(u:(I)net) (L:I->beal_pm) G t a b c.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        c = (&1 - t) % a + t % b
        ==> beal_asym_eq u
              (beal_pci_ctx_price L (beal_pci_ctx_shift L G (\i. c)))
              (\i. (&1 - t) *
                   beal_pci_ctx_price L (beal_pci_ctx_shift L G (\i. a)) i +
                   t * beal_pci_ctx_price L (beal_pci_ctx_shift L G (\i. b)) i)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_INTERPOLATION_MIX_ARITH THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_price (L:I->beal_pm) G`;
    `\i:I. beal_cone_env_drift (beal_pci_ctx_env (G:beal_pci_ctx) i) ((&1 - t) % a + t
    % b)`; `\i:I. beal_cone_env_drift (beal_pci_ctx_env (G:beal_pci_ctx) i) a`;
    `\i:I. beal_cone_env_drift (beal_pci_ctx_env (G:beal_pci_ctx) i) b`] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_PRICE_SHIFT; BEAL_CONE_COSTS_DRIFT_MIX;
    BEAL_PCI_CTX_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Blends and the interpolation relation. A blend is the predicate           *)
(* beal_pci_read_blend u L A t R0 R1 Rm B r0 r1 rm on its data; that there   *)
(* is a blend is the existence of the data.                                  *)
(* ------------------------------------------------------------------------- *)

(* The linear arithmetic of BEAL_PCI_READ_BLEND_EVAL, on variables *)
let BEAL_PCI_READ_INTERPOLATION_BLEND_ARITH = prove
 (`!(u:(I)net) t em e0 e1 pm p0 p1 pg fm f0 f1.
        beal_asym_eq u em (\i. pm i - pg i - fm i) /\
        beal_asym_eq u e0 (\i. p0 i - pg i - f0 i) /\
        beal_asym_eq u e1 (\i. p1 i - pg i - f1 i) /\
        beal_asym_le u pm (\i. (&1 - t) * p0 i + t * p1 i) /\
        beal_asym_eq u fm (\i. (&1 - t) * f0 i + t * f1 i)
        ==> beal_asym_le u em (\i. (&1 - t) * e0 i + t * e1 i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `&1 - t`; `e0:I->real`;
                 `\i:I. (p0:I->real) i - pg i - f0 i`] BEAL_ASYM_EQ_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `t:real`; `e1:I->real`;
                 `\i:I. (p1:I->real) i - pg i - f1 i`] BEAL_ASYM_EQ_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The assumption of the goal that mentions the constant c (for picking one  *)
(* of several eventual facts)                                                *)
let beal_pci_read_interpolation_has (c:string) (th:thm) : bool =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) (concl th);;

let BEAL_PCI_READ_BLEND_EVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) A G t R0 R1 Rm B r0 r1 rm x.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\
        beal_pci_read_blend u L A t R0 R1 Rm B r0 r1 rm /\
        &0 <= t /\ t <= &1 /\ beal_pci_ctx u L G /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_le u (beal_pci_ctx_eval u L G A Rm x)
              (\i. (&1 - t) * beal_pci_ctx_eval u L G A R0 x i +
                   t * beal_pci_ctx_eval u L G A R1 x i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_read_blend] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  MATCH_MP_TAC BEAL_PCI_READ_INTERPOLATION_BLEND_ARITH THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_run L (\i.
    beal_cone_env_carrier (A i)) G B rm x)`;
    `beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_run L (\i. beal_cone_env_carrier
    (A i)) G B r0 x)`; `beal_pci_ctx_price (L:I->beal_pm) (beal_pci_ctx_run L (\i.
    beal_cone_env_carrier (A i)) G B r1 x)`; `beal_pci_ctx_price (L:I->beal_pm) G`;
    `beal_pci_rig_fee (rm:beal_pci_rig)`; `beal_pci_rig_fee (r0:beal_pci_rig)`;
    `beal_pci_rig_fee (r1:beal_pci_rig)`] THEN ASM_REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_pci_read_models];
    ASM_SMT_TAC[beal_pci_read_models];
    ASM_SMT_TAC[beal_pci_read_models];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_PRICE_SLIDE THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_RUN; BEAL_PCI_CTX_RUN_CLAUSES] THEN
  BEAL_PCI_FACTS_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
   (beal_pci_read_interpolation_has "beal_cone_body_slide")) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_REFL THEN BEAL_PC_TYPING_TAC[];
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[]]);;

(* The linear arithmetic of BEAL_PCI_READ_INTERP_EVAL, on variables *)
let BEAL_PCI_READ_INTERPOLATION_INTERP_ARITH = prove
 (`!(u:(I)net) t e em e0 e1 sm s0 s1.
        &0 <= t /\ t <= &1 /\
        beal_asym_le u em (\i. sm i + e / &2) /\
        beal_asym_le u sm (\i. (&1 - t) * s0 i + t * s1 i) /\
        beal_asym_le u s0 (\i. e0 i + e / &2) /\
        beal_asym_le u s1 (\i. e1 i + e / &2)
        ==> beal_asym_le u em (\i. ((&1 - t) * e0 i + t * e1 i) + e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `&1 - t`; `s0:I->real`;
                 `\i:I. (e0:I->real) i + e / &2`] BEAL_ASYM_LE_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `t:real`; `s1:I->real`;
                 `\i:I. (e1:I->real) i + e / &2`] BEAL_ASYM_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_SUB_LE] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_READ_INTERP_EVAL = prove
 (`!(u:(I)net) (L:I->beal_pm) A G t R0 R1 Rm x.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\
        beal_pci_read_interp u L A t R0 R1 Rm /\
        &0 <= t /\ t <= &1 /\ beal_pci_ctx u L G /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_le u (beal_pci_ctx_eval u L G A Rm x)
              (\i. (&1 - t) * beal_pci_ctx_eval u L G A R0 x i +
                   t * beal_pci_ctx_eval u L G A R1 x i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_read_interp] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:beal_probe` (X_CHOOSE_THEN `S1:beal_probe`
   (X_CHOOSE_THEN `Sm:beal_probe` MP_TAC))) THEN
  REWRITE_TAC[beal_pci_read_ub] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_INTERPOLATION_INTERP_ARITH THEN
  MAP_EVERY EXISTS_TAC [`beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A Sm x`;
    `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A S0 x`;
    `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A S1 x`] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_BLEND_EVAL]);;

(* A blend gives the interpolation relation (the blend itself, with          *)
(* BEAL_PCI_READ_UB_REFL weakened to the constant e)                         *)
let BEAL_PCI_READ_BLEND_INTERP = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R0 R1 Rm B r0 r1 rm.
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\
        beal_pci_read_blend u L A t R0 R1 Rm B r0 r1 rm
        ==> beal_pci_read_interp u L A t R0 R1 Rm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_pci_read_interp] THEN
  ASM_SMT_TAC[BEAL_PCI_READ_UB_WEAKEN; BEAL_PCI_READ_UB_REFL;
    BEAL_ASYM_MONOTONE_MK]);;

let BEAL_PCI_READ_BLEND_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> ?B r0 r1 rm. beal_pci_read_blend u L A t R R R B r0 r1 rm`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_pci_read]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:beal_pci_request` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pci_raw_env (beal_pci_request_raw (p:beal_pci_request))`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i)) p`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i)) p`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
                         p`] THEN
  REWRITE_TAC[beal_pci_read_blend] THEN
  ASM_SMT_TAC[BEAL_PCI_RIG_TICKET; BEAL_PCI_READ_MODELS_TICKET; ALWAYS_EVENTUALLY;
    BEAL_CONE_BODY_SLIDE_REFL; beal_pci_rig; BEAL_ASYM_EQ_SYM; BEAL_PCI_MIX_EQ]);;

(* The linear arithmetic of the fees in BEAL_PCI_READ_BLEND_SUP *)
let BEAL_PCI_READ_INTERPOLATION_FEE_ARITH = prove
 (`!(u:(I)net) t fm f0 f1 gm g0 g1.
        beal_asym_eq u fm (\i. (&1 - t) * f0 i + t * f1 i) /\
        beal_asym_eq u gm (\i. (&1 - t) * g0 i + t * g1 i)
        ==> beal_asym_eq u (\i. fm i + gm i)
              (\i. (&1 - t) * (f0 i + g0 i) + t * (f1 i + g1 i))`,
  REPEAT STRIP_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The sup of two blends (the sup is the internal beal_pci_read_sup) *)
let BEAL_PCI_READ_BLEND_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R0 R1 Rm S0 S1 Sm B r0 r1 rm B' s0 s1 sm.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\ beal_pci_read u L A S0 /\
        beal_pci_read u L A S1 /\ beal_pci_read u L A Sm /\
        beal_pci_read_blend u L A t R0 R1 Rm B r0 r1 rm /\
        beal_pci_read_blend u L A t S0 S1 Sm B' s0 s1 sm
        ==> ?B'' q0 q1 qm.
               beal_pci_read_blend u L A t
                 (beal_pci_read_sup u L A R0 S0)
                 (beal_pci_read_sup u L A R1 S1)
                 (beal_pci_read_sup u L A Rm Sm) B'' q0 q1 qm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_read_blend] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  MAP_EVERY EXISTS_TAC
   [`\i:I. beal_cone_env_prod ((B:I->beal_env) i) (B' i)`;
    `beal_pci_rig_join (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
                       B B' r0 s0`;
    `beal_pci_rig_join (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
                       B B' r1 s1`;
    `beal_pci_rig_join (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
                       B B' rm sm`] THEN
  ASM_SIMP_TAC[BEAL_PCI_RIG_JOIN; BEAL_PCI_READ_MODELS_SUP; BEAL_PCI_RIG_JOIN_CLAUSES;
    BEAL_CONE_ENV_PROD] THEN
  CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (beal_pci_read_interpolation_has "beal_cone_body_slide"))) THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[];
    ASM_SIMP_TAC[BEAL_PCI_READ_INTERPOLATION_FEE_ARITH; ETA_AX]]);;

(* The convexity of the cost (from BEAL_PCI_READ_INTERP_EVAL at the base     *)
(* context)                                                                  *)
let BEAL_PCI_READ_INTERP_COST = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R0 R1 Rm.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\
        beal_pci_read_interp u L A t R0 R1 Rm /\ &0 <= t /\ t <= &1
        ==> beal_asym_le u (beal_pci_read_cost u L A Rm)
              (\i. (&1 - t) * beal_pci_read_cost u L A R0 i +
                   t * beal_pci_read_cost u L A R1 i)`,
  ASM_SIMP_TAC[beal_pci_read_cost; BEAL_PCI_READ_ENVS; BEAL_PCI_CTX_BASE;
    BEAL_PCI_READ_INTERP_EVAL; BEAL_PCI_CTX_ASSIGNS_BASE]);;

(* The linear arithmetic of BEAL_PCI_READ_INTERP_LE_SUP, on variables *)
let BEAL_PCI_READ_INTERPOLATION_LE_SUP_ARITH = prove
 (`!(u:(I)net) t em e0 e1 es.
        &0 <= t /\ t <= &1 /\
        beal_asym_le u e0 es /\ beal_asym_le u e1 es /\
        beal_asym_eq u es (\i. &0) /\
        beal_asym_le u em (\i. (&1 - t) * e0 i + t * e1 i)
        ==> beal_asym_le u em (\i. &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net) e0 (\i. &0) /\ beal_asym_le u e1 (\i. &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `&1 - t`; `e0:I->real`; `\i:I. &0`]
    BEAL_ASYM_LE_LMUL) THEN
  MP_TAC(ISPECL [`u:(I)net`; `t:real`; `e1:I->real`; `\i:I. &0`]
    BEAL_ASYM_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_SUB_LE; REAL_MUL_RZERO] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PCI_READ_INTERP_LE_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R0 R1 Rm.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\
        beal_pci_read_interp u L A t R0 R1 Rm /\ &0 <= t /\ t <= &1
        ==> beal_pci_read_le Rm (beal_pci_read_sup u L A R0 R1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_LE_OF_EVAL THEN
  MAP_EVERY EXISTS_TAC [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_SUP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_INTERPOLATION_LE_SUP_ARITH THEN
  MAP_EVERY EXISTS_TAC [`t:real`; `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A R0
    x`; `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A R1 x`;
    `beal_pci_ctx_eval (u:(I)net) (L:I->beal_pm) G A (beal_pci_read_sup u L A R0 R1)
    x`] THEN ASM_SIMP_TAC[BEAL_PCI_CTX_EVAL_MONO; BEAL_PCI_READ_SUP;
    BEAL_PCI_READ_LE_SUP_LEFT; BEAL_PCI_READ_LE_SUP_RIGHT;
    BEAL_PCI_READ_INTERP_EVAL]);;

(* The relation is reflexive (any real t; from BEAL_PCI_READ_BLEND_REFL and  *)
(* BEAL_PCI_READ_BLEND_INTERP)                                               *)
let BEAL_PCI_READ_INTERP_REFL = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> beal_pci_read_interp u L A t R R R`,
  ASM_SMT_TAC[BEAL_PCI_READ_BLEND_REFL; BEAL_PCI_READ_BLEND_INTERP]);;

(* The relation and sups (from BEAL_PCI_READ_BLEND_SUP and                   *)
(* BEAL_PCI_READ_UB_SUP at e / 2)                                            *)
let BEAL_PCI_READ_INTERP_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A t R0 R1 Rm S0 S1 Sm.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R0 /\ beal_pci_read u L A R1 /\
        beal_pci_read u L A Rm /\ beal_pci_read u L A S0 /\
        beal_pci_read u L A S1 /\ beal_pci_read u L A Sm /\
        beal_pci_read_interp u L A t R0 R1 Rm /\
        beal_pci_read_interp u L A t S0 S1 Sm
        ==> beal_pci_read_interp u L A t
              (beal_pci_read_sup u L A R0 S0) (beal_pci_read_sup u L A R1 S1)
              (beal_pci_read_sup u L A Rm Sm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pci_read_interp] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:beal_probe` (X_CHOOSE_THEN `U1:beal_probe`
   (X_CHOOSE_THEN `Um:beal_probe` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `V0:beal_probe` (X_CHOOSE_THEN `V1:beal_probe`
   (X_CHOOSE_THEN `Vm:beal_probe` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pci_read_sup (u:(I)net) (L:I->beal_pm) A U0 V0`;
    `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) A U1 V1`;
    `beal_pci_read_sup (u:(I)net) (L:I->beal_pm) A Um Vm`] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_SUP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_BLEND_SUP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                   `U0:beal_probe`; `R0:beal_probe`; `V0:beal_probe`;
                   `S0:beal_probe`; `\i:I. e / &2`; `\i:I. e / &2`]
          BEAL_PCI_READ_UB_SUP);
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                   `U1:beal_probe`; `R1:beal_probe`; `V1:beal_probe`;
                   `S1:beal_probe`; `\i:I. e / &2`; `\i:I. e / &2`]
          BEAL_PCI_READ_UB_SUP);
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                   `Rm:beal_probe`; `Um:beal_probe`; `Sm:beal_probe`;
                   `Vm:beal_probe`; `\i:I. e / &2`; `\i:I. e / &2`]
          BEAL_PCI_READ_UB_SUP)] THEN
  ASM_REWRITE_TAC[REAL_HALF]);;

(* The relation from a slide of bodies (the typing of the three families b,  *)
(* c, bm at every index is a hypothesis)                                     *)
let BEAL_PCI_READ_INTERP_OF_SLIDE = prove
 (`!(u:(I)net) (L:I->beal_pm) A R S Rm b c bm t.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\
        beal_pci_read u L A Rm /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (c i)) /\
        (!i. beal_cone_body (L i) (beal_cone_env_carrier (A i)) (bm i)) /\
        beal_pci_read_realizes u L A R b /\
        beal_pci_read_realizes u L A S c /\
        beal_pci_read_realizes u L A Rm bm /\
        eventually
         (\i. beal_cone_body_slide (L i) t (beal_cone_env_carrier (A i))
                                   (b i) (c i) (bm i)) u
        ==> beal_pci_read_interp u L A t R S Rm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_BLEND_INTERP THEN
  MAP_EVERY EXISTS_TAC
   [`\i:I. beal_cone_env_atom beal_cone_sector_default {ixunit}`;
    `beal_pci_rig_basic (L:I->beal_pm) (\i. beal_cone_env_carrier (A i)) b`;
    `beal_pci_rig_basic (L:I->beal_pm) (\i. beal_cone_env_carrier (A i)) c`;
    `beal_pci_rig_basic (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
                        bm`] THEN
  ASM_REWRITE_TAC[beal_pci_read_blend] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_pc_envs] o
              MATCH_MP BEAL_PCI_READ_ENVS) THEN
  ASM_SIMP_TAC[BEAL_PCI_RIG_BASIC; BEAL_PCI_READ_MODELS_BASIC;
    BEAL_PCI_RIG_BASIC_CLAUSES; BEAL_CONE_ENV_ATOM] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check
      (beal_pci_read_interpolation_has "beal_cone_body_slide")) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN ASM_REWRITE_TAC[] THEN
    BEAL_PC_TYPING_TAC[];
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; BEAL_ASYM_EQ_REFL]]);;

(* The relation for taps (f with values in any type; any real t). From       *)
(* BEAL_PCI_READ_INTERP_OF_SLIDE, BEAL_PCI_READ_REALIZES_TAP and             *)
(* BEAL_CONE_BODY_SLIDE_TAP.                                                 *)
let BEAL_PCI_READ_INTERP_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A t a b c (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        c = (&1 - t) % a + t % b
        ==> beal_pci_read_interp u L A t
              (beal_pci_read_tap u L A a f) (beal_pci_read_tap u L A b f)
              (beal_pci_read_tap u L A c f)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_INTERP_OF_SLIDE THEN
  ASM_SMT_TAC[BEAL_PCI_READ_TAP; BEAL_PCI_READ_REALIZES_TAP;
    BEAL_PC_SERIES_PAIR; beal_pc_envs; BEAL_CONE_BODY_TAP; ALWAYS_EVENTUALLY;
    BEAL_CONE_BODY_SLIDE_TAP]);;

(* The relation for shifted tickets (p a request on the carriers of A; any   *)
(* real t)                                                                   *)
let BEAL_PCI_READ_INTERP_TICKET_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) A t a b c p.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        c = (&1 - t) % a + t % b
        ==> beal_pci_read_interp u L A t
              (beal_pci_read_mk u L A (beal_pci_request_shift L p (\i. a)))
              (beal_pci_read_mk u L A (beal_pci_request_shift L p (\i. b)))
              (beal_pci_read_mk u L A (beal_pci_request_shift L p (\i. c)))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_BLEND_INTERP THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pci_raw_env (beal_pci_request_raw (p:beal_pci_request))`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
       (beal_pci_request_shift L p (\i. a))`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
       (beal_pci_request_shift L p (\i. b))`;
    `beal_pci_rig_ticket (L:I->beal_pm) (\i. beal_cone_env_carrier (A i))
       (beal_pci_request_shift L p (\i. (&1 - t) % a + t % b))`] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_MK; beal_pci_read_blend; BEAL_PCI_REQUEST_SHIFT] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  SUBGOAL_THEN
   `!s. beal_pci_rig (u:(I)net) (L:I->beal_pm)
          (\i. beal_cone_env_carrier (A i))
          (beal_pci_raw_env (beal_pci_request_raw p))
          (beal_pci_rig_ticket L (\i. beal_cone_env_carrier (A i))
             (beal_pci_request_shift L p s)) /\
        beal_pci_read_models u L A
          (beal_pci_raw_env (beal_pci_request_raw p))
          (beal_pci_read_mk u L A (beal_pci_request_shift L p s))
          (beal_pci_rig_ticket L (\i. beal_cone_env_carrier (A i))
             (beal_pci_request_shift L p s))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[BEAL_PCI_RIG_TICKET; BEAL_PCI_READ_MODELS_TICKET;
     BEAL_PCI_REQUEST_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT_CLAUSES;
       BEAL_PCI_REQUEST_SHIFT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_request]) THEN
  BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_RIG_TICKET_CLAUSES; BEAL_PCI_REQUEST_SHIFT_CLAUSES;
    BEAL_PCI_RAW_SHIFT_CLAUSES] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_BODY_SLIDE_SHIFT; BEAL_CONE_BODY_SLIDE_REFL];
      REWRITE_TAC[] THEN BEAL_PC_TYPING_TAC[]];
    ASM_SIMP_TAC[BEAL_PCI_RAW_SEED_SHIFT; BEAL_PCI_CTX_PRICE_SHIFT_MIX;
      BEAL_PCI_RAW_SEED]]);;

type_invention_error := false;;
