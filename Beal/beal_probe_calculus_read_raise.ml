(* ========================================================================= *)
(* Raising a reading by a shift of the temperature.                          *)
(*                                                                           *)
(*   beal_pci_request_shift L p s    the request p shifted by s              *)
(*   beal_pci_read_raise u L A R t   the reading R raised by t (the ticket   *)
(*                                   and the letter are raised)              *)
(*                                                                           *)
(* The theorems: BEAL_PCI_REQUEST_SHIFT_CLAUSES (the components of the       *)
(* shifted request, projections folded), BEAL_PCI_REQUEST_SHIFT (the shift   *)
(* of a request is a request; from BEAL_PCI_RAW_SHIFT of                     *)
(* Beal/beal_probe_calculus_constructors.ml), BEAL_PCI_READ_RAISE (the raise *)
(* of a reading is a reading; from BEAL_PCI_READ_SUP, BEAL_PCI_READ_TAP,     *)
(* BEAL_PCI_READ_MK); then BEAL_PCI_WORLD_SEES_TAP_SUP_SHIFT,                *)
(* BEAL_PCI_WORLD_SEES_RAISE, BEAL_PCI_READ_COST_RAISE.                      *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with beal_asym_eq  *)
(* u, beal_asym_le u) are in the head of                                     *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - The shift up by t is beal_cone_up t, as a constant sequence \i.         *)
(*   beal_cone_up t; the world W shifted down by it is beal_pci_world_shift  *)
(*   W (--(beal_cone_up t)); the identity map is \(i:I) (x:idx). x.          *)
(* - The sup is the INTERNAL one (the definition of beal_pci_read_raise uses *)
(*   it); the public laws BEAL_PC_WORLD_SEES_RAISE, BEAL_PC_READ_COST_RAISE  *)
(*   of Beal/beal_probe_calculus_reading_laws_c.ml are these statements at   *)
(*   FST L, SND L (no bridge is needed: raise, tap, cost are defined through *)
(*   the model).                                                             *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_read u L A R;  *)
(*   beal_pc_envs A and beal_pci_request u L (carriers of A) p where a       *)
(*   request is given.                                                       *)
(* - BEAL_PCI_WORLD_SEES_TAP_SUP_SHIFT, BEAL_PCI_WORLD_SEES_RAISE: no        *)
(*   hypothesis on W and x. Both sides are normalized readings, at W and at  *)
(*   the shifted world, and a shifted world is a world iff W is              *)
(*   (BEAL_PCI_WORLD_SHIFT of                                                *)
(*   Beal/beal_probe_calculus_saturation_typing.ml).                         *)
(*                                                                           *)
(* The proof of BEAL_PCI_READ_COST_RAISE chains its five asymptotic          *)
(* equations with the proof tool beal_pci_read_raise_asym_tac (the pattern   *)
(* of Beal/beal_probe_calculus_read_realization.ml).                         *)
(* Inputs: Beal/beal_probe_calculus_read_tap.ml.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_pci_request_shift = new_definition
 `beal_pci_request_shift (L:I->beal_pm) (p:beal_pci_request) (s:I->real^2) =
    (beal_pci_request_grp p,
     beal_pci_raw_shift L (beal_pci_request_grp p) (beal_pci_request_raw p) s,
     beal_pci_request_fun p)`;;

(* The raise of R by t: raise the ticket and the letter *)
let beal_pci_read_raise = new_definition
 `beal_pci_read_raise (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                     (R:beal_probe) (t:real) =
    beal_pci_read_sup u L A
      (beal_pci_read_tap u L A (beal_cone_up t) (\(i:I) (x:idx). x))
      (beal_pci_read_mk u L A
         (beal_pci_request_shift L (beal_pci_read_rep u L A R)
                                (\i. beal_cone_up t)))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses and typing.                                             *)
(* ------------------------------------------------------------------------- *)

(* The components of the shifted request, projections folded *)
let BEAL_PCI_REQUEST_SHIFT_CLAUSES = prove
 (`(!(L:I->beal_pm) p s.
        beal_pci_request_grp (beal_pci_request_shift L p s) =
        beal_pci_request_grp p) /\
   (!(L:I->beal_pm) p s.
        beal_pci_request_raw (beal_pci_request_shift L p s) =
        beal_pci_raw_shift L (beal_pci_request_grp p)
                           (beal_pci_request_raw p) s) /\
   (!(L:I->beal_pm) p s.
        beal_pci_request_fun (beal_pci_request_shift L p s) =
        beal_pci_request_fun p)`,
  REWRITE_TAC[beal_pci_request_shift; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

(* The shift of a request is a request (from BEAL_PCI_RAW_SHIFT) *)
let BEAL_PCI_REQUEST_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) X p s.
        beal_pc_series (u,L) /\ beal_pci_request u L X p
        ==> beal_pci_request u L X (beal_pci_request_shift L p s)`,
  SIMP_TAC[beal_pci_request; BEAL_PCI_REQUEST_SHIFT_CLAUSES;
    BEAL_PCI_RAW_SHIFT]);;

(* The raise of a reading is a reading *)
let BEAL_PCI_READ_RAISE = prove
 (`!(u:(I)net) (L:I->beal_pm) A R t.
        beal_pc_series (u,L) /\ beal_pci_read u L A R
        ==> beal_pci_read u L A (beal_pci_read_raise u L A R t)`,
  ASM_SMT_TAC[beal_pci_read_raise; BEAL_PCI_READ_ENVS; BEAL_PCI_READ_SUP;
    BEAL_PCI_READ_TAP; BEAL_PCI_READ_MK; BEAL_PCI_REQUEST_SHIFT;
    BEAL_PCI_READ_REP]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_WORLD_SEES_TAP_SUP_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) W A t p x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\ &0 <= t
        ==> (beal_pci_world_sees W
               (beal_pci_read_sup u L A
                  (beal_pci_read_tap u L A (beal_cone_up t)
                                     (\(i:I) (x:idx). x))
                  (beal_pci_read_mk u L A
                     (beal_pci_request_shift L p (\i. beal_cone_up t)))) x <=>
             beal_pci_world_sees
               (beal_pci_world_shift W (--(beal_cone_up t)))
               (beal_pci_read_mk u L A p) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_SEES_SUP; BEAL_PCI_READ_TAP; BEAL_PCI_READ_MK;
    BEAL_PCI_REQUEST_SHIFT; BEAL_PCI_WORLD_SEES_TAP; BEAL_PCI_WORLD_SEES_MK;
    BEAL_PCI_REQUEST_SHIFT_CLAUSES; BEAL_PCI_WORLD_SHIFT; ETA_AX] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i:I. beal_cone_env_carrier ((A:I->beal_env) i))
                (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pci_world_assigns (u:(I)net) (L:I->beal_pm)
      (beal_pci_world_shift W (--beal_cone_up t)) A x <=>
    beal_pci_world_assigns u L W A x /\
    beal_pci_world_at u L W (beal_cone_up t) x`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_pci_world_shift; beal_pci_world_at;
      BEAL_PCI_WORLD_ASSIGNS_SHIFT; BEAL_PCI_WORLD_ASSIGNS_IFF;
      VECTOR_NEG_NEG] THEN
    ASM_SMT_TAC[BEAL_PCI_WORLD_AT_COOL; beal_pci_world_at; BEAL_CONE_TEMP_UP;
      BEAL_CONE_TEMP_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_world_supplies (u:(I)net) (L:I->beal_pm) W
      (beal_pci_request_grp p)
      (beal_pci_raw_shift L (beal_pci_request_grp p) (beal_pci_request_raw p)
                          (\i. beal_cone_up t))
      (\i w. beal_pci_request_fun p i ((x:beal_val) i w)) <=>
    beal_pci_world_supplies u L (beal_pci_world_shift W (--beal_cone_up t))
      (beal_pci_request_grp p) (beal_pci_request_raw p)
      (\i w. beal_pci_request_fun p i (x i w))`
  SUBST1_TAC THENL
   [ALL_TAC; CONV_TAC TAUT] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_request]) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_world_shift (W:beal_pc_world) (--beal_cone_up t)`;
    `beal_pci_request_grp (p:beal_pci_request)`;
    `beal_pci_request_raw (p:beal_pci_request)`;
    `\i:I. beal_cone_up t`;
    `\(i:I) (w:beal_pc_samples).
        beal_pci_request_fun (p:beal_pci_request) i ((x:beal_val) i w)`]
   BEAL_PCI_WORLD_SUPPLIES_SHIFT) THEN
  ASM_REWRITE_TAC[BEAL_PCI_WORLD_SHIFT] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[beal_pc_val];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[beal_pci_world_shift; BEAL_PCI_WORLD_SHIFT_SEQ_SHIFT_SEQ;
              VECTOR_ADD_LINV; BEAL_PCI_WORLD_SHIFT_SEQ_ZERO]);;

(* from BEAL_PCI_WORLD_SEES_TAP_SUP_SHIFT and BEAL_PCI_READ_MK_REP *)
let BEAL_PCI_WORLD_SEES_RAISE = prove
 (`!(u:(I)net) (L:I->beal_pm) W A R t x.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\ &0 <= t
        ==> (beal_pci_world_sees W (beal_pci_read_raise u L A R t) x <=>
             beal_pci_world_sees
               (beal_pci_world_shift W (--(beal_cone_up t))) R x)`,
  ASM_SMT_TAC[beal_pci_read_raise; BEAL_PCI_READ_ENVS;
    BEAL_PCI_WORLD_SEES_TAP_SUP_SHIFT; BEAL_PCI_READ_REP;
      BEAL_PCI_READ_MK_REP]);;

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (the pattern of                                  *)
(* Beal/beal_probe_calculus_read_realization.ml under this file's name).     *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting all of them and the goal with rw and making  *)
(* bound variables canonical                                                 *)
let beal_pci_read_raise_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

let BEAL_PCI_READ_COST_RAISE = prove
 (`!(u:(I)net) (L:I->beal_pm) A R t.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\ &0 <= t
        ==> beal_asym_eq u
              (beal_pci_read_cost u L A (beal_pci_read_raise u L A R t))
              (\i. beal_pci_read_cost u L A R i +
                   beal_pci_read_cost u L A
                     (beal_pci_read_tap u L A (beal_cone_up t)
                                        (\(i:I) (x:idx). x)) i)`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_ASSIGNS_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
                 `beal_cone_up t`; `\(i:I) (x:idx). x`]
    BEAL_PCI_READ_REALIZES_TAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pci_request (u:(I)net) (L:I->beal_pm)
      (\i. beal_cone_env_carrier ((A:I->beal_env) i))
      (beal_pci_request_shift L (beal_pci_read_rep u L A R)
                              (\i. beal_cone_up t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_REQUEST_SHIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* BEAL_PCI_READ_REALIZES_EVAL_SUP for the tap: the sup is evaluated by    *)
  (* adding the tap body first                                               *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_base (L:I->beal_pm) A`;
    `beal_pci_read_tap (u:(I)net) (L:I->beal_pm) A (beal_cone_up t)
                       (\(i:I) (x:idx). x)`;
    `beal_pci_read_mk (u:(I)net) (L:I->beal_pm) A
       (beal_pci_request_shift L (beal_pci_read_rep u L A R)
                               (\i. beal_cone_up t))`;
    `\i:I. beal_cone_body_tap ((L:I->beal_pm) i)
             (beal_cone_env_carrier ((A:I->beal_env) i))
             (beal_cone_up t) (\x:idx. x)`;
    `\(i:I) (x:idx). x`] BEAL_PCI_READ_REALIZES_EVAL_SUP) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_TAP; BEAL_PCI_READ_MK; BEAL_CONE_BODY_TAP;
               BEAL_CONE_BODY_COMAP_ID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:I. beal_cone_body ((L:I->beal_pm) i)
            (beal_cone_env_carrier ((A:I->beal_env) i))
            (beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
               (beal_cone_up t) (\x:idx. x)) /\
          beal_cone_body (L i) (beal_cone_env_carrier (A i))
            (beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
               (vec 0) (\x:idx. x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_TAP]; ALL_TAC] THEN
  (* BEAL_PCI_CTX_EVAL_MK in the context with the tap added *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_more (L:I->beal_pm) (beal_pci_ctx_base L A)
       (\i. beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
              (beal_cone_up t) (\x:idx. x))`;
    `beal_pci_request_shift (L:I->beal_pm) (beal_pci_read_rep u L A R)
                            (\i. beal_cone_up t)`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_MK) THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_MORE_CLAUSES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_CTX_MORE; BEAL_PCI_CTX_ASSIGNS_EXT;
     BEAL_PCI_CTX_MORE_EXT];
    DISCH_TAC] THEN
  (* the shifted base context, in which the base body is free *)
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm)
      (beal_pci_ctx_shift L (beal_pci_ctx_base L A) (\i. beal_cone_up t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_CTX_SHIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx_free (u:(I)net) (L:I->beal_pm)
      (beal_pci_ctx_shift L (beal_pci_ctx_base L A) (\i. beal_cone_up t))
      (beal_pci_ctx_body (beal_pci_ctx_base L A))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_pci_ctx_at (u:(I)net) (L:I->beal_pm)
        (beal_pci_ctx_shift L (beal_pci_ctx_base L A) (\i. beal_cone_up t))
        (\i. vec 0) (\(i:I) (x:idx). x)`
    MP_TAC THENL
     [ASM_SIMP_TAC[BEAL_PCI_CTX_AT_SHIFT] THEN
      MATCH_MP_TAC BEAL_PCI_CTX_AT_COOL THEN
      EXISTS_TAC `\i:I. vec 0:real^2` THEN ASM_SMT_TAC[beal_pci_ctx_assigns;
        ALWAYS_EVENTUALLY; BEAL_CONE_TEMP_SUB; BEAL_CONE_TEMP_UP];
      REWRITE_TAC[beal_pci_ctx_at; BEAL_PCI_CTX_SHIFT_CLAUSES;
                  BEAL_PCI_CTX_BASE_CLAUSES]];
    ALL_TAC] THEN
  (* BEAL_PCI_CTX_FREE_CHARGE in the shifted context *)
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_carrier ((A:I->beal_env) i)`;
    `beal_pci_ctx_shift (L:I->beal_pm) (beal_pci_ctx_base L A)
                        (\i. beal_cone_up t)`;
    `beal_pci_ctx_body (beal_pci_ctx_base (L:I->beal_pm) A)`;
    `beal_pci_request_shift (L:I->beal_pm) (beal_pci_read_rep u L A R)
                            (\i. beal_cone_up t)`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_FREE_CHARGE) THEN
  ASM_REWRITE_TAC[BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_BASE_CLAUSES] THEN
  DISCH_TAC THEN
  (* BEAL_PCI_CTX_INC_SHIFT *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pci_request] o
    MATCH_MP BEAL_PCI_READ_REP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_request_grp (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R)`;
    `beal_pci_ctx_base (L:I->beal_pm) A`;
    `beal_pci_request_raw (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R)`;
    `\(i:I) (z:idx).
        beal_pci_request_fun (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) A R)
                             i z`;
    `\i:I. beal_cone_up t`] BEAL_PCI_CTX_INC_SHIFT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  (* the two contexts agree, and the chain of equations *)
  SUBGOAL_THEN
   `beal_pci_ctx_more (L:I->beal_pm) (beal_pci_ctx_base L A)
      (\i. beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
             (beal_cone_up t) (\x:idx. x)) =
    beal_pci_ctx_more L
      (beal_pci_ctx_shift L (beal_pci_ctx_base L A) (\i. beal_cone_up t))
      (\i. beal_cone_body_tap (L i) (beal_cone_env_carrier (A i))
             (vec 0) (\x:idx. x))`
   (fun eq ->
      beal_pci_read_raise_asym_tac
       [beal_pci_read_cost; beal_pci_read_raise; beal_pci_ctx_eval;
        beal_pci_ctx_charge; BEAL_PCI_REQUEST_SHIFT_CLAUSES; eq]) THEN
  REWRITE_TAC[BEAL_PCI_CTX_EQ; BEAL_PCI_CTX_MORE_CLAUSES;
              BEAL_PCI_CTX_SHIFT_CLAUSES; BEAL_PCI_CTX_BASE_CLAUSES] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SHIFT_TAP; VECTOR_ADD_LID;
    BEAL_CONE_BODY_ADD_SYM]);;

type_invention_error := false;;
