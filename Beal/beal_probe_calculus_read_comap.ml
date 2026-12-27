(* ========================================================================= *)
(* Substitution in readings (comap) and its laws.                            *)
(*                                                                           *)
(*   beal_pci_request_comap p f            the request p with the maps f     *)
(*                                         substituted                       *)
(*   beal_pci_read_comap u L A B R f       the reading R on A substituted    *)
(*                                         along f: a reading on B           *)
(*                                                                           *)
(* The laws: BEAL_PCI_CTX_ASSIGNS_MAP, BEAL_PCI_CTX_ASSIGNS_TYPED,           *)
(* BEAL_PCI_WORLD_SEES_COMAP, BEAL_PCI_CTX_EVAL_COMAP,                       *)
(* BEAL_PCI_READ_COMAP_MK, _COMAP_BOT, _COMAP_SUP, _COMAP_COMAP,             *)
(* _COMAP_MONO, BEAL_PCI_READ_UB_COMAP, BEAL_PCI_READ_COST_COMAP.            *)
(* Typing: BEAL_PCI_REQUEST_COMAP_CLAUSES (the components of the             *)
(* substituted request, an unfolding clause), BEAL_PCI_REQUEST_COMAP         *)
(* and BEAL_PCI_READ_COMAP (the substituted request is a request, the        *)
(* substituted reading a reading; no hypothesis on the map beyond its        *)
(* typing).                                                                  *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between          *)
(* families are x:I->idx->idx, meaningful on the carriers; equivalences are  *)
(* maps with BIJ; asymptotic quantities are representatives I->real with     *)
(* beal_asym_eq u, beal_asym_le u) are in the header of                      *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - beal_pci_read_comap u L A B R f has R on A and the result on B, with f  *)
(*   from the carriers of B to those of A. In BEAL_PCI_WORLD_SEES_COMAP and  *)
(*   BEAL_PCI_CTX_EVAL_COMAP the letters are the other way round (the        *)
(*   reading on B, the result on A, f from A to B): there the term is        *)
(*   beal_pci_read_comap u L B A tt f.                                       *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_read u L A R   *)
(*   for every reading; beal_pc_envs of the target family; the map typed on  *)
(*   the carriers at every index, and its condition (beal_cone_env_local,    *)
(*   beal_cone_env_is_iso) eventually along u; the sup and bot are the       *)
(*   internal ones of Beal/beal_probe_calculus_read_logic.ml.                *)
(* - BEAL_PCI_CTX_ASSIGNS_MAP and BEAL_PCI_CTX_ASSIGNS_TYPED are proved      *)
(*   WITHOUT the typing of x and f (BEAL_PCI_CTX_ASSIGNS_TYPED without any   *)
(*   typing: it is the composition of beal_cone_env_local and                *)
(*   beal_cone_env_typed); BEAL_PCI_CTX_ASSIGNS_MAP uses BEAL_PCI_CTX_AT_MAP *)
(*   of Beal/beal_probe_calculus_free_probes.ml.                             *)
(* - BEAL_PCI_WORLD_SEES_COMAP: the typing beal_pc_val (carriers of A) x is  *)
(*   a conjunct of the right side (the right side types only f o x); the     *)
(*   world is not a hypothesis (both sides imply it).                        *)
(* - BEAL_PCI_READ_COST_COMAP: the equivalences f i are maps with BIJ at     *)
(*   EVERY index; beal_cone_env_is_iso holds eventually.                     *)
(*                                                                           *)
(* The cost laws: no statement of this file mentions them and no proof of    *)
(* the file cites one; they enter through BEAL_PCI_CTX_AT_MAP,               *)
(* BEAL_PCI_CTX_EVAL_MK, BEAL_PCI_CTX_ISO_EVAL and the theorems of           *)
(* Beal/beal_cone_tap.ml on taps. The file has no needs line for             *)
(* Beal/beal_cone.ml of its own (the file below,                             *)
(* Beal/beal_probe_calculus_read_bounds.ml, has it).                         *)
(* Inputs: Beal/beal_probe_calculus_read_bounds.ml.                          *)
(* Proofs. BEAL_PCI_CTX_EVAL_COMAP is proved from BEAL_PCI_CTX_EVAL_MK;      *)
(* BEAL_PCI_READ_COMAP_MK, _COMAP_SUP and _COMAP_MONO from                   *)
(* BEAL_PCI_WORLD_SEES_COMAP; BEAL_PCI_READ_COMAP_BOT from                   *)
(* BEAL_PCI_READ_COMAP_MK. The proofs use BEAL_PCI_CTX_AT_MAP                *)
(* (Beal/beal_probe_calculus_free_probes.ml), BEAL_PCI_WORLD_ASSIGNS_MAP     *)
(* (Beal/beal_probe_calculus_saturation_assignments.ml),                     *)
(* BEAL_PCI_READ_NORMAL (Beal/beal_probe_calculus_read_logic.ml),            *)
(* BEAL_PCI_CTX_ISO_EVAL (Beal/beal_probe_calculus_read_evaluation.ml),      *)
(* BEAL_PCI_CTX_BASE, _CTX_ASSIGNS_BASE                                      *)
(* (Beal/beal_probe_calculus_read_bounds.ml), BEAL_CONE_ENV_LOCAL_COMP       *)
(* (Beal/beal_cone_environment.ml),                                          *)
(* BEAL_CONE_BODY_COMAP_TAP, _TAP_CONGR (Beal/beal_cone_tap.ml: the two      *)
(* bodies of the base contexts are EQUAL, so BEAL_PCI_READ_COST_COMAP needs  *)
(* no antisymmetry of BEAL_CONE_BODY_TAP_MONO).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Substitution.                                                             *)
(* ------------------------------------------------------------------------- *)

let beal_pci_request_comap = new_definition
 `beal_pci_request_comap (p:beal_pci_request) (f:I->idx->idx) =
    (beal_pci_request_grp p,beal_pci_request_raw p,
     (\i y. beal_pci_request_fun p i (f i y)))`;;

(* The reading R on A substituted along f, a reading on B *)
let beal_pci_read_comap = new_definition
 `beal_pci_read_comap (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                     (B:I->beal_env) (R:beal_probe) (f:I->idx->idx) =
    beal_pci_read_mk u L B
      (beal_pci_request_comap (beal_pci_read_rep u L A R) f)`;;

(* ------------------------------------------------------------------------- *)
(* Typing: the substituted request is a request, the substituted reading is  *)
(* a reading (no hypothesis on f beyond its typing).                         *)
(* ------------------------------------------------------------------------- *)

(* The components of the substituted request (unfolding clauses) *)
let BEAL_PCI_REQUEST_COMAP_CLAUSES = prove
 (`!(p:beal_pci_request) f.
        beal_pci_request_grp (beal_pci_request_comap p f) =
        beal_pci_request_grp p /\
        beal_pci_request_raw (beal_pci_request_comap p f) =
        beal_pci_request_raw p /\
        beal_pci_request_fun (beal_pci_request_comap p f) =
        (\i y. beal_pci_request_fun p i (f i y))`,
  REWRITE_TAC[beal_pci_request_comap; beal_pci_request_grp;
              beal_pci_request_raw; beal_pci_request_fun]);;

(* The substituted request is a request on Y *)
let BEAL_PCI_REQUEST_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X Y p f.
        beal_pci_request u L X p /\ (!i y. y IN Y i ==> f i y IN X i)
        ==> beal_pci_request u L Y (beal_pci_request_comap p f)`,
  ASM_SMT_TAC[beal_pci_request; beal_pci_request_comap; beal_pci_request_grp;
    beal_pci_request_raw; beal_pci_request_fun]);;

(* The substituted reading is a reading on B *)
let BEAL_PCI_READ_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R f.
        beal_pci_read u L A R /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i))
        ==> beal_pci_read u L B (beal_pci_read_comap u L A B R f)`,
  ASM_SMT_TAC[beal_pci_read_comap; BEAL_PCI_READ_MK; BEAL_PCI_REQUEST_COMAP;
    BEAL_PCI_READ_REP]);;

(* ------------------------------------------------------------------------- *)
(* The laws of substitution.                                                 *)
(* ------------------------------------------------------------------------- *)

(* An assignment composed with an eventually local map (proved without the   *)
(* typing of x and f)                                                        *)
let BEAL_PCI_CTX_ASSIGNS_MAP = prove
 (`!(u:(I)net) (L:I->beal_pm) G A B x f.
        beal_pc_series (u,L) /\ beal_pci_ctx u L G /\
        beal_pci_ctx_assigns u L G A x /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) u
        ==> beal_pci_ctx_assigns u L G B (\i z. f i (x i z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `eventually (\i. beal_cone_env_local ((A:I->beal_env) i) (B i)
                        ((f:I->idx->idx) i)) (u:(I)net)` THEN
    UNDISCH_TAC
     `eventually (\i. beal_cone_env_local
                        (beal_pci_ctx_env (G:beal_pci_ctx) i)
                        ((A:I->beal_env) i) ((x:I->idx->idx) i))
                 (u:(I)net)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_CONE_ENV_LOCAL_COMP];
    MATCH_MP_TAC BEAL_PCI_CTX_AT_MAP THEN ASM_REWRITE_TAC[]]);;

(* f with values in any type; proved without typing hypotheses *)
let BEAL_PCI_CTX_ASSIGNS_TYPED = prove
 (`!(u:(I)net) (L:I->beal_pm) G A si x (f:I->idx->C).
        beal_pci_ctx_assigns u L G A x /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_ctx_typed u G si (\i z. f i (x i z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pci_ctx_assigns; beal_pci_ctx_local;
              beal_pci_ctx_typed] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) MP_TAC) THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_cone_env_typed; beal_cone_env_local] THEN MESON_TAC[]);;

(* What a world sees of a substituted reading (tt is a reading on B, f maps  *)
(* the carriers of A into those of B, the result is on A; the typing of x    *)
(* is a conjunct of the right side, which types only f o x)                  *)
let BEAL_PCI_WORLD_SEES_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A B tt f x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_read u L B tt /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN beal_cone_env_carrier (B i)) /\
        eventually (\i. beal_cone_env_local (A i) (B i) (f i)) u
        ==> (beal_pci_world_sees W (beal_pci_read_comap u L B A tt f) x <=>
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x /\
             beal_pci_world_sees W tt (\i w. f i (x i w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PCI_READ_MK_REP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B tt` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[beal_pci_read_comap; BEAL_PCI_WORLD_SEES_MK;
    BEAL_PCI_REQUEST_COMAP_CLAUSES] THEN
  ASM_SMT_TAC[beal_pc_val; BEAL_PCI_WORLD_ASSIGNS_MAP]);;

(* S is a reading on B, f maps the carriers of A into those of B; no         *)
(* locality of f is needed                                                   *)
let BEAL_PCI_CTX_EVAL_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) G A B S f x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_ctx u L G /\
        beal_pci_read u L B S /\
        (!i c. c IN beal_pci_ctx_car G i
               ==> x i c IN beal_cone_env_carrier (A i)) /\
        (!i a. a IN beal_cone_env_carrier (A i)
               ==> f i a IN beal_cone_env_carrier (B i)) /\
        beal_pci_ctx_assigns u L G A x
        ==> beal_asym_eq u
              (beal_pci_ctx_eval u L G A (beal_pci_read_comap u L B A S f) x)
              (beal_pci_ctx_eval u L G B S (\i z. f i (x i z)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_comap] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `beal_pci_request_comap
       (beal_pci_read_rep (u:(I)net) (L:I->beal_pm) B S) f`;
    `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_MK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_REQUEST_COMAP; BEAL_PCI_READ_REP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pci_ctx_eval; beal_pci_ctx_charge; beal_pci_request_comap;
    beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun]);;

(* f maps the carriers of B into those of A and is eventually local *)
let BEAL_PCI_READ_COMAP_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) A B p f.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B /\
        beal_pci_request u L (\i. beal_cone_env_carrier (A i)) p /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u
        ==> beal_pci_read_comap u L A B (beal_pci_read_mk u L A p) f =
            beal_pci_read_mk u L B (beal_pci_request_comap p f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!W x. beal_pci_world_sees W
            (beal_pci_read_comap (u:(I)net) (L:I->beal_pm) A B
               (beal_pci_read_mk u L A p) f) x <=>
          beal_pci_world_sees W
            (beal_pci_read_mk u L B (beal_pci_request_comap p f)) x`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[beal_pci_world_sees; FUN_EQ_THM]] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_PCI_WORLD_SEES_COMAP; BEAL_PCI_READ_MK; BEAL_PCI_WORLD_SEES_MK;
    BEAL_PCI_REQUEST_COMAP_CLAUSES] THEN
  ASM_SMT_TAC[beal_pc_val; BEAL_PCI_WORLD_ASSIGNS_MAP]);;

let BEAL_PCI_READ_COMAP_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) A B f.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u
        ==> beal_pci_read_comap u L A B (beal_pci_read_bot u L A) f =
            beal_pci_read_bot u L B`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pci_read_bot; BEAL_PCI_READ_COMAP_MK;
    BEAL_PCI_REQUEST_EMPTY] THEN
  ASM_SIMP_TAC[beal_pci_request_comap; beal_pci_request_empty;
    beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun]);;

let BEAL_PCI_READ_COMAP_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R S f.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u
        ==> beal_pci_read_comap u L A B (beal_pci_read_sup u L A R S) f =
            beal_pci_read_sup u L B (beal_pci_read_comap u L A B R f)
                                    (beal_pci_read_comap u L A B S f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_COMAP; BEAL_PCI_WORLD_SEES_SUP;
    beal_pci_world_sees; BEAL_PCI_READ_COMAP; BEAL_PCI_READ_SUP]);;

(* g maps the carriers of C into those of B and is eventually local *)
let BEAL_PCI_READ_COMAP_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B C R f g.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\
        beal_pc_envs B /\ beal_pc_envs C /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        (!i z. z IN beal_cone_env_carrier (C i)
               ==> g i z IN beal_cone_env_carrier (B i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u /\
        eventually (\i. beal_cone_env_local (C i) (B i) (g i)) u
        ==> beal_pci_read_comap u L B C (beal_pci_read_comap u L A B R f) g =
            beal_pci_read_comap u L A C R (\i z. f i (g i z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!W x. beal_pci_world_sees W
            (beal_pci_read_comap (u:(I)net) (L:I->beal_pm) B C
               (beal_pci_read_comap u L A B R f) g) x <=>
          beal_pci_world_sees W
            (beal_pci_read_comap u L A C R (\i z. f i (g i z))) x`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[beal_pci_world_sees; FUN_EQ_THM]] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `eventually (\i. beal_cone_env_local ((C:I->beal_env) i) (A i)
                      (\z. (f:I->idx->idx) i (g i z))) (u:(I)net)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `eventually (\i. beal_cone_env_local ((C:I->beal_env) i) (B i)
                        ((g:I->idx->idx) i)) (u:(I)net)` THEN
    UNDISCH_TAC
     `eventually (\i. beal_cone_env_local ((B:I->beal_env) i) (A i)
                        ((f:I->idx->idx) i)) (u:(I)net)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_CONE_ENV_LOCAL_COMP];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_COMAP; BEAL_PCI_READ_COMAP; beal_pc_val;
    BEAL_PCI_WORLD_ASSIGNS_MAP; BEAL_PCI_READ_NORMAL]);;

let BEAL_PCI_READ_COMAP_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R S f.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u /\
        beal_pci_read_le R S
        ==> beal_pci_read_le (beal_pci_read_comap u L A B R f)
                             (beal_pci_read_comap u L A B S f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_le] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_COMAP; beal_pci_world_sees; beal_pci_read_le]);;

let BEAL_PCI_READ_UB_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R S f d.
        beal_pc_series (u,L) /\
        beal_pci_read u L A R /\ beal_pci_read u L A S /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u /\
        beal_pci_read_ub u L A R S d
        ==> beal_pci_read_ub u L B (beal_pci_read_comap u L A B R f)
                                   (beal_pci_read_comap u L A B S f) d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_read_ub] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `B:I->beal_env`;
    `A:I->beal_env`; `R:beal_probe`; `f:I->idx->idx`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `G:beal_pci_ctx`; `B:I->beal_env`;
    `A:I->beal_env`; `S:beal_probe`; `f:I->idx->idx`; `x:I->idx->idx`]
   BEAL_PCI_CTX_EVAL_COMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:beal_pci_ctx`; `\i z. (f:I->idx->idx) i ((x:I->idx->idx) i z)`] o
   GEN_REWRITE_RULE I [beal_pci_read_ub]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_MAP];
    DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

(* f i is a bijection of the carriers at every index, an isomorphism of the  *)
(* environments eventually                                                   *)
let BEAL_PCI_READ_COST_COMAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A B R f.
        beal_pc_series (u,L) /\ beal_pci_read u L A R /\ beal_pc_envs B /\
        (!i. BIJ (f i) (beal_cone_env_carrier (B i))
                       (beal_cone_env_carrier (A i))) /\
        eventually (\i. beal_cone_env_is_iso (B i) (A i) (f i)) u
        ==> beal_asym_eq u
              (beal_pci_read_cost u L B (beal_pci_read_comap u L A B R f))
              (beal_pci_read_cost u L A R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_READ_ENVS) THEN
  REWRITE_TAC[beal_pci_read_cost] THEN
  SUBGOAL_THEN
   `(!i y. y IN beal_cone_env_carrier ((B:I->beal_env) i)
           ==> (f:I->idx->idx) i y IN beal_cone_env_carrier ((A:I->beal_env) i)) /\
    (!i x y. x IN beal_cone_env_carrier ((B:I->beal_env) i) /\
             y IN beal_cone_env_carrier (B i) /\
             (f:I->idx->idx) i x = f i y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_CTX_BASE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `B:I->beal_env`]
    BEAL_PCI_CTX_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pci_ctx_iso (u:(I)net) (L:I->beal_pm) (beal_pci_ctx_base L A)
                     (beal_pci_ctx_base L B) f`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_pci_ctx_iso; BEAL_PCI_CTX_BASE_CLAUSES] THEN
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PC_SERIES_PAIR; beal_pc_envs;
      BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_BODY_TAP_CONGR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_ctx_base (L:I->beal_pm) B`;
    `B:I->beal_env`; `A:I->beal_env`; `R:beal_probe`; `f:I->idx->idx`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_BASE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `beal_pci_ctx_base (L:I->beal_pm) A`;
    `beal_pci_ctx_base (L:I->beal_pm) B`; `f:I->idx->idx`; `R:beal_probe`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_ISO_EVAL) THEN
  ASM_SMT_TAC[BEAL_ASYM_EQ_TRANS]);;

type_invention_error := false;;
