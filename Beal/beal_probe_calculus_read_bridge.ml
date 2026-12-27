(* ========================================================================= *)
(* The reading of a probe along a family of maps and its laws.               *)
(*                                                                           *)
(*   beal_pci_probe_read u L si Y A P f    the reading of the probe P along  *)
(*                                         the family of maps f              *)
(*                                                                           *)
(* The laws: BEAL_PCI_WORLD_SEES_READ, BEAL_PCI_PROBE_READ_MK,               *)
(* _COST_READ_ID, _READ_UB, _READ_SUP, _READ_TAP_SEQ, _READ_TAP,             *)
(* _READ_CONGR, _READ_UB_BOT, BEAL_PCI_READ_INTERP_READ_SHIFT,               *)
(* BEAL_PCI_READ_COMAP_READ, BEAL_PCI_PROBE_REALIZES_READ_OF_BODY,           *)
(* BEAL_PCI_READ_PACK_READ; and BEAL_PCI_PROBE_READ, the typing of           *)
(* beal_pci_probe_read (a reading on A; the typing of f in the sector is     *)
(* not required, and no hypothesis on the series is needed), from            *)
(* BEAL_PCI_READ_MK and BEAL_PCI_PROBE_REP.                                  *)
(*                                                                           *)
(* Encoding: the general rules are in the header of                          *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - P is a probe on the groups Y:I->(idx)group; the readings are on the     *)
(*   environments A:I->beal_env; f is f:I->idx->idx with                     *)
(*   !i c. c IN beal_cone_env_carrier (A i) ==> f i c IN group_carrier (Y i) *)
(*   (typed at EVERY index) and eventually (\i. beal_cone_env_typed (A i) si *)
(*   (f i)) u (eventually typed in the sector).                              *)
(* - The request of BEAL_PCI_PROBE_READ_MK is the triple (Y,p,f).            *)
(* - The sups, bot, the defect are the INTERNAL beal_pci_probe_sup,          *)
(*   beal_pci_read_sup, beal_pci_read_bot, beal_pci_probe_defect (bridges:   *)
(*   BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_READ_SUP_PRED,                        *)
(*   BEAL_PCI_READ_BOT_PRED).                                                *)
(* - BEAL_PCI_READ_PACK_READ: the packed series as in                        *)
(*   Beal/beal_probe_calculus_read_pack.ml and                               *)
(*   Beal/beal_probe_calculus_probe_pack.ml.                                 *)
(* - BEAL_PCI_WORLD_SEES_READ: the typing of x in the carriers of A is a     *)
(*   CONJUNCT OF THE RIGHT SIDE (the left side, a reading, implies it). So   *)
(*   the statement is unconditional in W and x; no hypothesis                *)
(*   beal_pci_world u L W is needed. The public law BEAL_PC_WORLD_SEES_READ  *)
(*   has the typing of x as a hypothesis and follows by simplification.      *)
(* - BEAL_PCI_PROBE_READ_CONGR: the maps agree eventually on the carriers    *)
(*   of A; g is typed at every index like f.                                 *)
(* - BEAL_PCI_READ_COMAP_READ: f maps the carriers of B into those of A and  *)
(*   is eventually local; g maps the carriers of A into the groups Z.        *)
(* - BEAL_PCI_PROBE_REALIZES_READ_OF_BODY: the bodies b i are typed at       *)
(*   every index and beal_pc_valid (u,L) X b is a hypothesis.                *)
(*                                                                           *)
(* The cost laws: no statement of this file mentions them and no proof of    *)
(* the file cites one; they enter through BEAL_PCI_CTX_EVAL_MK,              *)
(* BEAL_PCI_CTX_CHARGE_LE_ADD, BEAL_PCI_CTX_INC_LE_DEFECT,                   *)
(* BEAL_PCI_PROBE_DEFECT_MK_TAP, BEAL_PCI_READ_INTERP_TICKET_SHIFT,          *)
(* BEAL_PCI_READ_REALIZES_MK_OF_BODY. The file has no needs line for         *)
(* Beal/beal_cone.ml (it is loaded by the files below:                       *)
(* Beal/beal_probe_calculus_free_probes.ml).                                 *)
(* Inputs: Beal/beal_probe_calculus_read_pack.ml,                            *)
(* Beal/beal_probe_calculus_probe_pack.ml.                                   *)
(* Used in Beal/beal_probe_calculus_definitions.ml (the public               *)
(* beal_pc_probe_read), Beal/beal_probe_calculus_reading_laws_c.ml (the      *)
(* public laws of the reading), Beal/beal_probe_calculus_tensor_action.ml    *)
(* (BEAL_PCI_PROBE_REALIZES_READ_OF_BODY), Beal/beal_probe_calculus_pack.ml  *)
(* (BEAL_PCI_READ_PACK_READ).                                                *)
(*                                                                           *)
(* Proofs. BEAL_PCI_WORLD_SEES_READ is proved from BEAL_PCI_WORLD_SEES_MK,   *)
(* _HAS_IFF and _ASSIGNS_TYPED. BEAL_PCI_PROBE_READ_MK is BEAL_PCI_READ_EXT  *)
(* with BEAL_PCI_WORLD_SEES_READ, _HAS_MK, _SEES_MK and _ASSIGNS_TYPED.      *)
(* BEAL_PCI_PROBE_COST_READ_ID: BEAL_PCI_CTX_EVAL_MK at the base context     *)
(* and BEAL_PCI_PROBE_DEFECT_MK_TAP at the representative; the base context  *)
(* of the atoms IS the tap port (the same pair after unfolding), so one      *)
(* arithmetic call closes the chain. BEAL_PCI_PROBE_READ_UB:                 *)
(* BEAL_PCI_CTX_EVAL_MK twice, BEAL_PCI_CTX_CHARGE_LE_ADD and                *)
(* BEAL_PCI_CTX_INC_LE_DEFECT with BEAL_PCI_CTX_ASSIGNS_TYPED.               *)
(* BEAL_PCI_PROBE_READ_SUP is derived from BEAL_PCI_READ_EXT.                *)
(* BEAL_PCI_PROBE_READ_TAP_SEQ: BEAL_PCI_READ_EXT with                       *)
(* BEAL_PCI_WORLD_SEES_READ, _SEES_TAP_SEQ, _HAS_TAP_SEQ;                    *)
(* BEAL_PCI_PROBE_READ_TAP follows from it. BEAL_PCI_PROBE_READ_CONGR is     *)
(* proved from the definition of beal_pci_read_mk and                        *)
(* BEAL_PCI_WORLD_SUPPLIES_CONGR (the typing of g in the sector is not       *)
(* needed). BEAL_PCI_PROBE_READ_UB_BOT: BEAL_PCI_PROBE_READ_UB with          *)
(* BEAL_PCI_PROBE_READ_TAP and BEAL_PCI_READ_TAP_ZERO.                       *)
(* BEAL_PCI_READ_INTERP_READ_SHIFT: BEAL_PCI_PROBE_READ_MK at the shifted    *)
(* raw probe and BEAL_PCI_READ_INTERP_TICKET_SHIFT.                          *)
(* BEAL_PCI_READ_COMAP_READ is BEAL_PCI_READ_COMAP_MK and the definitions    *)
(* (the hypothesis on g in the sector is not used).                          *)
(* BEAL_PCI_PROBE_REALIZES_READ_OF_BODY: the definition of                   *)
(* beal_pci_probe_of_body at a valid family, BEAL_PCI_PROBE_READ_MK and      *)
(* BEAL_PCI_READ_REALIZES_MK_OF_BODY. BEAL_PCI_READ_PACK_READ:               *)
(* BEAL_PCI_READ_PACK_EQ_MK on the left, BEAL_PCI_PROBE_READ_MK on the       *)
(* right (beal_pci_probe_pack IS beal_pci_probe_mk of the packed             *)
(* representatives by definition) and the equation of the packed request     *)
(* by unfolding.                                                             *)
(* Lemma: BEAL_PCI_READ_BRIDGE_TENSOR; OCaml helper                          *)
(* beal_pci_read_bridge_asym_tac.                                            *)
(*                                                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_pack.ml";;
needs "Beal/beal_probe_calculus_probe_pack.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The reading of the probe P along the family of maps f *)
let beal_pci_probe_read = new_definition
 `beal_pci_probe_read (u:(I)net) (L:I->beal_pm) (si:beal_sector)
                     (Y:I->(idx)group) (A:I->beal_env) (P:beal_probe)
                     (f:I->idx->idx) =
    beal_pci_read_mk u L A (Y,beal_pci_probe_rep u L si Y P,f)`;;

(* ------------------------------------------------------------------------- *)
(* The typing of beal_pci_probe_read: a reading on A (the typing of f in     *)
(* the sector is not required). From BEAL_PCI_READ_MK and                    *)
(* BEAL_PCI_PROBE_REP.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_READ = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A P f.
        beal_pc_envs A /\ beal_pci_probe u L si Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i))
        ==> beal_pci_read u L A (beal_pci_probe_read u L si Y A P f)`,
  ASM_SIMP_TAC[beal_pci_probe_read; BEAL_PCI_READ_MK; beal_pci_request;
    beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun;
    BEAL_PCI_PROBE_REP]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the reading. P is a probe on the groups Y, the readings are   *)
(* on the environments A, and f is a family of maps from the carriers of A   *)
(* to the groups Y, eventually typed in the sector.                          *)
(* ------------------------------------------------------------------------- *)

(* What a world sees of a reading (the typing of x is a conjunct of the      *)
(* right side: the left side, a reading, implies it). From                   *)
(* BEAL_PCI_WORLD_SEES_MK, BEAL_PCI_WORLD_HAS_IFF and                        *)
(* BEAL_PCI_WORLD_ASSIGNS_TYPED.                                             *)
let BEAL_PCI_WORLD_SEES_READ = prove
 (`!(u:(I)net) (L:I->beal_pm) W A si Y P f x.
        beal_pc_series (u,L) /\ beal_pc_envs A /\
        beal_pci_probe u L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> (beal_pci_world_sees W (beal_pci_probe_read u L si Y A P f) x <=>
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x /\
             beal_pci_world_has W P (\i w. f i (x i w)))`,
  REWRITE_TAC[beal_pci_probe_read; BEAL_PCI_WORLD_SEES_MK;
              beal_pci_request_grp; beal_pci_request_raw;
              beal_pci_request_fun] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_IFF; beal_pc_val;
    BEAL_PCI_WORLD_ASSIGNS_TYPED]);;

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (OCaml helpers; the pattern of                   *)
(* Beal/beal_probe_calculus_read_realization.ml under this file's name).     *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions, after rewriting all of them and the goal with rw and making  *)
(* bound variables canonical                                                 *)
let beal_pci_read_bridge_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

(* The reading of beal_pci_probe_mk u L si Y p, for a raw probe p on Y (the  *)
(* request is the triple (Y,p,f))                                            *)
let BEAL_PCI_PROBE_READ_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A p f.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pci_raw u L Y p /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_probe_read u L si Y A (beal_pci_probe_mk u L si Y p) f =
            beal_pci_read_mk u L A (Y,p,f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`] THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_MK; BEAL_PCI_PROBE_READ; BEAL_PCI_READ_MK;
    beal_pci_request; beal_pci_request_grp; beal_pci_request_raw;
    beal_pci_request_fun; BEAL_PCI_WORLD_SEES_READ; BEAL_PCI_WORLD_HAS_MK;
    BEAL_PCI_WORLD_SEES_MK; beal_pc_val; BEAL_PCI_WORLD_ASSIGNS_TYPED]);;

(* The cost of the reading on the atoms of the groups along the identity *)
let BEAL_PCI_PROBE_COST_READ_ID = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si Y P
        ==> beal_asym_eq u
              (beal_pci_read_cost u L
                 (\i. beal_cone_env_atom si (group_carrier (Y i)))
                 (beal_pci_probe_read u L si Y
                    (\i. beal_cone_env_atom si (group_carrier (Y i)))
                    P (\i x. x)))
              (beal_pci_probe_defect u L si Y P
                 (beal_pci_probe_tap u L si Y (vec 0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_MK_REP) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_atom si
                          (group_carrier ((Y:I->(idx)group) i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; beal_pc_envs; BEAL_PC_CARRIER_CLAUSES;
     GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i))`]
   BEAL_PCI_CTX_BASE) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i))`;
    `beal_pci_ctx_base (L:I->beal_pm)
       (\i:I. beal_cone_env_atom si (group_carrier ((Y:I->(idx)group) i)))`;
    `((Y:I->(idx)group),
      beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y P,
      (\(i:I) (x:idx). x)):beal_pci_request`;
    `\(i:I) (x:idx). x`] BEAL_PCI_CTX_EVAL_MK) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ASSIGNS_BASE; BEAL_PC_CARRIER_CLAUSES;
      beal_pci_request; beal_pci_request_grp; beal_pci_request_raw;
      beal_pci_request_fun];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y P`;
    `\i:I. (vec 0:real^2)`] BEAL_PCI_PROBE_DEFECT_MK_TAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  beal_pci_read_bridge_asym_tac
   [beal_pci_read_cost; beal_pci_probe_read; beal_pci_probe_tap;
    beal_pci_ctx_charge; beal_pci_request_grp; beal_pci_request_raw;
    beal_pci_request_fun; beal_pci_ctx_base; beal_pci_tap_port;
    beal_pci_raw_naked; BEAL_PC_CARRIER_CLAUSES]);;

(* The defect bound *)
let BEAL_PCI_PROBE_READ_UB = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A P Q f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\
        beal_pci_probe u L si Y P /\ beal_pci_probe u L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_read_ub u L A
              (beal_pci_probe_read u L si Y A P f)
              (beal_pci_probe_read u L si Y A Q f)
              (beal_pci_probe_defect u L si Y P Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `P:beal_probe`] BEAL_PCI_PROBE_REP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `P:beal_probe`] BEAL_PCI_PROBE_MK_REP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `Q:beal_probe`] BEAL_PCI_PROBE_REP) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `Y:I->(idx)group`;
    `Q:beal_probe`] BEAL_PCI_PROBE_MK_REP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_pci_read_ub; beal_pci_probe_read] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `((Y:I->(idx)group),beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y P,
      (f:I->idx->idx)):beal_pci_request`;
    `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_MK) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `((Y:I->(idx)group),beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y Q,
      (f:I->idx->idx)):beal_pci_request`;
    `x:I->idx->idx`] BEAL_PCI_CTX_EVAL_MK) THEN
  ASM_SIMP_TAC[beal_pci_request; beal_pci_request_grp; beal_pci_request_raw;
    beal_pci_request_fun] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`; `G:beal_pci_ctx`;
    `((Y:I->(idx)group),beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y P,
      (f:I->idx->idx)):beal_pci_request`;
    `((Y:I->(idx)group),beal_pci_probe_rep (u:(I)net) (L:I->beal_pm) si Y Q,
      (f:I->idx->idx)):beal_pci_request`;
    `x:I->idx->idx`;
    `beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) si Y P Q`]
   BEAL_PCI_CTX_CHARGE_LE_ADD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[beal_pci_ctx_charge; beal_pci_ctx_fills;
                beal_pci_request_grp; beal_pci_request_raw;
                beal_pci_request_fun] THEN
    ASM_SMT_TAC[BEAL_PCI_CTX_INC_LE_DEFECT; BEAL_PCI_CTX_ASSIGNS_TYPED;
      beal_pci_request; beal_pci_request_grp; beal_pci_request_raw;
      beal_pci_request_fun];
    DISCH_TAC] THEN
  beal_pci_read_bridge_asym_tac []);;

(* The reading of a sup (the internal sups of probes and of readings) *)
let BEAL_PCI_PROBE_READ_SUP = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A P Q f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\
        beal_pci_probe u L si Y P /\ beal_pci_probe u L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_probe_read u L si Y A
              (beal_pci_probe_sup u L si Y P Q) f =
            beal_pci_read_sup u L A (beal_pci_probe_read u L si Y A P f)
                                    (beal_pci_probe_read u L si Y A Q f)`,
  ASM_SMT_TAC[BEAL_PCI_READ_EXT; BEAL_PCI_PROBE_READ; BEAL_PCI_READ_SUP;
    BEAL_PCI_PROBE_SUP; BEAL_PCI_WORLD_SEES_READ; BEAL_PCI_WORLD_SEES_SUP;
    BEAL_PCI_WORLD_HAS_SUP]);;

let BEAL_PCI_PROBE_READ_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A s f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\ beal_pc_groups Y /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_probe_read u L si Y A
              (beal_pci_probe_tap_seq u L si Y s) f =
            beal_pci_read_tap_seq u L A s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PCI_READ_EXT THEN
  MAP_EVERY EXISTS_TAC [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`] THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_TAP_SEQ; BEAL_PCI_PROBE_READ;
    BEAL_PCI_READ_TAP_SEQ; BEAL_PCI_WORLD_SEES_READ;
    BEAL_PCI_WORLD_SEES_TAP_SEQ; BEAL_PCI_WORLD_HAS_TAP_SEQ; beal_pc_val;
    BEAL_PCI_WORLD_ASSIGNS_TYPED]);;

(* From BEAL_PCI_PROBE_READ_TAP_SEQ *)
let BEAL_PCI_PROBE_READ_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A a f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\ beal_pc_groups Y /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_probe_read u L si Y A (beal_pci_probe_tap u L si Y a) f =
            beal_pci_read_tap u L A a f`,
  REWRITE_TAC[beal_pci_probe_tap; beal_pci_read_tap;
              BEAL_PCI_PROBE_READ_TAP_SEQ]);;

(* The maps agree eventually, on the carriers; g is typed at every index     *)
(* like f                                                                    *)
let BEAL_PCI_PROBE_READ_CONGR = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A P f g.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\
        beal_pci_probe u L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> g i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u /\
        eventually
         (\i. !c. c IN beal_cone_env_carrier (A i) ==> f i c = g i c) u
        ==> beal_pci_probe_read u L si Y A P f =
            beal_pci_probe_read u L si Y A P g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_probe_read; beal_pci_read_mk; beal_pci_request_grp;
    beal_pci_request_raw; beal_pci_request_fun; FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SUPPLIES_CONGR; EVENTUALLY_MONO]);;

let BEAL_PCI_PROBE_READ_UB_BOT = prove
 (`!(u:(I)net) (L:I->beal_pm) si Y A P f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\
        beal_pci_probe u L si Y P /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u
        ==> beal_pci_read_ub u L A
              (beal_pci_probe_read u L si Y A P f)
              (beal_pci_read_bot u L A)
              (beal_pci_probe_defect u L si Y P
                 (beal_pci_probe_tap u L si Y (vec 0)))`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS; BEAL_PCI_PROBE_READ_UB; BEAL_PCI_PROBE_TAP;
    BEAL_PCI_PROBE_READ_TAP; BEAL_PCI_READ_TAP_ZERO]);;

(* Any real t *)
let BEAL_PCI_READ_INTERP_READ_SHIFT = prove
 (`!(u:(I)net) (L:I->beal_pm) A si Y P t a b c f.
        beal_pc_series (u,L) /\
        beal_pc_envs A /\
        beal_pci_probe u L si Y P /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> f i x IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) u /\
        c = (&1 - t) % a + t % b
        ==> beal_pci_read_interp u L A t
              (beal_pci_probe_read u L si Y A
                 (beal_pci_probe_shift u L si Y P a) f)
              (beal_pci_probe_read u L si Y A
                 (beal_pci_probe_shift u L si Y P b) f)
              (beal_pci_probe_read u L si Y A
                 (beal_pci_probe_shift u L si Y P c) f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_REP) THEN
  SUBGOAL_THEN
   `!d:real^2.
        beal_pci_probe_read (u:(I)net) (L:I->beal_pm) si Y A
          (beal_pci_probe_shift u L si Y P d) f =
        beal_pci_read_mk u L A
          (beal_pci_request_shift L
             (Y,beal_pci_probe_rep u L si Y P,f) (\i. d))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[beal_pci_probe_shift; beal_pci_probe_shift_seq;
     BEAL_PCI_PROBE_READ_MK; BEAL_PCI_RAW_SHIFT; beal_pci_request_shift;
     beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_INTERP_TICKET_SHIFT; beal_pci_request;
    beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun]);;

(* P is a probe on the groups Z, g maps the carriers of A into the groups    *)
(* Z, f maps the carriers of B into those of A and is eventually local       *)
let BEAL_PCI_READ_COMAP_READ = prove
 (`!(u:(I)net) (L:I->beal_pm) A B si Z P f g.
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B /\
        beal_pci_probe u L si Z P /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u /\
        (!i x. x IN beal_cone_env_carrier (A i)
               ==> g i x IN group_carrier (Z i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) u
        ==> beal_pci_read_comap u L A B (beal_pci_probe_read u L si Z A P g) f =
            beal_pci_probe_read u L si Z B P (\i y. g i (f i y))`,
  ASM_SIMP_TAC[BEAL_PCI_PROBE_REP; beal_pci_probe_read; BEAL_PCI_READ_COMAP_MK;
    beal_pci_request; beal_pci_request_grp; beal_pci_request_raw;
    beal_pci_request_fun; beal_pci_request_comap]);;

(* The typing of the bodies b i at every index and beal_pc_valid (u,L) X b   *)
(* are hypotheses                                                            *)
let BEAL_PCI_PROBE_REALIZES_READ_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X B b f.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_pc_envs B /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN group_carrier (X i)) /\
        eventually (\i. beal_cone_env_typed (B i) si (f i)) u
        ==> beal_pci_read_realizes u L B
              (beal_pci_probe_read u L si X B
                 (beal_pci_probe_of_body u L si X b) f)
              (\i. beal_cone_body_comap (L i) (group_carrier (X i))
                     (beal_cone_env_carrier (B i)) (b i) (f i))`,
  ASM_SMT_TAC[beal_pci_probe_of_body; BEAL_PCI_PROBE_READ_MK;
    BEAL_PCI_RAW_OF_BODY; BEAL_PCI_READ_REALIZES_MK_OF_BODY;
    beal_pci_request_of_body]);;

(* The packed pair of the nets and the laboratories is a series and the      *)
(* packed family of environments has finite nonempty carriers (as in         *)
(* Beal/beal_probe_calculus_read_pack.ml)                                    *)
let BEAL_PCI_READ_BRIDGE_TENSOR = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) (A:I->J->beal_env).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i))
        ==> beal_pc_series (beal_asym_tensor u v,(\z. lab (FST z) (SND z))) /\
            beal_pc_envs (\z. A (FST z) (SND z))`,
  ASM_SMT_TAC[BEAL_PC_SERIES_PAIR; beal_pc_envs;
    BEAL_ASYM_TENSOR_ULTRAFILTER]);;

(* P i is a probe on the groups Y i, the readings are on the environments    *)
(* A i, f i j maps the carriers of A i j into the groups Y i j               *)
let BEAL_PCI_READ_PACK_READ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si Y A
    (P:I->beal_probe_j) f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pci_probe v (lab i) si (Y i) (P i)) /\
        (!i j x. x IN beal_cone_env_carrier (A i j)
                 ==> f i j x IN group_carrier (Y i j)) /\
        eventually
         (\i. eventually (\j. beal_cone_env_typed (A i j) si (f i j)) v) u
        ==> beal_pci_read_pack u v lab A
              (\i. beal_pci_probe_read v (lab i) si (Y i) (A i) (P i) (f i)) =
            beal_pci_probe_read (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si
              (\z. Y (FST z) (SND z)) (\z. A (FST z) (SND z))
              (beal_pci_probe_pack u v lab si Y P) (\z. f (FST z) (SND z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_BRIDGE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `A:I->J->beal_env`;
    `\i:I. beal_pci_probe_read (v:(J)net) ((lab:I->J->beal_pm) i) si
             ((Y:I->J->(idx)group) i) ((A:I->J->beal_env) i)
             ((P:I->beal_probe_j) i) ((f:I->J->idx->idx) i)`;
    `\i:I. (((Y:I->J->(idx)group) i),
            beal_pci_probe_rep (v:(J)net) ((lab:I->J->beal_pm) i) si (Y i)
              ((P:I->beal_probe_j) i),
            ((f:I->J->idx->idx) i)):beal_pci_request_j`]
   BEAL_PCI_READ_PACK_EQ_MK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_READ; beal_pci_request; beal_pci_request_grp;
     beal_pci_request_raw; beal_pci_request_fun; ALWAYS_EVENTUALLY;
     beal_pci_probe_read; BEAL_PCI_PROBE_REP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[beal_pci_probe_pack; BEAL_PCI_PROBE_READ_MK;
    BEAL_ASYM_EVENTUALLY_TENSOR; BEAL_PCI_RAW_PACK; beal_pci_request_pack;
    beal_pci_request_grp; beal_pci_request_raw; beal_pci_request_fun;
      BEAL_PCI_PROBE_REP]);;

type_invention_error := false;;
