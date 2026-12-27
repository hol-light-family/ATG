(* ========================================================================= *)
(* The seedless port context; lengths and defects of the probes of bodies    *)
(* and of taps (in the internal model of the probe calculus).                *)
(*                                                                           *)
(*   beal_pci_raw_naked si X b         the seedless port context of the      *)
(*                                     family of bodies b                    *)
(*   beal_pci_tap_port L si X s        the tap port: the seedless port       *)
(*                                     context of the taps at the sites s    *)
(*                                                                           *)
(* The theorems: BEAL_PCI_RAW_NAKED_ISO; BEAL_PCI_PROBE_DEFECT_MK_OF_BODY,   *)
(* _LEN_OF_BODY, _RES_OF_BODY, _SHIFT_SEQ_OF_BODY, _OF_BODY_TAP,             *)
(* _DEFECT_MK_TAP, _LEN_TAP_SEQ, _DEFECT_TAP_SEQ, _TAP_SEQ_MONO, _LEN_TAP,   *)
(* _TAP_MONO, _LEN_TAP_ZERO, _EXISTS_TAP_SEQ_LE, _EXISTS_LE_TAP_SEQ;         *)
(* BEAL_PCI_WORLD_ASSIGNS_SHIFT_SEQ_IFF.                                     *)
(* Unfolding clauses and typing:                                             *)
(* - BEAL_PCI_RAW_NAKED_CLAUSES: environment, body and carrier of the        *)
(*   seedless port context, projections folded.                              *)
(* - BEAL_PCI_RAW_NAKED: it is a context when the family of bodies is valid  *)
(*   (from BEAL_PCI_VALID_SEP).                                              *)
(* - BEAL_PCI_TAP_PORT: the tap port is a context (with BEAL_PCI_VALID_TAP). *)
(*                                                                           *)
(* Encoding: the general rules (finite sets are sets of idx; the series is   *)
(* the two arguments u:(I)net, L:I->beal_pm; maps between families are       *)
(* x:I->idx->idx, meaningful on the carriers; equivalences are maps with     *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the head comment of                *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - Validity of a family of bodies is beal_pc_valid (u,L) X b; it           *)
(*   constrains b only along the ultrafilter, so every statement with a      *)
(*   family of bodies has the typing                                         *)
(*   !i. beal_cone_body (L i) (group_carrier (X i)) (b i) (as the laws of    *)
(*   Beal/beal_probe_calculus_tensor_action.ml). Validity is a hypothesis    *)
(*   of the statements; the constants beal_pci_raw_naked and                 *)
(*   beal_pci_raw_of_body do not take it.                                    *)
(* - The probe of a family of bodies is beal_pci_probe_of_body u L si X b    *)
(*   (the probe of the body when it is valid, the tap at 0 otherwise).       *)
(* - The isomorphism of BEAL_PCI_RAW_NAKED_ISO is the map ixfst on           *)
(*   ixprod X {ixunit}.                                                      *)
(* - The logarithm of the number of elements of X i is                       *)
(*   lib_rlog(&(CARD(group_carrier (X i)))); membership in the sector is     *)
(*   r IN beal_cone_sector_set si; the other notions of the cone are         *)
(*   beal_cone_sector_dot, beal_cone_sector_width, beal_cone_temp,           *)
(*   beal_cone_up of Beal/beal_cone_sector.ml; the site 0 is vec 0 and the   *)
(*   negative of a sequence s of sites is \i. --(s i).                       *)
(* - The defect is the INTERNAL one (with the internal sup); the laws of the *)
(*   probe calculus follow with BEAL_PCI_PROBE_SUP_PRED of                   *)
(*   Beal/beal_probe_calculus_probe_lattice.ml.                              *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pc_groups X where  *)
(*   no probe carries it; beal_pci_raw u L X P; beal_pci_probe u L si X P.   *)
(* - BEAL_PCI_PROBE_EXISTS_TAP_SEQ_LE, _EXISTS_LE_TAP_SEQ: the witness is    *)
(*   t:I->real.                                                              *)
(* - BEAL_PCI_WORLD_ASSIGNS_SHIFT_SEQ_IFF: no typing of x and no             *)
(*   beal_pc_envs A; beal_pci_world_assigns is not normalized, so the world  *)
(*   is a hypothesis.                                                        *)
(*                                                                           *)
(* The cost laws: BEAL_PCI_PROBE_LEN_TAP_SEQ and _DEFECT_TAP_SEQ use         *)
(* BEAL_CONE_COSTS_DRIFT_TAP of Beal/beal_cone_costs_b.ml, and               *)
(* _DEFECT_TAP_SEQ uses BEAL_CONE_COSTS_COST_ATOM of Beal/beal_cone.ml. So   *)
(* the file has the needs lines of Beal/beal_cone.ml and                     *)
(* Beal/beal_cone_costs_b.ml (no cycle: the cone files load no probe file).  *)
(* Inputs: Beal/beal_probe_calculus_probe_defect.ml and the two files of     *)
(* the cost laws. BEAL_PCI_RAW_NAKED_ISO cites BEAL_PCI_BIJ_PROD_UNIT and    *)
(* BEAL_PCI_ENV_IS_ISO_PROD_UNIT of                                          *)
(* Beal/beal_probe_calculus_raw_products.ml.                                 *)
(* Lemma: BEAL_PCI_PROBE_TAP_PORT_CLAUSES (environment, body and carrier of  *)
(* the tap port, projections folded), and                                    *)
(* the OCaml helpers beal_pci_probe_tap_asym_gen_tac and                     *)
(* beal_pci_probe_tap_asym_tac (the pattern of                               *)
(* Beal/beal_probe_calculus_read_realization.ml).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_defect.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The seedless port context.                                                *)
(* ------------------------------------------------------------------------- *)

(* The seedless port context of the family of bodies b *)
let beal_pci_raw_naked = new_definition
 `beal_pci_raw_naked (si:beal_sector) (X:I->(idx)group) (b:I->beal_body) =
    ((\i. beal_cone_env_atom si (group_carrier (X i))),b)`;;

(* The tap port: the seedless port context of the taps at the sites s *)
let beal_pci_tap_port = new_definition
 `beal_pci_tap_port (L:I->beal_pm) (si:beal_sector) (X:I->(idx)group)
                   (s:I->real^2) =
    beal_pci_raw_naked si X
      (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i) (\x:idx. x))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses and typing.                                             *)
(* ------------------------------------------------------------------------- *)

(* The components of the seedless port context, projections folded *)
let BEAL_PCI_RAW_NAKED_CLAUSES = prove
 (`!si (X:I->(idx)group) (b:I->beal_body).
        beal_pci_ctx_env (beal_pci_raw_naked si X b) =
        (\i. beal_cone_env_atom si (group_carrier (X i))) /\
        beal_pci_ctx_body (beal_pci_raw_naked si X b) = b /\
        beal_pci_ctx_car (beal_pci_raw_naked si X b) =
        (\i. group_carrier (X i))`,
  REWRITE_TAC[beal_pci_raw_naked; beal_pci_ctx_env; beal_pci_ctx_body;
              beal_pci_ctx_car; BEAL_CONE_ENV_ATOM]);;

(* The seedless port context of a valid family of bodies is a context (from  *)
(* BEAL_PCI_VALID_SEP)                                                       *)
let BEAL_PCI_RAW_NAKED = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b.
        beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_pci_ctx u L (beal_pci_raw_naked si X b)`,
  ASM_SIMP_TAC[beal_pci_ctx; BEAL_PCI_RAW_NAKED_CLAUSES; GROUP_CARRIER_NONEMPTY;
    BEAL_PCI_VALID_SEP; beal_pc_groups]);;

(* The tap port is a context (with BEAL_PCI_VALID_TAP) *)
let BEAL_PCI_TAP_PORT = prove
 (`!(u:(I)net) (L:I->beal_pm) si X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_ctx u L (beal_pci_tap_port L si X s)`,
  ASM_SMT_TAC[beal_pci_tap_port; BEAL_PCI_RAW_NAKED; BEAL_PCI_VALID_TAP;
    BEAL_CONE_BODY_TAP; BEAL_PC_SERIES_PAIR; beal_pc_groups]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The isomorphism along the map (x,unit) |-> x (ixfst) *)
let BEAL_PCI_RAW_NAKED_ISO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_pci_ctx_iso u L (beal_pci_raw_naked si X b)
              (beal_pci_raw_port X (beal_pci_raw_of_body L X b) si)
              (\i. ixfst)`,
  ASM_SMT_TAC[BEAL_PCI_RAW_OF_BODY; BEAL_PCI_RAW_PORT; beal_pci_ctx_iso;
    BEAL_PCI_RAW_NAKED_CLAUSES; BEAL_PCI_RAW_PORT_CLAUSES;
    BEAL_PCI_RAW_OF_BODY_CLAUSES; BEAL_PCI_BIJ_PROD_UNIT; ALWAYS_EVENTUALLY;
    BEAL_PCI_ENV_IS_ISO_PROD_UNIT]);;

let BEAL_PCI_PROBE_DEFECT_MK_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P b.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_mk u L si X P)
                 (beal_pci_probe_of_body u L si X b))
              (beal_pci_ctx_inc L X (beal_pci_raw_naked si X b) P
                                (\i x. x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_raw]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_OF_BODY] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pci_ctx_inc (L:I->beal_pm) X
    (beal_pci_raw_port X (beal_pci_raw_of_body L X b) si) P (\i. ixfst)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_DEFECT_MK; BEAL_PCI_RAW_OF_BODY]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
    `beal_pci_raw_naked si (X:I->(idx)group) (b:I->beal_body)`;
    `beal_pci_raw_port (X:I->(idx)group)
       (beal_pci_raw_of_body (L:I->beal_pm) X b) si`;
    `P:beal_pci_raw`; `\(i:I) (x:idx). x`; `\i:I. ixfst`]
   BEAL_PCI_CTX_ISO_INC) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_NAKED; BEAL_PCI_RAW_PORT; BEAL_PCI_RAW_NAKED_ISO;
    BEAL_PCI_RAW_NAKED_CLAUSES; ETA_AX; BEAL_PCI_RAW_OF_BODY]);;

(* ------------------------------------------------------------------------- *)
(* Proof tools of this file (OCaml helpers; the pattern of                   *)
(* Beal/beal_probe_calculus_read_realization.ml under this file's name).     *)
(* ------------------------------------------------------------------------- *)

(* Asymptotic linear arithmetic from the asymptotic relations among the      *)
(* assumptions and the further facts ths (facts at the indices), after       *)
(* rewriting all of them and the goal with rw and making bound variables     *)
(* canonical                                                                 *)
let beal_pci_probe_tap_asym_gen_tac = BEAL_ASYM_CANON_ARITH_TAC;;

let beal_pci_probe_tap_asym_tac (rw:thm list) : tactic =
  beal_pci_probe_tap_asym_gen_tac rw [];;

let BEAL_PCI_PROBE_LEN_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X (beal_pci_probe_of_body u L si X b))
              (\i. beal_cone_body_cost (L i) (group_carrier (X i)) (b i)
                     (beal_cone_env_atom si (group_carrier (X i))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_OF_BODY] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_raw_of_body (L:I->beal_pm) X b`]
    BEAL_PCI_PROBE_LEN_MK) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_OF_BODY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_raw_naked si (X:I->(idx)group) (b:I->beal_body)`;
    `beal_pci_raw_port (X:I->(idx)group)
       (beal_pci_raw_of_body (L:I->beal_pm) X b) si`;
    `\i:I. ixfst`] BEAL_PCI_CTX_ISO_PRICE) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_NAKED; BEAL_PCI_RAW_PORT;
               BEAL_PCI_RAW_NAKED_ISO; BEAL_PCI_RAW_OF_BODY] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_RAW_SEED_PRICE_OF_BODY) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  beal_pci_probe_tap_asym_tac
   [beal_pci_raw_len; beal_pci_ctx_price; BEAL_PCI_RAW_NAKED_CLAUSES]);;

let BEAL_PCI_PROBE_RES_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b /\ beal_cone_sector_le sj si
        ==> beal_pci_probe_res u L si X
              (beal_pci_probe_of_body u L si X b) sj =
            beal_pci_probe_of_body u L sj X b`,
  ASM_SMT_TAC[beal_pci_probe_of_body; BEAL_PCI_PROBE_MK_RES;
    BEAL_PCI_RAW_OF_BODY]);;

let BEAL_PCI_PROBE_SHIFT_SEQ_OF_BODY = prove
 (`!(u:(I)net) (L:I->beal_pm) si X b s.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!i. beal_cone_body (L i) (group_carrier (X i)) (b i)) /\
        beal_pc_valid (u,L) X b
        ==> beal_pci_probe_shift_seq u L si X
              (beal_pci_probe_of_body u L si X b) s =
            beal_pci_probe_of_body u L si X
              (\i. beal_cone_body_shift (L i) (group_carrier (X i))
                     (b i) (s i))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[beal_pci_probe_of_body; GSYM BEAL_PCI_PROBE_MK_SHIFT;
    BEAL_PCI_RAW_OF_BODY; BEAL_PCI_VALID_SHIFT] THEN
  ASM_SIMP_TAC[beal_pci_raw_shift; BEAL_PCI_RAW_OF_BODY_CLAUSES;
    beal_pci_raw_of_body; BEAL_CONE_BODY_COMAP_SHIFT;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR]);;

(* From the definitions, with BEAL_PCI_VALID_TAP *)
let BEAL_PCI_PROBE_OF_BODY_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X s.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_pci_probe_of_body u L si X
              (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i)
                     (\x:idx. x)) =
            beal_pci_probe_tap_seq u L si X s`,
  ASM_SMT_TAC[beal_pci_probe_of_body; BEAL_PCI_VALID_TAP; beal_pci_probe_tap_seq;
    beal_pci_raw_tap]);;

(* From BEAL_PCI_PROBE_OF_BODY_TAP and BEAL_PCI_PROBE_DEFECT_MK_OF_BODY *)
let BEAL_PCI_PROBE_DEFECT_MK_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P s.
        beal_pc_series (u,L) /\ beal_pci_raw u L X P
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_mk u L si X P)
                 (beal_pci_probe_tap_seq u L si X s))
              (beal_pci_ctx_inc L X (beal_pci_tap_port L si X s) P
                                (\i x. x))`,
  ASM_SMT_TAC[beal_pci_raw; BEAL_PCI_PROBE_OF_BODY_TAP; beal_pci_tap_port;
    BEAL_PCI_PROBE_DEFECT_MK_OF_BODY; BEAL_PCI_VALID_TAP; BEAL_CONE_BODY_TAP;
    BEAL_PC_SERIES_PAIR; beal_pc_groups]);;

let BEAL_PCI_PROBE_LEN_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X (beal_pci_probe_tap_seq u L si X a))
              (\i. beal_cone_sector_dot si (a i) *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_OF_BODY_TAP] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `\i:I. beal_cone_body_tap ((L:I->beal_pm) i)
             (group_carrier ((X:I->(idx)group) i)) ((a:I->real^2) i)
             (\x:idx. x)`] BEAL_PCI_PROBE_LEN_OF_BODY) THEN
  ASM_SIMP_TAC[BEAL_PCI_VALID_TAP; BEAL_CONE_BODY_TAP; BEAL_CONE_COSTS_DRIFT_TAP;
    GROUP_CARRIER_NONEMPTY; BEAL_CONE_ENV_ATOM; BEAL_PCI_DRIFT_ATOM]);;

(* The components of the tap port, projections folded *)
let BEAL_PCI_PROBE_TAP_PORT_CLAUSES = prove
 (`!(L:I->beal_pm) si X s.
        beal_pci_ctx_env (beal_pci_tap_port L si X s) =
        (\i. beal_cone_env_atom si (group_carrier (X i))) /\
        beal_pci_ctx_body (beal_pci_tap_port L si X s) =
        (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (s i)
               (\x:idx. x)) /\
        beal_pci_ctx_car (beal_pci_tap_port L si X s) =
        (\i. group_carrier (X i))`,
  REWRITE_TAC[beal_pci_tap_port; BEAL_PCI_RAW_NAKED_CLAUSES]);;

let BEAL_PCI_PROBE_DEFECT_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_tap_seq u L si X a)
                 (beal_pci_probe_tap_seq u L si X b))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i) -
                               beal_cone_temp r (b i)) (&0)) *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `b:I->real^2`] BEAL_PCI_TAP_PORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* BEAL_PCI_PROBE_DEFECT_MK_TAP and BEAL_PCI_CTX_INC_TAP *)
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `beal_pci_raw_tap (L:I->beal_pm) X a`;
                 `b:I->real^2`] BEAL_PCI_PROBE_DEFECT_MK_TAP) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_TAP; BEAL_PCI_PROBE_MK_TAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `beal_pci_tap_port (L:I->beal_pm) si X b`; `a:I->real^2`;
                 `\(i:I) (x:idx). x`] BEAL_PCI_CTX_INC_TAP) THEN
  ASM_REWRITE_TAC[BEAL_PCI_PROBE_TAP_PORT_CLAUSES] THEN DISCH_TAC THEN
  (* the two prices at one index: BEAL_CONE_COSTS_COST_ATOM,                 *)
  (* BEAL_CONE_COSTS_DRIFT_TAP, BEAL_PCI_DRIFT_ATOM,                         *)
  (* BEAL_CONE_SECTOR_W_PAIR_SUB, BEAL_CONE_SECTOR_W_PAIR                    *)
  SUBGOAL_THEN
   `!i:I. beal_pci_ctx_price (L:I->beal_pm)
            (beal_pci_ctx_more L (beal_pci_tap_port L si X b)
               (\i. beal_cone_body_tap (L i) (group_carrier (X i)) (a i)
                      (\x:idx. x))) i -
          beal_pci_ctx_price L (beal_pci_tap_port L si X b) i =
          beal_cone_sector_width si
            (\r. max (beal_cone_temp r (a i) - beal_cone_temp r (b i)) (&0)) *
          lib_rlog(&(CARD(group_carrier (X i))))`
   (fun th -> beal_pci_probe_tap_asym_gen_tac [] [th]) THEN
  X_GEN_TAC `i:I` THEN
  ASM_SIMP_TAC[beal_pci_ctx_price; BEAL_PCI_CTX_MORE_CLAUSES;
    BEAL_PCI_PROBE_TAP_PORT_CLAUSES; BEAL_CONE_COSTS_DRIFT_TAP;
    GROUP_CARRIER_NONEMPTY; BEAL_CONE_ENV_ATOM; BEAL_PCI_DRIFT_ATOM] THEN
  REWRITE_TAC[GSYM BEAL_CONE_BODY_TAPS_SINGLETON] THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_TAPS_UNION; FINITE_SING] THEN
  ASM_SIMP_TAC[BEAL_CONE_COSTS_COST_ATOM; FINITE_UNION; FINITE_SING;
               EMPTY_UNION; NOT_INSERT_EMPTY; GROUP_CARRIER_NONEMPTY] THEN
  REWRITE_TAC[GSYM REAL_SUB_RDISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SET_RULE `{b:real^2} UNION {a} = {a,b}`;
    BEAL_CONE_SECTOR_W_PAIR_SUB] THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_W_PAIR; BEAL_CONE_TEMP_SUB;
              BEAL_CONE_TEMP_ZERO]);;

let BEAL_PCI_PROBE_TAP_SEQ_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        eventually
         (\i. !r. r IN beal_cone_sector_set si
                  ==> beal_cone_temp r (a i) <= beal_cone_temp r (b i)) u
        ==> beal_pci_probe_le (beal_pci_probe_tap_seq u L si X a)
                              (beal_pci_probe_tap_seq u L si X b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PCI_PROBE_LE_IFF] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_HAS_TAP_SEQ; BEAL_PCI_WORLD_AT_SEQ_COOL_ON]);;

(* From BEAL_PCI_PROBE_LEN_TAP_SEQ (the definition of beal_pci_probe_tap) *)
let BEAL_PCI_PROBE_LEN_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X (beal_pci_probe_tap u L si X a))
              (\i. beal_cone_sector_dot si a *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  ASM_SMT_TAC[beal_pci_probe_tap; BEAL_PCI_PROBE_LEN_TAP_SEQ]);;

(* From BEAL_PCI_PROBE_TAP_SEQ_MONO *)
let BEAL_PCI_PROBE_TAP_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X a b.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pci_probe_le (beal_pci_probe_tap u L si X a)
                              (beal_pci_probe_tap u L si X b)`,
  ASM_SMT_TAC[beal_pci_probe_tap; BEAL_PCI_PROBE_TAP_SEQ_MONO;
    ALWAYS_EVENTUALLY]);;

(* From BEAL_PCI_PROBE_LEN_TAP: the dot of the zero site is the integral of  *)
(* zero                                                                      *)
let BEAL_PCI_PROBE_LEN_TAP_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X.
        beal_pc_series (u,L) /\ beal_pc_groups X
        ==> beal_asym_eq u
              (beal_pci_probe_len u L si X (beal_pci_probe_tap u L si X (vec 0)))
              (\i. &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `vec 0:real^2`] BEAL_PCI_PROBE_LEN_TAP) THEN
  ASM_REWRITE_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_ZERO;
                  beal_cone_sector_width; beal_cone_slope_integral;
                  REAL_MUL_LZERO; REAL_INTEGRAL_0; COND_ID]);;

let BEAL_PCI_PROBE_EXISTS_TAP_SEQ_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> ?t:I->real.
              beal_pci_probe_le
                (beal_pci_probe_tap_seq u L si X (\i. beal_cone_up (t i))) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `beal_pc_groups (X:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pci_raw]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `si:beal_sector` o
    MATCH_MP BEAL_PCI_RAW_PORT) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`;
                 `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`]
    BEAL_PCI_CTX_EXISTS_AT) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_TAP; GSYM BEAL_PCI_PROBE_PORT_INC_EQ_ZERO;
    BEAL_PCI_RAW_TAP] THEN
  MATCH_MP_TAC BEAL_PCI_CTX_SUPPLIES_INC THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_TAP; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    BEAL_PCI_CTX_SUPPLIES_TAP] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_raw_port (X:I->(idx)group) (p:beal_pci_raw) si`;
    `\i:I. beal_cone_up (t i)`; `\(i:I) (c:idx). c`; `\i:I. ixfst`]
   BEAL_PCI_CTX_AT_MAP) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let BEAL_PCI_PROBE_EXISTS_LE_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> ?t:I->real.
              beal_pci_probe_le P
                (beal_pci_probe_tap_seq u L si X (\i. beal_cone_up (t i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  ASM_SMT_TAC[beal_pci_raw; BEAL_PCI_RAW_EXISTS_HIGH; BEAL_PCI_PROBE_MK_TAP;
    BEAL_PCI_PROBE_MK_LE_MK; BEAL_PCI_RAW_TAP; BEAL_PCI_CTX_SUPPLIES_TAP]);;

let BEAL_PCI_WORLD_ASSIGNS_SHIFT_SEQ_IFF = prove
 (`!(u:(I)net) (L:I->beal_pm) W A x s.
        beal_pc_series (u,L) /\ beal_pci_world u L W /\
        beal_pci_world_assigns u L W A x
        ==> (beal_pci_world_assigns u L (beal_pci_world_shift_seq W s) A x <=>
             beal_pci_world_at_seq u L W (\i. --(s i)) x)`,
  ASM_SMT_TAC[BEAL_PCI_WORLD_ASSIGNS_SHIFT; BEAL_PCI_WORLD_ASSIGNS_LOC]);;

type_invention_error := false;;
