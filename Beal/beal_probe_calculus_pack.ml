(* ========================================================================= *)
(* Packing, a part of the public laws of the probe calculus: a family of     *)
(* probes or readings of the series L i, all on the index type J with the    *)
(* ultrafilter v, is packed along an ultrafilter u on I into ONE probe or    *)
(* reading of the packed series on the index type I#J; the laws by which     *)
(* packing commutes with operations of the calculus.                         *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - BEAL_PC_SERIES_PACK: the packed series is a series; needed to use any   *)
(*   law of the calculus at the packed series.                               *)
(* - BEAL_PC_PROBE_PACK, BEAL_PC_READ_PACK: the pack of probes is a probe,   *)
(*   of readings a reading, of the packed series. Both are proved from the   *)
(*   definitions of the internal model: the packed raw probes and requests   *)
(*   are valid at the index type I#J because the members are valid at every  *)
(*   i (BEAL_ASYM_EVENTUALLY_TENSOR).                                        *)
(* - Probes: BEAL_PC_PROBE_LEN_PACK, _DEFECT_PACK, _PACK_SUP, _PACK_INF,     *)
(*   _PACK_TAP, _PACK_SHIFT_SEQ, _PACK_SHIFT, _PACK_PULL, _PACK_RES,         *)
(*   _PACK_FOCUS, _PACK_MONO, _PACK_CONGR.                                   *)
(* - Readings: BEAL_PC_READ_COST_PACK, _PACK_SUP, _PACK_TAP_SEQ, _PACK_TAP,  *)
(*   _PACK_READ, _UB_PACK, _PACK_MONO, _INTERP_PACK, _REALIZES_PACK.         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (all public constants;    *)
(* beal_pc_probe_pack and beal_pc_read_pack are defined there);              *)
(* Beal/beal_probe_calculus_tensor_action.ml and                             *)
(* Beal/beal_probe_calculus_series_products.ml (the packed series            *)
(* beal_pc_series_pack; through it Beal/beal_asymptotic_iteration.ml:        *)
(* beal_asym_tensor, beal_asym_pack, BEAL_ASYM_TENSOR_ULTRAFILTER). No       *)
(* statement or proof here uses a law of                                     *)
(* Beal/beal_probe_calculus_reading_laws.ml. The statements mention public   *)
(* constants only; two proofs (BEAL_PC_PROBE_PACK, BEAL_PC_READ_PACK) unfold *)
(* definitions of the internal model, which the definitions file loads. By   *)
(* the needs lines below the file loads the files of the internal model      *)
(* whose statements the proofs cite (the definitions file loads them         *)
(* already; no file of the model needs a file of the public laws).           *)
(*                                                                           *)
(* Encoding. THREE index types occur.                                        *)
(* - The data. u:(I)net with lib_ultrafilter u; v:(J)net; lab:I->J->beal_pm, *)
(*   the laboratories. The family of series is \i. (v,lab i): the series     *)
(*   L i is the pair (v,lab i), of type (J)net#(J->beal_pm), and its typing  *)
(*   is !i. beal_pc_series (v,lab i) (it contains lib_ultrafilter v). The    *)
(*   packed series is beal_pc_series_pack u v lab, of type                   *)
(*   (I#J)net#(I#J->beal_pm): its net is beal_asym_tensor u v (u the outer   *)
(*   index) and its laboratory at z is lab (FST z) (SND z).                  *)
(* - A family over I and J (groups X, Y; environments A, B; sites a; maps f; *)
(*   bodies b) is a curried function X:I->J->(idx)group, A:I->J->beal_env,   *)
(*   a:I->J->real^2, f:I->J->idx->idx, b:I->J->beal_body; the member at i is *)
(*   X i, A i, ..., a family over J. The family of the packed series is      *)
(*   \z. X (FST z) (SND z), a family over I#J.                               *)
(* - Probes and readings at the inner type. A family of probes is            *)
(*   P:I->beal_probe_j with !i. beal_pc_probe (v,lab i) si (X i) (P i);      *)
(*   beal_probe_j is beal_probe at the index type J: P i is a predicate on   *)
(*   (A,J)beal_pc_world and values J->(A,J)beal_pc_samples->idx. A family of *)
(*   readings is R:I->beal_probe_j with !i. beal_pc_read (v,lab i) (A i)     *)
(*   (R i). The typing is for ALL i (pack takes a representative of every    *)
(*   member).                                                                *)
(* - Probes and readings at the packed type. beal_pc_probe_pack u v lab si X *)
(*   P and beal_pc_read_pack u v lab A R are predicates on                   *)
(*   (A,I#J)beal_pc_world and values I#J->(A,I#J)beal_pc_samples->idx: a     *)
(*   probe of beal_pc_series_pack u v lab on \z. X (FST z) (SND z) and a     *)
(*   reading of it on \z. A (FST z) (SND z) (BEAL_PC_PROBE_PACK,             *)
(*   BEAL_PC_READ_PACK). Every operation on the right-hand sides is the      *)
(*   public constant at the series beal_pc_series_pack u v lab and the       *)
(*   uncurried families; on the left-hand sides at (v,lab i) and the members *)
(*   X i, A i. No statement mentions a world or a world value.               *)
(* - Asymptotic quantities. A family of asymptotic quantities is             *)
(*   d:I->J->real (len, defect, cost of the members: \i. beal_pc_probe_len   *)
(*   (v,lab i) si (X i) (P i)), and its pack is beal_asym_pack d = \z. d     *)
(*   (FST z) (SND z); the equations between packed quantities are            *)
(*   beal_asym_eq (beal_asym_tensor u v) (the net of the packed series).     *)
(* - Eventually in i along u, P i (BEAL_PC_PROBE_PACK_MONO, _PACK_CONGR,     *)
(*   BEAL_PC_READ_PACK_MONO, _UB_PACK, _INTERP_PACK, _REALIZES_PACK) is      *)
(*   eventually (\i. P i) u, with the property of the member i at the series *)
(*   (v,lab i); eventually in i along u, eventually in j along v             *)
(*   (BEAL_PC_READ_PACK_READ) is eventually                                  *)
(*   (\i. eventually (\j. p i j) v) u, the right-hand side of                *)
(*   BEAL_ASYM_EVENTUALLY_TENSOR.                                            *)
(* - Probes and readings are normalized predicates, so the equations between *)
(*   packed probes and readings are HOL equations: both sides are normalized *)
(*   by their definitions (the pack, the taps and shifts of sequences, pull, *)
(*   restriction, read are values of the constructors beal_pci_probe_mk,     *)
(*   beal_pci_read_mk of the internal model; sup, inf are the operations on  *)
(*   predicates, which keep normalization; focus is a probe by its typing).  *)
(*   The order is beal_pc_probe_le, beal_pc_read_le.                         *)
(* - BEAL_PC_PROBE_PACK_PULL: P i is a probe on X i and f i j a              *)
(*   homomorphism from Y i j to X i j, so the term is                        *)
(*   beal_pc_probe_pull (v,lab i) si (Y i) (X i) (P i) a (f i) (the result   *)
(*   on Y i): the carriers stand in the order (source of f, target of f) of  *)
(*   the public constant.                                                    *)
(* - BEAL_PC_PROBE_PACK_TAP and the two tap laws of readings have no probe   *)
(*   or reading variable: the families are typed by !i. beal_pc_groups (X    *)
(*   i), !i. beal_pc_envs (A i).                                             *)
(* - BEAL_PC_PROBE_PACK_RES, _PACK_FOCUS have the hypotheses on the sectors  *)
(*   beal_cone_sector_le sj si, beal_cone_sector_le si sj.                   *)
(*                                                                           *)
(* Proofs. Proved without the laws of the internal model:                    *)
(* BEAL_PC_SERIES_PACK; BEAL_PC_PROBE_PACK_SHIFT, BEAL_PC_READ_PACK_TAP      *)
(* (from _PACK_SHIFT_SEQ, _PACK_TAP_SEQ by the definitions of shift and      *)
(* tap); BEAL_PC_PROBE_PACK_CONGR (from _PACK_MONO and the antisymmetry of   *)
(* the order of predicates). The other 20 are proved from the statements of  *)
(* the internal model: BEAL_PC_... from BEAL_PCI_.... 14 ARE the internal    *)
(* statement after unfolding (BEAL_PC_PK_CITE_TAC, below);                   *)
(* BEAL_PC_PROBE_PACK and BEAL_PC_READ_PACK only have more hypotheses than   *)
(* theirs. The four laws with lattice operations (BEAL_PC_PROBE_DEFECT_PACK, *)
(* _PACK_SUP, _PACK_INF; BEAL_PC_READ_PACK_SUP) use the bridges              *)
(* BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED, BEAL_PCI_READ_SUP_PRED  *)
(* at the members (v,lab i) and at the packed series. The internal           *)
(* statements are proved in their own files.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_raw_probes.ml";;
needs "Beal/beal_probe_calculus_saturation_world.ml";;
needs "Beal/beal_probe_calculus_read_logic.ml";;
needs "Beal/beal_probe_calculus_read_split.ml";;
needs "Beal/beal_probe_calculus_read_tap.ml";;
needs "Beal/beal_probe_calculus_read_pack.ml";;
needs "Beal/beal_probe_calculus_probe_basic.ml";;
needs "Beal/beal_probe_calculus_probe_elementary.ml";;
needs "Beal/beal_probe_calculus_probe_lattice.ml";;
needs "Beal/beal_probe_calculus_probe_valuation.ml";;
needs "Beal/beal_probe_calculus_probe_focus.ml";;
needs "Beal/beal_probe_calculus_probe_pack.ml";;
needs "Beal/beal_probe_calculus_read_bridge.ml";;
needs "Beal/beal_probe_calculus_tensor_action.ml";;
needs "Beal/beal_probe_calculus_series_products.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Citation of the internal statements (the model of the probe calculus). A  *)
(* public constant is the internal constant at FST L, SND L                  *)
(* (Beal/beal_probe_calculus_definitions.ml). So a public law is the         *)
(* internal statement BEAL_PCI_... once the series L is split into the pair  *)
(* (u,L) and the public definitions are unfolded, together with the internal *)
(* definitions of the list beal_pc_pk_intdefs (at, shift, tap, ...).         *)
(*   BEAL_PC_PK_CITE_TAC th: the law IS the internal statement th.           *)
(* A theorem with hypotheses is refused (MATCH_ACCEPT_TAC would pass them    *)
(* on).                                                                      *)
(* ------------------------------------------------------------------------- *)

(* public constants that are internal constants at FST L, SND L, or are      *)
(* defined from such constants                                               *)
let beal_pc_pk_pubdefs =
 [beal_pc_world; beal_pc_world_typed; beal_pc_world_at_seq;
  beal_pc_world_at; beal_pc_world_assigns; beal_pc_world_has;
  beal_pc_world_shift_seq; beal_pc_world_shift; beal_pc_probe;
  beal_pc_probe_le; beal_pc_probe_fsup; beal_pc_probe_tap_seq;
  beal_pc_probe_tap; beal_pc_probe_shift_seq; beal_pc_probe_shift;
  beal_pc_probe_pull; beal_pc_probe_transfer; beal_pc_probe_pi;
  beal_pc_probe_prod; beal_pc_probe_res; beal_pc_probe_len;
  beal_pc_probe_cap; beal_pc_probe_focus; beal_pc_probe_mask;
  beal_pc_world_sees; beal_pc_probe_read; beal_pc_read; beal_pc_read_le;
  beal_pc_read_cost; beal_pc_read_tap_seq; beal_pc_read_tap;
  beal_pc_read_comap; beal_pc_read_raise; beal_pc_read_ub;
  beal_pc_read_interp; beal_pc_probe_of_body; beal_pc_read_realizes;
  beal_pc_probe_pack; beal_pc_read_pack; beal_pc_series_pack];;

(* internal definitions that are unfolded with them *)
let beal_pc_pk_intdefs =
 [beal_pci_world_at; beal_pci_world_shift; beal_pci_world_has;
  beal_pci_probe_le; beal_pci_probe_fsup; beal_pci_probe_tap;
  beal_pci_probe_shift; beal_pci_probe_cap; beal_pci_probe_mask;
  beal_pci_world_sees; beal_pci_read_le; beal_pci_read_tap];;

let BEAL_PC_PK_CITE_TAC th =
  if not (hyp th = []) then failwith "BEAL_PC_PK_CITE_TAC: hypotheses"
  else
  TRY(GEN_REWRITE_TAC I [FORALL_PAIR_THM]) THEN
  REWRITE_TAC beal_pc_pk_pubdefs THEN REWRITE_TAC beal_pc_pk_intdefs THEN
  MATCH_ACCEPT_TAC(REWRITE_RULE beal_pc_pk_intdefs th);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the four laws with lattice operations (lower-case names, not   *)
(* laws): at a series L the internal sup, inf and defect of probes and the   *)
(* internal sup of readings are the public operations on predicates (the     *)
(* bridges BEAL_PCI_PROBE_SUP_PRED, BEAL_PCI_PROBE_INF_PRED,                 *)
(* BEAL_PCI_READ_SUP_PRED). They are used at the members (v,lab i) and at    *)
(* the packed series.                                                        *)
(* ------------------------------------------------------------------------- *)

let beal_pc_pk_psup = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pci_probe_sup (FST L) (SND L) si X P Q =
            beal_pc_probe_sup P Q`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_probe; beal_pc_probe_sup] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_PROBE_SUP_PRED);;

let beal_pc_pk_pinf = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pci_probe_inf (FST L) (SND L) si X P Q =
            beal_pc_probe_inf X P Q`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_probe; beal_pc_probe_inf] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_PROBE_INF_PRED);;

let beal_pc_pk_pdefect = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\ beal_pc_probe L si X P /\ beal_pc_probe L si X Q
        ==> beal_pci_probe_defect (FST L) (SND L) si X P Q =
            beal_pc_probe_defect L si X P Q`,
  SIMP_TAC[beal_pci_probe_defect; beal_pc_probe_defect; beal_pc_probe_len;
           beal_pc_pk_psup]);;

let beal_pc_pk_rsup = prove
 (`!(L:beal_series) A R S.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S
        ==> beal_pci_read_sup (FST L) (SND L) A R S = beal_pc_read_sup R S`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_read; beal_pc_read_sup] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_READ_SUP_PRED);;

(* ------------------------------------------------------------------------- *)
(* The packed series is a series.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_SERIES_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i))
        ==> beal_pc_series (beal_pc_series_pack u v lab)`,
  ASM_SIMP_TAC[beal_pc_series_pack; beal_pc_series;
    BEAL_ASYM_TENSOR_ULTRAFILTER]);;

(* ------------------------------------------------------------------------- *)
(* Probes.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The pack of probes is a probe of the packed series (the statement of the  *)
(* model: the pack of the chosen raw probes of the members is a raw probe of *)
(* the packed series)                                                        *)
let BEAL_PC_PROBE_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i))
        ==> beal_pc_probe (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P)`,
  REWRITE_TAC beal_pc_pk_pubdefs THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_PACK]);;

let BEAL_PC_PROBE_LEN_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pc_probe_len (beal_pc_series_pack u v lab)
                 si (\z. X (FST z) (SND z))
                 (beal_pc_probe_pack u v lab si X P))
              (beal_asym_pack
                 (\i. beal_pc_probe_len (v,lab i) si (X i) (P i)))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_LEN_PACK);;

let BEAL_PC_PROBE_DEFECT_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (Q i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pc_probe_defect (beal_pc_series_pack u v lab)
                 si (\z. X (FST z) (SND z))
                 (beal_pc_probe_pack u v lab si X P)
                 (beal_pc_probe_pack u v lab si X Q))
              (beal_asym_pack
                 (\i. beal_pc_probe_defect (v,lab i) si (X i) (P i) (Q i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_pc_series_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)`;
    `si:beal_sector`; `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X P`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Q`]
   beal_pc_pk_pdefect) THEN
  ASM_SIMP_TAC[BEAL_PC_SERIES_PACK; BEAL_PC_PROBE_PACK] THEN
  SUBGOAL_THEN
   `(\i:I. beal_pc_probe_defect ((v:(J)net),(lab:I->J->beal_pm) i) si (X i)
                                (P i) (Q i)) =
    (\i. beal_pci_probe_defect v (lab i) si (X i) (P i) (Q i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_pk_pdefect];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_series_pack; beal_pc_probe_pack; beal_pc_probe;
    BEAL_PCI_PROBE_DEFECT_PACK]);;

let BEAL_PC_PROBE_PACK_SUP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (Q i))
        ==> beal_pc_probe_pack u v lab si X
              (\i. beal_pc_probe_sup (P i) (Q i)) =
            beal_pc_probe_sup
              (beal_pc_probe_pack u v lab si X P)
              (beal_pc_probe_pack u v lab si X Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_pc_series_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)`;
    `si:beal_sector`; `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X P`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Q`]
   beal_pc_pk_psup) THEN
  ASM_SIMP_TAC[BEAL_PC_SERIES_PACK; BEAL_PC_PROBE_PACK] THEN
  SUBGOAL_THEN
   `(\i:I. beal_pc_probe_sup ((P:I->beal_probe_j) i) (Q i)) =
    (\i. beal_pci_probe_sup (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                            (P i) (Q i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_pk_psup];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_series_pack; beal_pc_probe_pack; beal_pc_probe;
    BEAL_PCI_PROBE_PACK_SUP]);;

let BEAL_PC_PROBE_PACK_INF = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (Q i))
        ==> beal_pc_probe_pack u v lab si X
              (\i. beal_pc_probe_inf (X i) (P i) (Q i)) =
            beal_pc_probe_inf (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P)
              (beal_pc_probe_pack u v lab si X Q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_pc_series_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)`;
    `si:beal_sector`; `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X P`;
    `beal_pc_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Q`]
   beal_pc_pk_pinf) THEN
  ASM_SIMP_TAC[BEAL_PC_SERIES_PACK; BEAL_PC_PROBE_PACK] THEN
  SUBGOAL_THEN
   `(\i:I. beal_pc_probe_inf ((X:I->J->(idx)group) i)
                             ((P:I->beal_probe_j) i) (Q i)) =
    (\i. beal_pci_probe_inf (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                            (P i) (Q i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_pk_pinf];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_series_pack; beal_pc_probe_pack; beal_pc_probe;
    BEAL_PCI_PROBE_PACK_INF]);;

let BEAL_PC_PROBE_PACK_TAP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_groups (X i))
        ==> beal_pc_probe_pack u v lab si X
              (\i. beal_pc_probe_tap (v,lab i) si (X i) a) =
            beal_pc_probe_tap (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z)) a`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_TAP);;

let BEAL_PC_PROBE_PACK_SHIFT_SEQ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j) a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i))
        ==> beal_pc_probe_pack u v lab si X
              (\i. beal_pc_probe_shift_seq (v,lab i) si (X i) (P i) (a i)) =
            beal_pc_probe_shift_seq (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P)
              (\z. a (FST z) (SND z))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_SHIFT_SEQ);;

let BEAL_PC_PROBE_PACK_SHIFT = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j) a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i))
        ==> beal_pc_probe_pack u v lab si X
              (\i. beal_pc_probe_shift (v,lab i) si (X i) (P i) a) =
            beal_pc_probe_shift (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P) a`,
  ASM_SIMP_TAC[beal_pc_probe_shift; BEAL_PC_PROBE_PACK_SHIFT_SEQ]);;

(* P i on X i, f i j a homomorphism from Y i j to X i j; the pulled probes   *)
(* are on Y i                                                                *)
let BEAL_PC_PROBE_PACK_PULL = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Y (P:I->beal_probe_j)
    a f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_groups (Y i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i j. group_homomorphism (Y i j,X i j) (f i j))
        ==> beal_pc_probe_pack u v lab si Y
              (\i. beal_pc_probe_pull (v,lab i) si (Y i) (X i) (P i) a
                                      (f i)) =
            beal_pc_probe_pull (beal_pc_series_pack u v lab) si
              (\z. Y (FST z) (SND z)) (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P) a
              (\z. f (FST z) (SND z))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_PULL);;

(* P i on the sector si, restricted to sj with sj <= si *)
let BEAL_PC_PROBE_PACK_RES = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si sj X (P:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_pack u v lab sj X
              (\i. beal_pc_probe_res (v,lab i) si (X i) (P i) sj) =
            beal_pc_probe_res (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P) sj`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_RES);;

(* P i on the sector si, focused to sj with si <= sj *)
let BEAL_PC_PROBE_PACK_FOCUS = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si sj X (P:I->beal_probe_j)
    a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        beal_cone_sector_le si sj
        ==> beal_pc_probe_pack u v lab sj X
              (\i. beal_pc_probe_focus (v,lab i) si (X i) (P i) sj a) =
            beal_pc_probe_focus (beal_pc_series_pack u v lab) si
              (\z. X (FST z) (SND z))
              (beal_pc_probe_pack u v lab si X P) sj a`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_FOCUS);;

let BEAL_PC_PROBE_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (Q i)) /\
        eventually (\i. beal_pc_probe_le (P i) (Q i)) u
        ==> beal_pc_probe_le (beal_pc_probe_pack u v lab si X P)
                             (beal_pc_probe_pack u v lab si X Q)`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_PROBE_PACK_MONO);;

let BEAL_PC_PROBE_PACK_CONGR = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (P i)) /\
        (!i. beal_pc_probe (v,lab i) si (X i) (Q i)) /\
        eventually (\i. P i = Q i) u
        ==> beal_pc_probe_pack u v lab si X P =
            beal_pc_probe_pack u v lab si X Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `eventually (\i:I. beal_pc_probe_le ((P:I->beal_probe_j) i) (Q i)) u /\
    eventually (\i:I. beal_pc_probe_le ((Q:I->beal_probe_j) i) (P i)) u`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; beal_pc_probe_le];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_PACK_MONO; beal_pc_probe_le; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Readings.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The pack of readings is a reading of the packed series (the statement of  *)
(* the model: the pack of the chosen probe requests of the members is a      *)
(* probe request of the packed series)                                       *)
let BEAL_PC_READ_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i))
        ==> beal_pc_read (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z)) (beal_pc_read_pack u v lab A R)`,
  REWRITE_TAC beal_pc_pk_pubdefs THEN ASM_SIMP_TAC[BEAL_PCI_READ_PACK]);;

let BEAL_PC_READ_COST_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pc_read_cost (beal_pc_series_pack u v lab)
                 (\z. A (FST z) (SND z)) (beal_pc_read_pack u v lab A R))
              (beal_asym_pack (\i. beal_pc_read_cost (v,lab i) (A i) (R i)))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_COST_PACK);;

let BEAL_PC_READ_PACK_SUP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (S i))
        ==> beal_pc_read_pack u v lab A (\i. beal_pc_read_sup (R i) (S i)) =
            beal_pc_read_sup (beal_pc_read_pack u v lab A R)
                             (beal_pc_read_pack u v lab A S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_pc_series_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm)`;
    `\z:I#J. (A:I->J->beal_env) (FST z) (SND z)`;
    `beal_pc_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A R`;
    `beal_pc_read_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A S`]
   beal_pc_pk_rsup) THEN
  ASM_SIMP_TAC[BEAL_PC_SERIES_PACK; BEAL_PC_READ_PACK] THEN
  SUBGOAL_THEN
   `(\i:I. beal_pc_read_sup ((R:I->beal_probe_j) i) (S i)) =
    (\i. beal_pci_read_sup (v:(J)net) ((lab:I->J->beal_pm) i) (A i)
                           (R i) (S i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pc_pk_rsup];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_pc_series_pack; beal_pc_read_pack; beal_pc_read;
    BEAL_PCI_READ_PACK_SUP]);;

(* f into any type *)
let BEAL_PC_READ_PACK_TAP_SEQ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A a (f:I->J->idx->B).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i))
        ==> beal_pc_read_pack u v lab A
              (\i. beal_pc_read_tap_seq (v,lab i) (A i) (a i) (f i)) =
            beal_pc_read_tap_seq (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z)) (\z. a (FST z) (SND z))
              (\z. f (FST z) (SND z))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_PACK_TAP_SEQ);;

let BEAL_PC_READ_PACK_TAP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A a (f:I->J->idx->B).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i))
        ==> beal_pc_read_pack u v lab A
              (\i. beal_pc_read_tap (v,lab i) (A i) a (f i)) =
            beal_pc_read_tap (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z)) a (\z. f (FST z) (SND z))`,
  ASM_SIMP_TAC[beal_pc_read_tap; BEAL_PC_READ_PACK_TAP_SEQ]);;

(* P i a probe on the groups Y i, the readings on the environments A i,      *)
(* f i j a map from the carrier of A i j to Y i j                            *)
let BEAL_PC_READ_PACK_READ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si Y A
    (P:I->beal_probe_j) f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_envs (A i)) /\
        (!i. beal_pc_probe (v,lab i) si (Y i) (P i)) /\
        (!i j x. x IN beal_cone_env_carrier (A i j)
                 ==> f i j x IN group_carrier (Y i j)) /\
        eventually
         (\i. eventually (\j. beal_cone_env_typed (A i j) si (f i j)) v) u
        ==> beal_pc_read_pack u v lab A
              (\i. beal_pc_probe_read (v,lab i) si (Y i) (A i) (P i) (f i)) =
            beal_pc_probe_read (beal_pc_series_pack u v lab)
              si (\z. Y (FST z) (SND z)) (\z. A (FST z) (SND z))
              (beal_pc_probe_pack u v lab si Y P) (\z. f (FST z) (SND z))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_PACK_READ);;

(* d a family of asymptotic quantities, d:I->J->real *)
let BEAL_PC_READ_UB_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j) d.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (S i)) /\
        eventually (\i. beal_pc_read_ub (v,lab i) (A i) (R i) (S i) (d i)) u
        ==> beal_pc_read_ub (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z))
              (beal_pc_read_pack u v lab A R) (beal_pc_read_pack u v lab A S)
              (beal_asym_pack d)`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_UB_PACK);;

let BEAL_PC_READ_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (S i)) /\
        eventually (\i. beal_pc_read_le (R i) (S i)) u
        ==> beal_pc_read_le (beal_pc_read_pack u v lab A R)
                            (beal_pc_read_pack u v lab A S)`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_PACK_MONO);;

let BEAL_PC_READ_INTERP_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A
    (R:I->beal_probe_j) (S:I->beal_probe_j) (Rm:I->beal_probe_j) t.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (S i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (Rm i)) /\
        eventually
         (\i. beal_pc_read_interp (v,lab i) (A i) t (R i) (S i) (Rm i)) u
        ==> beal_pc_read_interp (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z)) t
              (beal_pc_read_pack u v lab A R) (beal_pc_read_pack u v lab A S)
              (beal_pc_read_pack u v lab A Rm)`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_INTERP_PACK);;

(* b i j a body on the carrier of A i j for the laboratory lab i j *)
let BEAL_PC_READ_REALIZES_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) A (R:I->beal_probe_j) b.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_read (v,lab i) (A i) (R i)) /\
        (!i j. beal_cone_body (lab i j) (beal_cone_env_carrier (A i j))
                              (b i j)) /\
        eventually (\i. beal_pc_read_realizes (v,lab i) (A i) (R i) (b i)) u
        ==> beal_pc_read_realizes (beal_pc_series_pack u v lab)
              (\z. A (FST z) (SND z)) (beal_pc_read_pack u v lab A R)
              (\z. b (FST z) (SND z))`,
  BEAL_PC_PK_CITE_TAC BEAL_PCI_READ_REALIZES_PACK);;

type_invention_error := false;;
