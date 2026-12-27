(* ========================================================================= *)
(* The probe calculus: packing a family of probes of the series L i into a   *)
(* probe of the packed series; the laws by which packing commutes with       *)
(* operations on probes.                                                     *)
(*                                                                           *)
(*   beal_pci_probe_pack u v L si X P    the pack of the family P of probes  *)
(*                                                                           *)
(* The 15 theorems: BEAL_PCI_PROBE_DEFECT_PACK_RAW, _MK_PACK, _DEFECT_PACK,  *)
(* _PACK_TAP_SEQ, _PACK_TAP, _LEN_PACK, _PACK_SHIFT_SEQ, _PACK_ASK,          *)
(* _PACK_PULL, _PACK_TRANSFER, _PACK_RES, _PACK_SUP, _PACK_INF, _PACK_FOCUS, *)
(* _PACK_MONO.                                                               *)
(*                                                                           *)
(* BEAL_PCI_PROBE_PACK is the typing (the pack of probes of the series       *)
(* (v,lab i) is a probe of the packed series), from BEAL_PCI_PROBE_MK,       *)
(* BEAL_PCI_PROBE_REP and BEAL_PCI_RAW_PACK. It holds without the            *)
(* hypotheses on u and on the series.                                        *)
(*                                                                           *)
(* Encoding: the general rules are in the header of                          *)
(* Beal/beal_probe_calculus_raw_probes.ml; the packed series as in           *)
(* Beal/beal_probe_calculus_read_pack.ml (nets u:(I)net, v:(J)net,           *)
(* laboratories lab:I->J->beal_pm, the series L i is (v,lab i), the packed   *)
(* series is beal_asym_tensor u v with \z. lab (FST z) (SND z); curried      *)
(* families X:I->J->(idx)group, a:I->J->real^2, f:I->J->idx->idx,            *)
(* b:I->J->beal_body and their uncurried forms \z. X (FST z) (SND z) on the  *)
(* packed side; P:I->beal_probe_j with !i. beal_pci_probe v (lab i) si (X i) *)
(* (P i); asymptotic values d:I->J->real packed by beal_asym_pack and        *)
(* compared along beal_asym_tensor u v). The public laws of                  *)
(* Beal/beal_probe_calculus_pack.ml on probes are proved from the            *)
(* statements here, most of them by unfolding the public definitions.        *)
(* - sup, inf, defect and the order are the INTERNAL beal_pci_probe_sup,     *)
(*   beal_pci_probe_inf, beal_pci_probe_defect, beal_pci_probe_le, at the    *)
(*   series (v,lab i) on the left sides and at the packed series on the      *)
(*   right sides (bridges: BEAL_PCI_PROBE_SUP_PRED,                          *)
(*   BEAL_PCI_PROBE_INF_PRED).                                               *)
(* - The raw probes of BEAL_PCI_PROBE_DEFECT_PACK_RAW and                    *)
(*   BEAL_PCI_PROBE_MK_PACK are p, q:I->beal_pci_raw_j with                  *)
(*   !i. beal_pci_raw v (lab i) (X i) (p i).                                 *)
(* - BEAL_PCI_PROBE_PACK_PULL, _PACK_TRANSFER: P i is a probe on X i and     *)
(*   f i j is a homomorphism from Y i j to X i j, so the terms are           *)
(*   beal_pci_probe_pull v (lab i) si (Y i) (X i) (P i) a (f i) (the result  *)
(*   on Y i) and beal_pci_probe_transfer v (lab i) si (Y i) (X i) (P i)      *)
(*   (f i) (R i) (R i on Y i, the result on X i): the carriers stand in the  *)
(*   order (source of f, target of f) of the constants.                      *)
(*   BEAL_PCI_PROBE_PACK_ASK has f i j from X i j to Y i j and both probes   *)
(*   of every ask at the sector si.                                          *)
(* - BEAL_PCI_PROBE_PACK_TAP_SEQ, _PACK_TAP have no probe variable: the      *)
(*   families are typed by !i. beal_pc_groups (X i).                         *)
(* - BEAL_PCI_PROBE_PACK_RES, _PACK_FOCUS have the hypotheses on the sectors *)
(*   (sj <= si, si <= sj, with beal_cone_sector_le); in _PACK_FOCUS the      *)
(*   probes P i are on si and are focused to sj.                             *)
(* - BEAL_PCI_PROBE_PACK_TAP, _PACK_PULL, _PACK_SUP, _PACK_INF are derived   *)
(*   from _PACK_TAP_SEQ, _PACK_ASK, _PACK_TRANSFER.                          *)
(*                                                                           *)
(* Proofs.                                                                   *)
(* - BEAL_PCI_PROBE_PACK_TAP_SEQ, _PACK_SHIFT_SEQ, _PACK_ASK,                *)
(*   _PACK_TRANSFER, _PACK_RES need that beal_pci_raw_pack commutes with the *)
(*   raw constructors as an EQUATION of triples:                             *)
(*   BEAL_PCI_PROBE_PACK_RAW_TAP, _RAW_SHIFT, _RAW_ASK, _RAW_TR below, each  *)
(*   by unfolding (every raw constructor is defined index by index). Each of *)
(*   the five laws is then BEAL_PCI_PROBE_MK_PACK backwards, the raw         *)
(*   equation and the mk law of the operation at the packed series.          *)
(* - BEAL_PCI_PROBE_DEFECT_PACK_RAW: BEAL_PCI_PROBE_DEFECT_EQ_MK at the      *)
(*   packed series and at every series (v,lab i); the two pointwise          *)
(*   representatives are the same function of the pair of indices after      *)
(*   unfolding; BEAL_ASYM_PACK_CONGR.                                        *)
(* - BEAL_PCI_PROBE_MK_PACK and BEAL_PCI_PROBE_PACK_MONO both come from      *)
(*   BEAL_PCI_PROBE_PACK_MK_MONO (the order of packs of raw probes from the  *)
(*   order of the members eventually along u:                                *)
(*   BEAL_PCI_PROBE_DEFECT_EQ_ZERO, BEAL_PCI_PROBE_DEFECT_PACK_RAW,          *)
(*   BEAL_ASYM_PACK_CONGR).                                                  *)
(* - BEAL_PCI_PROBE_LEN_PACK: one call of the arithmetic tactic on           *)
(*   BEAL_PCI_PROBE_DEFECT_SUB_DEFECT, BEAL_PCI_PROBE_LEN_TAP_ZERO,          *)
(*   BEAL_PCI_PROBE_DEFECT_PACK (twice) and BEAL_PCI_PROBE_PACK_TAP.         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_focus.ml. Used for the public      *)
(* laws of Beal/beal_probe_calculus_pack.ml.                                 *)
(* Lemmas (8):                                                               *)
(*   BEAL_PCI_PROBE_PACK_SERIES     the packed series is a series            *)
(*   BEAL_PCI_PROBE_PACK_GROUPS     the packed family of groups              *)
(*   BEAL_PCI_PROBE_PACK_REP        the pack of the representatives of a     *)
(*                                  family of probes is a raw probe          *)
(*   BEAL_PCI_PROBE_PACK_MK_MONO    the order of mk of packed raw probes     *)
(*   BEAL_PCI_PROBE_PACK_RAW_TAP, _RAW_SHIFT, _RAW_ASK, _RAW_TR              *)
(*                                  beal_pci_raw_pack commutes with the      *)
(*                                  constructors                             *)
(* and the OCaml helpers beal_pci_probe_pack_raw_defs and                    *)
(* beal_pci_probe_pack_asym_tac (the pattern of                              *)
(* Beal/beal_probe_calculus_read_product.ml). Arithmetic priority: real.     *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 34 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_focus.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A family of probes of the series L i packed into one probe of the packed  *)
(* series.                                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_pack = new_definition
 `beal_pci_probe_pack (u:(I)net) (v:(J)net) (L:I->J->beal_pm)
                     (si:beal_sector) (X:I->J->(idx)group)
                     (P:I->beal_probe_j) =
    beal_pci_probe_mk (beal_asym_tensor u v) (\z. L (FST z) (SND z)) si
      (\z. X (FST z) (SND z))
      (beal_pci_raw_pack (\i. beal_pci_probe_rep v (L i) si (X i) (P i)))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of beal_pci_probe_pack, from the typing of beal_pci_probe_mk,  *)
(* beal_pci_probe_rep and beal_pci_raw_pack.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j).
        (!i. beal_pci_probe v (lab i) si (X i) (P i))
        ==> beal_pci_probe (beal_asym_tensor u v) (\z. lab (FST z) (SND z)) si
              (\z. X (FST z) (SND z)) (beal_pci_probe_pack u v lab si X P)`,
  ASM_SIMP_TAC[beal_pci_probe_pack; BEAL_PCI_PROBE_MK; BEAL_PCI_RAW_PACK;
    BEAL_PCI_PROBE_REP]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas. The packed series is a series, the packed family of groups is a   *)
(* family of groups, the pack of the representatives of a family of probes   *)
(* is a raw probe of the packed series.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_PACK_SERIES = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i))
        ==> beal_pc_series (beal_asym_tensor u v,(\z. lab (FST z) (SND z)))`,
  REWRITE_TAC[BEAL_PC_SERIES_PAIR; FORALL_AND_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_ASYM_TENSOR_ULTRAFILTER]);;

let BEAL_PCI_PROBE_PACK_GROUPS = prove
 (`!X:I->J->(idx)group.
        (!i. beal_pc_groups (X i))
        ==> beal_pc_groups (\z. X (FST z) (SND z))`,
  SIMP_TAC[beal_pc_groups]);;

let BEAL_PCI_PROBE_PACK_REP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j).
        (!i. beal_pci_probe v (lab i) si (X i) (P i))
        ==> beal_pci_raw (beal_asym_tensor u v) (\z. lab (FST z) (SND z))
              (\z. X (FST z) (SND z))
              (beal_pci_raw_pack
                 (\i. beal_pci_probe_rep v (lab i) si (X i) (P i)))`,
  ASM_SIMP_TAC[BEAL_PCI_RAW_PACK; BEAL_PCI_PROBE_REP]);;

(* ------------------------------------------------------------------------- *)
(* beal_pci_raw_pack commutes with the constructors of raw probes (for       *)
(* BEAL_PCI_PROBE_PACK_TAP_SEQ, _PACK_SHIFT_SEQ, _PACK_ASK,                  *)
(* _PACK_TRANSFER). Each is an equation of triples by unfolding: every       *)
(* constructor is defined index by index.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_pack_raw_defs =
  [beal_pci_raw_pack; beal_pci_raw_grp; beal_pci_raw_env; beal_pci_raw_body;
   beal_pci_raw_car];;

let BEAL_PCI_PROBE_PACK_RAW_TAP = prove
 (`!(lab:I->J->beal_pm) X a.
        beal_pci_raw_pack (\i. beal_pci_raw_tap (lab i) (X i) (a i)) =
        beal_pci_raw_tap (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (\z. a (FST z) (SND z))`,
  REWRITE_TAC(beal_pci_raw_tap::beal_pci_raw_of_body::
              beal_pci_probe_pack_raw_defs));;

let BEAL_PCI_PROBE_PACK_RAW_SHIFT = prove
 (`!(lab:I->J->beal_pm) X (p:I->beal_pci_raw_j) a.
        beal_pci_raw_pack (\i. beal_pci_raw_shift (lab i) (X i) (p i) (a i)) =
        beal_pci_raw_shift (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (beal_pci_raw_pack p)
          (\z. a (FST z) (SND z))`,
  REWRITE_TAC(beal_pci_raw_shift::beal_pci_probe_pack_raw_defs));;

let BEAL_PCI_PROBE_PACK_RAW_ASK = prove
 (`!(lab:I->J->beal_pm) X Y (p:I->beal_pci_raw_j) (q:I->beal_pci_raw_j) f.
        beal_pci_raw_pack
          (\i. beal_pci_raw_ask (lab i) (X i) (Y i) (p i) (q i) (f i)) =
        beal_pci_raw_ask (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (\z. Y (FST z) (SND z))
          (beal_pci_raw_pack p) (beal_pci_raw_pack q)
          (\z. f (FST z) (SND z))`,
  REWRITE_TAC(beal_pci_raw_ask::beal_pci_raw_prod::
              beal_pci_probe_pack_raw_defs));;

let BEAL_PCI_PROBE_PACK_RAW_TR = prove
 (`!(lab:I->J->beal_pm) X Y (p:I->beal_pci_raw_j) si (q:I->beal_pci_raw_j) f.
        beal_pci_raw_pack
          (\i. beal_pci_raw_tr (lab i) (X i) (Y i) (p i) si (q i) (f i)) =
        beal_pci_raw_tr (\z. lab (FST z) (SND z))
          (\z. X (FST z) (SND z)) (\z. Y (FST z) (SND z))
          (beal_pci_raw_pack p) si (beal_pci_raw_pack q)
          (\z. f (FST z) (SND z))`,
  REWRITE_TAC(beal_pci_raw_tr::beal_pci_raw_prod::
              beal_pci_probe_pack_raw_defs));;

(* ------------------------------------------------------------------------- *)
(* Proof tools (OCaml helpers; the pattern of the file                       *)
(* Beal/beal_probe_calculus_read_product.ml): bound variables renamed by the *)
(* height of their abstraction, so that alpha-equivalent terms are identical *)
(* wherever they occur, and the arithmetic tactic of Beal/beal_asymptotic.ml *)
(* on the asymptotic relations among the assumptions after rewriting.        *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_pack_asym_tac (rw:thm list) : tactic =
  BEAL_ASYM_CANON_ARITH_TAC rw [];;

(* ------------------------------------------------------------------------- *)
(* The theorems (P, Q families of probes of the series (v,lab i) on X i; the *)
(* raw probes of BEAL_PCI_PROBE_DEFECT_PACK_RAW and BEAL_PCI_PROBE_MK_PACK   *)
(* are families p, q of raw probes).                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_DEFECT_PACK_RAW = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (p:I->beal_pci_raw_j) (q:I->beal_pci_raw_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_raw v (lab i) (X i) (p i)) /\
        (!i. beal_pci_raw v (lab i) (X i) (q i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_probe_defect (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                 (beal_pci_probe_mk (beal_asym_tensor u v)
                    (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                    (beal_pci_raw_pack p))
                 (beal_pci_probe_mk (beal_asym_tensor u v)
                    (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                    (beal_pci_raw_pack q)))
              (beal_asym_pack
                 (\i. beal_pci_probe_defect v (lab i) si (X i)
                        (beal_pci_probe_mk v (lab i) si (X i) (p i))
                        (beal_pci_probe_mk v (lab i) si (X i) (q i))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pci_raw_defect_at (\z. (lab:I->J->beal_pm)
    (FST z) (SND z)) (\z. X (FST z) (SND z)) si (beal_pci_raw_pack
    (p:I->beal_pci_raw_j)) (beal_pci_raw_pack (q:I->beal_pci_raw_j))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_DEFECT_EQ_MK; BEAL_PCI_RAW_PACK;
      BEAL_PCI_PROBE_PACK_SERIES];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [BEAL_ASYM_EQ_SYM] THEN
  SUBGOAL_THEN
   `beal_pci_raw_defect_at (\z. (lab:I->J->beal_pm) (FST z) (SND z))
      (\z. X (FST z) (SND z)) si
      (beal_pci_raw_pack (p:I->beal_pci_raw_j))
      (beal_pci_raw_pack (q:I->beal_pci_raw_j)) =
    beal_asym_pack
      (\i. beal_pci_raw_defect_at (lab i) (X i) si (p i) (q i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pci_raw_defect_at; beal_asym_pack;
                BEAL_PCI_RAW_PACK_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_PACK_CONGR; ALWAYS_EVENTUALLY;
    BEAL_PCI_PROBE_DEFECT_EQ_MK]);;

(* ------------------------------------------------------------------------- *)
(* Lemma: the order of the packs of two families of raw probes from the      *)
(* order of the members eventually along u (BEAL_PCI_PROBE_DEFECT_EQ_ZERO    *)
(* at the packed series and at every (v,lab i),                              *)
(* BEAL_PCI_PROBE_DEFECT_PACK_RAW, BEAL_ASYM_PACK_CONGR). It gives           *)
(* BEAL_PCI_PROBE_MK_PACK (both directions, with BEAL_PCI_PROBE_MK_REP) and  *)
(* BEAL_PCI_PROBE_PACK_MONO.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_PACK_MK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (p:I->beal_pci_raw_j) (q:I->beal_pci_raw_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_raw v (lab i) (X i) (p i)) /\
        (!i. beal_pci_raw v (lab i) (X i) (q i)) /\
        eventually
          (\i. beal_pci_probe_le (beal_pci_probe_mk v (lab i) si (X i) (p i))
                                 (beal_pci_probe_mk v (lab i) si (X i) (q i)))
          u
        ==> beal_pci_probe_le
              (beal_pci_probe_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                 (beal_pci_raw_pack p))
              (beal_pci_probe_mk (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                 (beal_pci_raw_pack q))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`; `si:beal_sector`;
    `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`;
    `beal_pci_probe_mk (beal_asym_tensor (u:(I)net) (v:(J)net))
       (\z. (lab:I->J->beal_pm) (FST z) (SND z)) si (\z. X (FST z) (SND z))
       (beal_pci_raw_pack (p:I->beal_pci_raw_j))`;
    `beal_pci_probe_mk (beal_asym_tensor (u:(I)net) (v:(J)net))
       (\z. (lab:I->J->beal_pm) (FST z) (SND z)) si (\z. X (FST z) (SND z))
       (beal_pci_raw_pack (q:I->beal_pci_raw_j))`]
   BEAL_PCI_PROBE_DEFECT_EQ_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_MK; BEAL_PCI_RAW_PACK;
      BEAL_PCI_PROBE_PACK_SERIES];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_asym_pack (\i:I. beal_pci_probe_defect
    (v:(J)net) ((lab:I->J->beal_pm) i) si (X i) (beal_pci_probe_mk v (lab i) si
    (X i) ((p:I->beal_pci_raw_j) i)) (beal_pci_probe_mk v (lab i) si (X i)
    ((q:I->beal_pci_raw_j) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_DEFECT_PACK_RAW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z:I#J. &0) = beal_asym_pack (\(i:I) (j:J). &0)`
  SUBST1_TAC THENL [REWRITE_TAC[beal_asym_pack]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_ASYM_PACK_CONGR; EVENTUALLY_MONO;
    BEAL_PCI_PROBE_DEFECT_EQ_ZERO; BEAL_PCI_PROBE_MK]);;

let BEAL_PCI_PROBE_MK_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (p:I->beal_pci_raw_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_raw v (lab i) (X i) (p i))
        ==> beal_pci_probe_mk (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_raw_pack p) =
            beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_mk v (lab i) si (X i) (p i))`,
  REWRITE_TAC[beal_pci_probe_pack] THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK; BEAL_PCI_PROBE_LE_ANTISYM;
    BEAL_PCI_PROBE_PACK_MK_MONO; BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_MK_REP;
    BEAL_PCI_PROBE_LE_REFL; ALWAYS_EVENTUALLY]);;

let BEAL_PCI_PROBE_DEFECT_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (Q i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_probe_defect (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                 (beal_pci_probe_pack u v lab si X P)
                 (beal_pci_probe_pack u v lab si X Q))
              (beal_asym_pack
                 (\i. beal_pci_probe_defect v (lab i) si (X i) (P i) (Q i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_pack] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_probe_rep (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                              ((P:I->beal_probe_j) i)`;
    `\i:I. beal_pci_probe_rep (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                              ((Q:I->beal_probe_j) i)`]
   BEAL_PCI_PROBE_DEFECT_PACK_RAW) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_MK_REP]);;

let BEAL_PCI_PROBE_PACK_TAP_SEQ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_groups (X i))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_tap_seq v (lab i) si (X i) (a i)) =
            beal_pci_probe_tap_seq (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si
              (\z. X (FST z) (SND z)) (\z. a (FST z) (SND z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_tap_seq] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_raw_tap ((lab:I->J->beal_pm) i) (X i)
                            ((a:I->J->real^2) i)`]
   BEAL_PCI_PROBE_MK_PACK) THEN
  ASM_SMT_TAC[BEAL_PCI_RAW_TAP; BEAL_PCI_PROBE_PACK_RAW_TAP]);;

(* From BEAL_PCI_PROBE_PACK_TAP_SEQ *)
let BEAL_PCI_PROBE_PACK_TAP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_groups (X i))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_tap v (lab i) si (X i) a) =
            beal_pci_probe_tap (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z)) a`,
  ASM_SIMP_TAC[beal_pci_probe_tap; BEAL_PCI_PROBE_PACK_TAP_SEQ]);;

let BEAL_PCI_PROBE_LEN_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i))
        ==> beal_asym_eq (beal_asym_tensor u v)
              (beal_pci_probe_len (beal_asym_tensor u v)
                 (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
                 (beal_pci_probe_pack u v lab si X P))
              (beal_asym_pack
                 (\i. beal_pci_probe_len v (lab i) si (X i) (P i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. beal_pc_groups ((X:I->J->(idx)group) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BEAL_PCI_PROBE_GROUPS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_PACK_GROUPS) THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`; `si:beal_sector`;
    `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`;
    `beal_pci_probe_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
                         (P:I->beal_probe_j)`;
    `beal_pci_probe_tap (beal_asym_tensor (u:(I)net) (v:(J)net))
       (\z. (lab:I->J->beal_pm) (FST z) (SND z)) si
       (\z. (X:I->J->(idx)group) (FST z) (SND z)) (vec 0)`]
   BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_PACK;
    BEAL_PCI_PROBE_PACK_SERIES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_asym_tensor (u:(I)net) (v:(J)net)`;
    `\z:I#J. (lab:I->J->beal_pm) (FST z) (SND z)`; `si:beal_sector`;
    `\z:I#J. (X:I->J->(idx)group) (FST z) (SND z)`]
   BEAL_PCI_PROBE_LEN_TAP_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PACK_SERIES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`; `P:I->beal_probe_j`;
    `\i:I. beal_pci_probe_tap (v:(J)net) ((lab:I->J->beal_pm) i) si
                              ((X:I->J->(idx)group) i) (vec 0)`]
   BEAL_PCI_PROBE_DEFECT_PACK) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_PACK_TAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_probe_tap (v:(J)net) ((lab:I->J->beal_pm) i) si
                              ((X:I->J->(idx)group) i) (vec 0)`;
    `P:I->beal_probe_j`]
   BEAL_PCI_PROBE_DEFECT_PACK) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_PACK_TAP] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i:I. beal_asym_eq (v:(J)net)
            (\j. beal_pci_probe_defect v ((lab:I->J->beal_pm) i) si (X i)
                   ((P:I->beal_probe_j) i)
                   (beal_pci_probe_tap v (lab i) si (X i) (vec 0)) j -
                 beal_pci_probe_defect v (lab i) si (X i)
                   (beal_pci_probe_tap v (lab i) si (X i) (vec 0))
                   (P i) j)
            (beal_pci_probe_len v (lab i) si (X i) (P i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN
    MP_TAC(ISPECL
     [`v:(J)net`; `(lab:I->J->beal_pm) i`; `si:beal_sector`;
      `(X:I->J->(idx)group) i`; `(P:I->beal_probe_j) i`;
      `beal_pci_probe_tap (v:(J)net) ((lab:I->J->beal_pm) i) si
                          ((X:I->J->(idx)group) i) (vec 0)`]
     BEAL_PCI_PROBE_DEFECT_SUB_DEFECT) THEN
    MP_TAC(ISPECL
     [`v:(J)net`; `(lab:I->J->beal_pm) i`; `si:beal_sector`;
      `(X:I->J->(idx)group) i`] BEAL_PCI_PROBE_LEN_TAP_ZERO) THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP] THEN
    REPEAT DISCH_TAC THEN
    beal_pci_probe_pack_asym_tac [];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`;
    `\(i:I) (j:J).
        beal_pci_probe_defect v ((lab:I->J->beal_pm) i) si (X i)
          ((P:I->beal_probe_j) i)
          (beal_pci_probe_tap v (lab i) si (X i) (vec 0)) j -
        beal_pci_probe_defect v (lab i) si (X i)
          (beal_pci_probe_tap v (lab i) si (X i) (vec 0))
          (P i) j`;
    `\i:I. beal_pci_probe_len (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                              ((P:I->beal_probe_j) i)`]
   BEAL_ASYM_PACK_CONGR) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
  beal_pci_probe_pack_asym_tac [beal_asym_pack]);;

let BEAL_PCI_PROBE_PACK_SHIFT_SEQ = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X (P:I->beal_probe_j) a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_shift_seq v (lab i) si (X i) (P i) (a i)) =
            beal_pci_probe_shift_seq (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P)
              (\z. a (FST z) (SND z))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV)
   [beal_pci_probe_shift_seq] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_raw_shift ((lab:I->J->beal_pm) i) (X i)
             (beal_pci_probe_rep (v:(J)net) (lab i) si (X i)
                                 ((P:I->beal_probe_j) i))
             ((a:I->J->real^2) i)`]
   BEAL_PCI_PROBE_MK_PACK) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_SHIFT; BEAL_PCI_PROBE_REP;
    BEAL_PCI_PROBE_PACK_RAW_SHIFT; beal_pci_probe_pack;
    BEAL_PCI_PROBE_MK_SHIFT; BEAL_PCI_PROBE_PACK_SERIES;
    BEAL_PCI_PROBE_PACK_REP]);;

(* The pack of asks (R i a probe on Y i, f i j a homomorphism from X i j to  *)
(* Y i j; both probes of every ask at the sector si)                         *)
let BEAL_PCI_PROBE_PACK_ASK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Y (P:I->beal_probe_j)
    (R:I->beal_probe_j) f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (Y i) (R i)) /\
        (!i j. group_homomorphism (X i j,Y i j) (f i j))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_ask v (lab i) si si (X i) (Y i) (P i) (R i)
                                      (f i)) =
            beal_pci_probe_ask (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si si
              (\z. X (FST z) (SND z)) (\z. Y (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P)
              (beal_pci_probe_pack u v lab si Y R)
              (\z. f (FST z) (SND z))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [beal_pci_probe_ask] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_raw_ask ((lab:I->J->beal_pm) i) (X i) (Y i)
             (beal_pci_probe_rep (v:(J)net) (lab i) si (X i)
                                 ((P:I->beal_probe_j) i))
             (beal_pci_probe_rep v (lab i) si (Y i) ((R:I->beal_probe_j) i))
             ((f:I->J->idx->idx) i)`]
   BEAL_PCI_PROBE_MK_PACK) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_ASK; BEAL_PCI_PROBE_REP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[BEAL_PCI_PROBE_PACK_RAW_ASK; beal_pci_probe_pack] THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_MK_ASK; BEAL_PCI_PROBE_PACK_SERIES;
    BEAL_PCI_PROBE_PACK_REP; BEAL_CONE_SECTOR_LE_REFL]);;

(* The pack of pulls (P i on X i, f i j a homomorphism from Y i j to X i j;  *)
(* the pulled probes are on Y i). From BEAL_PCI_PROBE_PACK_ASK and           *)
(* BEAL_PCI_PROBE_PACK_TAP.                                                  *)
let BEAL_PCI_PROBE_PACK_PULL = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Y (P:I->beal_probe_j)
    a f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pc_groups (Y i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i j. group_homomorphism (Y i j,X i j) (f i j))
        ==> beal_pci_probe_pack u v lab si Y
              (\i. beal_pci_probe_pull v (lab i) si (Y i) (X i) (P i) a
                                       (f i)) =
            beal_pci_probe_pull (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si
              (\z. Y (FST z) (SND z)) (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P) a
              (\z. f (FST z) (SND z))`,
  ASM_SIMP_TAC[beal_pci_probe_pull; BEAL_PCI_PROBE_PACK_ASK;
    BEAL_PCI_PROBE_TAP; BEAL_PCI_PROBE_PACK_TAP]);;

(* The pack of transfers (P i on X i, R i on Y i, f i j a homomorphism from  *)
(* Y i j to X i j; the transferred probes are on X i)                        *)
let BEAL_PCI_PROBE_PACK_TRANSFER = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X Y (P:I->beal_probe_j)
    (R:I->beal_probe_j) f.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (Y i) (R i)) /\
        (!i j. group_homomorphism (Y i j,X i j) (f i j))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_transfer v (lab i) si (Y i) (X i) (P i)
                                           (f i) (R i)) =
            beal_pci_probe_transfer (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si
              (\z. Y (FST z) (SND z)) (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P)
              (\z. f (FST z) (SND z))
              (beal_pci_probe_pack u v lab si Y R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_probe_transfer] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [beal_pci_probe_tr] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_raw_tr ((lab:I->J->beal_pm) i) (Y i) (X i)
             (beal_pci_probe_rep (v:(J)net) (lab i) si (Y i)
                                 ((R:I->beal_probe_j) i)) si
             (beal_pci_probe_rep v (lab i) si (X i) ((P:I->beal_probe_j) i))
             ((f:I->J->idx->idx) i)`]
   BEAL_PCI_PROBE_MK_PACK) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_TR; BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_PACK_RAW_TR;
    beal_pci_probe_pack; BEAL_PCI_PROBE_MK_TR; BEAL_PCI_PROBE_PACK_SERIES;
    BEAL_PCI_PROBE_PACK_REP; BEAL_CONE_SECTOR_LE_REFL]);;

(* The pack of restrictions (P i on the sector si, sj <= si) *)
let BEAL_PCI_PROBE_PACK_RES = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si sj X (P:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        beal_cone_sector_le sj si
        ==> beal_pci_probe_pack u v lab sj X
              (\i. beal_pci_probe_res v (lab i) si (X i) (P i) sj) =
            beal_pci_probe_res (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P) sj`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV) [beal_pci_probe_res] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `sj:beal_sector`;
    `X:I->J->(idx)group`;
    `\i:I. beal_pci_probe_rep (v:(J)net) ((lab:I->J->beal_pm) i) si (X i)
                              ((P:I->beal_probe_j) i)`]
   BEAL_PCI_PROBE_MK_PACK) THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_REP; beal_pci_probe_pack; BEAL_PCI_PROBE_MK_RES;
    BEAL_PCI_PROBE_PACK_REP]);;

(* The pack of sups (the internal sup; from BEAL_PCI_PROBE_PACK_ASK along    *)
(* the identity)                                                             *)
let BEAL_PCI_PROBE_PACK_SUP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (Q i))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_sup v (lab i) si (X i) (P i) (Q i)) =
            beal_pci_probe_sup (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P)
              (beal_pci_probe_pack u v lab si X Q)`,
  ASM_SIMP_TAC[beal_pci_probe_sup; BEAL_PCI_PROBE_PACK_ASK;
    GROUP_HOMOMORPHISM_ID]);;

(* The pack of infs (the internal inf; from BEAL_PCI_PROBE_PACK_TRANSFER     *)
(* along the identity)                                                       *)
let BEAL_PCI_PROBE_PACK_INF = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (Q i))
        ==> beal_pci_probe_pack u v lab si X
              (\i. beal_pci_probe_inf v (lab i) si (X i) (P i) (Q i)) =
            beal_pci_probe_inf (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P)
              (beal_pci_probe_pack u v lab si X Q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_probe_inf; beal_pci_probe_patch] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `v:(J)net`; `lab:I->J->beal_pm`; `si:beal_sector`;
    `X:I->J->(idx)group`; `X:I->J->(idx)group`; `Q:I->beal_probe_j`;
    `P:I->beal_probe_j`; `\(i:I) (j:J) (x:idx). x`]
   BEAL_PCI_PROBE_PACK_TRANSFER) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; beal_pci_probe_transfer]);;

(* The pack of focused probes (P i on si, focused to sj with si <= sj) *)
let BEAL_PCI_PROBE_PACK_FOCUS = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si sj X (P:I->beal_probe_j)
    a.
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        beal_cone_sector_le si sj
        ==> beal_pci_probe_pack u v lab sj X
              (\i. beal_pci_probe_focus v (lab i) si (X i) (P i) sj a) =
            beal_pci_probe_focus (beal_asym_tensor u v)
              (\z. lab (FST z) (SND z)) si (\z. X (FST z) (SND z))
              (beal_pci_probe_pack u v lab si X P) sj a`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PCI_PROBE_EQ_FOCUS THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_PACK; BEAL_PCI_PROBE_FOCUS;
    BEAL_PCI_PROBE_PACK_SERIES] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_PACK_RES; BEAL_PCI_PROBE_FOCUS;
      BEAL_PCI_PROBE_RES_FOCUS; ETA_AX];
    ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_PACK_RES; BEAL_PCI_PROBE_FOCUS;
      BEAL_PCI_PROBE_GROUPS;
      BEAL_PCI_PROBE_RES_FOCUS_APART; BEAL_PCI_PROBE_PACK_TAP]]);;

let BEAL_PCI_PROBE_PACK_MONO = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) si X
    (P:I->beal_probe_j) (Q:I->beal_probe_j).
        lib_ultrafilter u /\ (!i. beal_pc_series (v,lab i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (P i)) /\
        (!i. beal_pci_probe v (lab i) si (X i) (Q i)) /\
        eventually (\i. beal_pci_probe_le (P i) (Q i)) u
        ==> beal_pci_probe_le (beal_pci_probe_pack u v lab si X P)
                              (beal_pci_probe_pack u v lab si X Q)`,
  ASM_SIMP_TAC[beal_pci_probe_pack; BEAL_PCI_PROBE_PACK_MK_MONO;
    BEAL_PCI_PROBE_REP; BEAL_PCI_PROBE_MK_REP]);;

type_invention_error := false;;
