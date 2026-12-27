(* ========================================================================= *)
(* Angular additivity: lengths and defects over splits, bisections and       *)
(* partitions of a sector; a probe is determined by its restrictions.        *)
(*                                                                           *)
(* This file defines nothing. The theorems: BEAL_PCI_PROBE_SEPARATOR_POINT,  *)
(* _PROBE_SEPARATOR, _PROBE_DEFECT_TWO_STAGE, _PROBE_ADD_DEFECT_LE,          *)
(* _PROBE_LEN_SPLIT, _PROBE_LEN_BISECT, _PROBE_LEN_PARTITION,                *)
(* _PROBE_DEFECT_PARTITION, _PROBE_LE_PARTITION, _PROBE_LE_BISECT,           *)
(* _PROBE_LE_SPLIT, _PROBE_DEFECT_LOCAL, _PROBE_LE_OF_RES, _PROBE_EQ_OF_RES. *)
(*                                                                           *)
(* Proofs. They use the statements of Beal/beal_probe_calculus_probe_tap.ml, *)
(* _probe_shift.ml, _probe_displacement.ml, _probe_restriction.ml,           *)
(* _probe_defect.ml and _partition.ml.                                       *)
(* - BEAL_PCI_PROBE_SEPARATOR_POINT: the site is c times                     *)
(*   (1, -beal_cone_sector_lo sk) with c = max (q - p) 0 / d for a strip of  *)
(*   width d at the lower end of sk. Outside the strip the integrand         *)
(*   vanishes, on it it is at most max (q - p) 0 / 2                         *)
(*   (BEAL_PCI_PROBE_ANGULAR_DENSITY_LE), so the slope integral is bounded   *)
(*   by REAL_INTEGRAL_COMBINE and REAL_INTEGRAL_UBOUND, without a limit. If  *)
(*   the integrand were not integrable the guarded width would be 0.         *)
(* - BEAL_PCI_PROBE_LE_PARTITION: the direction from left to right is        *)
(*   BEAL_PCI_PROBE_RES_MONO.                                                *)
(* - The asymptotic chains (BEAL_PCI_PROBE_SEPARATOR,                        *)
(*   _PROBE_DEFECT_TWO_STAGE, _PROBE_ADD_DEFECT_LE, _PROBE_LEN_SPLIT with    *)
(*   its two lemmas, _PROBE_DEFECT_PARTITION, _PROBE_DEFECT_LOCAL) are the   *)
(*   cited relations and one call of beal_pci_probe_angular_asym_tac each    *)
(*   (canonical bound variables, then BEAL_ASYM_LINARITH_TAC on the          *)
(*   asymptotic relations, the eventual facts, the facts at all indices and  *)
(*   the real inequalities among the assumptions).                           *)
(* Lemmas: BEAL_PCI_PROBE_ANGULAR_DENSITY_LE (the density of the slope       *)
(* measure is at most 1/2), beal_pci_probe_angular_min_lemma,                *)
(* BEAL_PCI_PROBE_ANGULAR_SUP_ABSORB (sup A (sup B C) = sup A B for C below  *)
(* A), BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_MONO and _LEN_SPLIT_TAP (the two     *)
(* steps of the proof of BEAL_PCI_PROBE_LEN_SPLIT).                          *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; asymptotic quantities *)
(* are representatives I->real with beal_asym_eq u, beal_asym_le u) are in   *)
(* the head of Beal/beal_probe_calculus_raw_probes.ml.                       *)
(* - Sectors are si, sj, sk; the order of sectors is                         *)
(*   beal_cone_sector_le sj si; splits, bisections, apartness and partitions *)
(*   are beal_cone_sector_split si sj sk, beal_cone_sector_bisect si sj sk,  *)
(*   beal_cone_sector_apart sj sk, beal_cone_sector_partition si p (p a set  *)
(*   of sectors; FINITE p is a conjunct of the predicate); a point r of sj   *)
(*   is r IN beal_cone_sector_set sj.                                        *)
(* - The restriction to sj of a probe P on si is                             *)
(*   beal_pci_probe_res u L si X P sj. The order, the sup and the defect of  *)
(*   probes are the INTERNAL beal_pci_probe_le P Q, beal_pci_probe_sup u L   *)
(*   si X P Q and beal_pci_probe_defect u L si X P Q (defined with the       *)
(*   internal sup). For probes the internal sup is the sup of predicates     *)
(*   (BEAL_PCI_PROBE_SUP_PRED of Beal/beal_probe_calculus_probe_lattice.ml), *)
(*   which is how the public laws of                                         *)
(*   Beal/beal_probe_calculus_reading_laws_b.ml follow.                      *)
(* - len and defect are sequences I->real: equations and inequalities        *)
(*   between them are beal_asym_eq u and beal_asym_le u; sums are taken at   *)
(*   the indices; a constant e is \i. e; the sum over a partition is sum p.  *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_probe u L si X *)
(*   P for every probe.                                                      *)
(* - BEAL_PCI_PROBE_SEPARATOR_POINT is about reals and sectors only; the     *)
(*   width is the guarded integral beal_cone_sector_width (the integrand is  *)
(*   continuous on the sector); M is any real.                               *)
(* - Every statement is an equation or an order between probes or between    *)
(*   asymptotic values of probes: no world, no value.                        *)
(*                                                                           *)
(* The cost laws. No statement of this file mentions them and no proof of    *)
(* the file cites one: the proofs use them through the theorems of           *)
(* Beal/beal_probe_calculus_probe_tap.ml, _probe_shift.ml,                   *)
(* _probe_displacement.ml, _probe_restriction.ml, _probe_defect.ml. The file *)
(* has no needs line for Beal/beal_cone.ml (the cost laws; it is loaded by   *)
(* the files below: Beal/beal_probe_calculus_free_probes.ml).                *)
(* Inputs: Beal/beal_probe_calculus_partition.ml,                            *)
(* Beal/beal_probe_calculus_probe_displacement.ml,                           *)
(* Beal/beal_probe_calculus_probe_restriction.ml.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_probe_calculus_probe_displacement.ml";;
needs "Beal/beal_probe_calculus_probe_restriction.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorems (P, Q are probes on si; the sectors are si, sj, sk).         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas for BEAL_PCI_PROBE_SEPARATOR_POINT: the density of the slope       *)
(* measure is at most 1/2, and the choice of the width of the hot strip.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_PROBE_ANGULAR_DENSITY_LE = prove
 (`!s. beal_cone_slope_density s <= &1 / &2`,
  GEN_TAC THEN REWRITE_TAC[beal_cone_slope_density] THEN
  SUBGOAL_THEN `&1 <= (&1 + s pow 2) * sqrt(&1 + s pow 2)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[REAL_LE_POW_2; SQRT_1;
      SQRT_MONO_LE];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REAL_ARITH_TAC);;

let beal_pci_probe_angular_min_lemma = prove
 (`!a K e. &0 < a /\ &0 < K /\ &0 < e
           ==> &0 < min a (e / K) /\ min a (e / K) <= a /\
               min a (e / K) * K <= e`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LT_DIV]);;

(* About reals and sectors only: a site that is cold on sj and so hot on sk  *)
(* that the width of the excess of q over p + temp, times M, is at most e    *)
let BEAL_PCI_PROBE_SEPARATOR_POINT = prove
 (`!si sj sk (p:real) (q:real) (M:real) (e:real).
        beal_cone_sector_split si sj sk /\ &0 < e
        ==> ?a:real^2.
              (!r. r IN beal_cone_sector_set sj
                   ==> beal_cone_temp r a <= &0) /\
              beal_cone_sector_width sk
                (\r. max (q - (p + beal_cone_temp r a)) (&0)) * M <= e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_sector_split] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)
                             ASSUME_TAC) THEN
  MP_TAC(SPEC `sk:beal_sector` BEAL_CONE_SECTOR_LT) THEN
  ABBREV_TAC `lo = beal_cone_sector_lo sk` THEN
  ABBREV_TAC `hi = beal_cone_sector_hi sk` THEN DISCH_TAC THEN
  ABBREV_TAC `C = max (q - p) (&0)` THEN
  SUBGOAL_THEN `&0 <= C /\ q - p <= C` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abs M + &1) * (C + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`hi - lo:real`; `(abs M + &1) * (C + &1)`; `e:real`]
    beal_pci_probe_angular_min_lemma) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  ABBREV_TAC `d = min (hi - lo) (e / ((abs M + &1) * (C + &1)))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `c = C / d` THEN
  SUBGOAL_THEN `&0 <= c /\ c * d = C` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE;
      REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  EXISTS_TAC `vector[c; --(c * lo)]:real^2` THEN
  REWRITE_TAC[beal_cone_temp; VECTOR_2; BEAL_CONE_SECTOR_MEM_IFF] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH
     `c * r + --(c * lo) <= &0 <=> &0 <= c * (lo - r)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_cone_sector_width; beal_cone_slope_integral;
    beal_cone_slope_integrable; beal_cone_sector_set] THEN
  ABBREV_TAC `gg = \s:real. max (q - (p + c * s + --(c * lo))) (&0) *
                            beal_cone_slope_density s` THEN
  SUBGOAL_THEN
   `(!s. &0 <= gg s) /\ (!s. lo <= s ==> gg s <= C / &2) /\
    (!s. lo + d <= s ==> gg s = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REPEAT CONJ_TAC THEN
    X_GEN_TAC `s:real` THENL
     [ASM_SMT_TAC[REAL_LE_MUL; BEAL_CONE_SLOPE_DENSITY_POS];
      DISCH_TAC THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      SIMP_TAC[BEAL_CONE_SLOPE_DENSITY_POS; REAL_LT_IMP_LE;
               REWRITE_RULE[real_div; REAL_MUL_LID]
                 BEAL_PCI_PROBE_ANGULAR_DENSITY_LE] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= c * (s - lo)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      DISCH_TAC THEN
      SUBGOAL_THEN `c * d <= c * (s - lo)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= C / &2 * d ==> t * M <= e` ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `d * (abs M + &1) * (C + &1)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(C / &2 * d) * abs M` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `t * abs M` THEN
      ASM_SMT_TAC[REAL_LE_RMUL];
      REWRITE_TAC[REAL_ARITH `(C / &2 * d) * m = d * (m * C / &2)`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_LT_IMP_LE]] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:real->real`; `lo:real`; `hi:real`; `lo + d:real`]
    REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_EQ_0; IN_REAL_INTERVAL; REAL_ADD_RID] THEN
  MP_TAC(ISPECL [`gg:real->real`; `lo:real`; `lo + d:real`]
    (INST [`C / &2`,`B:real`] REAL_INTEGRAL_UBOUND)) THEN
  REWRITE_TAC[REAL_ARITH `(lo + d) - lo:real = d`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE; REAL_LE_ADDR] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
  ASM_SMT_TAC[SUBSET_REAL_INTERVAL]);;

(* ------------------------------------------------------------------------- *)
(* OCaml helpers (the pattern of the helpers in                              *)
(* Beal/beal_probe_calculus_read_product.ml, which is not below this file):  *)
(* beal_pci_probe_angular_canon_conv renames every bound variable by the     *)
(* height of its abstraction, so that alpha-equivalent subterms are          *)
(* identical; beal_pci_probe_angular_asym_tac rw ths rewrites the goal and   *)
(* the usable assumptions with rw, makes bound variables canonical and calls *)
(* BEAL_ASYM_LINARITH_TAC with ths and those assumptions: the asymptotic     *)
(* relations, the eventual facts, the facts at all indices (!i. a real       *)
(* relation) and the real inequalities.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_pci_probe_angular_canon_conv : conv = BEAL_ASYM_CANON_CONV;;

let beal_pci_probe_angular_asym_tac (rw:thm list) (ths:thm list) : tactic =
  let conv = REWRITE_CONV rw THENC beal_pci_probe_angular_canon_conv in
  let heads = ["beal_asym_le"; "beal_asym_eq"; "eventually";
               "lib_ultrafilter"; "real_le"; "real_lt"] in
  let headed tm =
    let h = fst(strip_comb tm) in
    is_const h && mem (fst(dest_const h)) heads in
  let real_rel tm =
    headed tm || (is_eq tm && type_of(lhand tm) = `:real`) in
  let keep th =
    let c = concl th in
    headed c || (is_neg c && headed (rand c)) ||
    (is_forall c && real_rel (snd(dest_forall c))) in
  fun (asl,w as gl) ->
    let ths' = ths @ filter keep (map snd asl) in
    (CONV_TAC conv THEN
     BEAL_ASYM_LINARITH_TAC (map (CONV_RULE conv) ths')) gl;;

(* The separator: a translation making a probe lower on sj while nearly      *)
(* dominating any other prescribed probe on sk                               *)
let BEAL_PCI_PROBE_SEPARATOR = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q (e:real).
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_split si sj sk /\ &0 < e
        ==> ?s:I->real^2.
              beal_pci_probe_le
                (beal_pci_probe_shift_seq u L sj X
                   (beal_pci_probe_res u L si X P sj) s)
                (beal_pci_probe_res u L si X P sj) /\
              beal_asym_le u
                (beal_pci_probe_defect u L sk X
                   (beal_pci_probe_res u L si X Q sk)
                   (beal_pci_probe_shift_seq u L sk X
                      (beal_pci_probe_res u L si X P sk) s))
                (\i. e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  ABBREV_TAC
   `PJ = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P sj` THEN
  ABBREV_TAC
   `PK = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P sk` THEN
  ABBREV_TAC
   `QK = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sk` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) sj X PJ /\
    beal_pci_probe (u:(I)net) (L:I->beal_pm) sk X PK /\
    beal_pci_probe (u:(I)net) (L:I->beal_pm) sk X QK`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["PJ"; "PK"; "QK"] THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_RES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `PK:beal_probe`]
    BEAL_PCI_PROBE_EXISTS_TAP_SEQ_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:I->real`) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `QK:beal_probe`]
    BEAL_PCI_PROBE_EXISTS_LE_TAP_SEQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:I->real`) THEN
  MP_TAC(GEN `i:I` (ISPECL
   [`si:beal_sector`; `sj:beal_sector`; `sk:beal_sector`;
    `(p:I->real) i`; `(q:I->real) i`;
    `lib_rlog(&(CARD(group_carrier ((X:I->(idx)group) i))))`; `e:real`]
   BEAL_PCI_PROBE_SEPARATOR_POINT)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:I->real^2` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_SHIFT_SEQ_MONO; BEAL_PCI_PROBE_SHIFT_SEQ_ZERO;
     BEAL_CONE_TEMP_ZERO; ALWAYS_EVENTUALLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `QK:beal_probe`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) sk X PK s`;
                 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) sk X
                    (\i. beal_cone_up (q i))`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) sk X
                    (beal_pci_probe_tap_seq u L sk X (\i. beal_cone_up (p i)))
                    s`]
     BEAL_PCI_PROBE_DEFECT_MONO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_PROBE_TAP_SEQ;
    BEAL_PCI_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF;
    BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `\i:I. beal_cone_up ((q:I->real) i)`;
                 `\i:I. beal_cone_up ((p:I->real) i) + (s:I->real^2) i`]
     BEAL_PCI_PROBE_DEFECT_TAP_SEQ) THEN
  ASM_REWRITE_TAC[BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ADD] THEN DISCH_TAC THEN
  beal_pci_probe_angular_asym_tac [] []);;

(* For BEAL_PCI_PROBE_DEFECT_TWO_STAGE: a probe below A is absorbed in a sup *)
(* with A                                                                    *)
let BEAL_PCI_PROBE_ANGULAR_SUP_ABSORB = prove
 (`!(u:(I)net) (L:I->beal_pm) si X A B C.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X A /\ beal_pci_probe u L si X B /\
        beal_pci_probe u L si X C /\ beal_pci_probe_le C A
        ==> beal_pci_probe_sup u L si X A (beal_pci_probe_sup u L si X B C) =
            beal_pci_probe_sup u L si X A B`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_SUP_PRED; BEAL_PCI_PROBE_SUP; FUN_EQ_THM;
    beal_pci_probe_le]);;

(* Two stages of reading pay the original cost (P <= Q) *)
let BEAL_PCI_PROBE_DEFECT_TWO_STAGE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q s.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X Q P)
              (\i. beal_pci_probe_defect u L si X Q
                     (beal_pci_probe_sup u L si X
                        (beal_pci_probe_shift_seq u L si X P s) P) i +
                   beal_pci_probe_defect u L si X
                     (beal_pci_probe_shift_seq u L si X Q s)
                     (beal_pci_probe_sup u L si X Q
                        (beal_pci_probe_shift_seq u L si X P s)) i)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Ps = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X P s` THEN
  ABBREV_TAC
   `Qs = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X Q s` THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Ps /\
    beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Qs /\
    beal_pci_probe_le Ps Qs`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_SHIFT_SEQ;
     BEAL_PCI_PROBE_SHIFT_SEQ_LE_SHIFT_SEQ_IFF];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DISPLACEMENT_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Q:beal_probe`; `P:beal_probe`;
                 `s:I->real^2`] BEAL_PCI_PROBE_DISPLACEMENT_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Q:beal_probe`; `P:beal_probe`]
    beal_pci_probe_defect_sup_eq_left) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Q:beal_probe`; `Ps:beal_probe`;
                 `P:beal_probe`] BEAL_PCI_PROBE_ANGULAR_SUP_ABSORB) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Qs:beal_probe`; `Q:beal_probe`;
                 `Ps:beal_probe`] BEAL_PCI_PROBE_ANGULAR_SUP_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_pci_probe_defect] THEN
  beal_pci_probe_angular_asym_tac [beal_pci_probe_defect] []);;

(* The separator charges the cost on sj and the cost on sk to successive     *)
(* stages                                                                    *)
let BEAL_PCI_PROBE_ADD_DEFECT_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_pci_probe_le P Q /\ beal_cone_sector_split si sj sk
        ==> beal_asym_le u
              (\i. beal_pci_probe_defect u L sj X
                     (beal_pci_probe_res u L si X Q sj)
                     (beal_pci_probe_res u L si X P sj) i +
                   beal_pci_probe_defect u L sk X
                     (beal_pci_probe_res u L si X Q sk)
                     (beal_pci_probe_res u L si X P sk) i)
              (beal_pci_probe_defect u L si X Q P)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_ASYM_LE_OF_FORALL_LE_ADD_CONST THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_RIGHT_LE) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_SEPARATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:I->real^2` MP_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_TWO_STAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_RES_SHIFT_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sk:beal_sector`; `X:I->(idx)group`; `P:beal_probe`;
                 `s:I->real^2`] BEAL_PCI_PROBE_RES_SHIFT_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sk:beal_sector`; `X:I->(idx)group`; `Q:beal_probe`;
                 `s:I->real^2`] BEAL_PCI_PROBE_RES_SHIFT_SEQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X
      (beal_pci_probe_shift_seq u L si X P s) /\
    beal_pci_probe u L si X (beal_pci_probe_shift_seq u L si X Q s) /\
    beal_pci_probe u L sj X (beal_pci_probe_res u L si X P sj) /\
    beal_pci_probe u L sk X (beal_pci_probe_res u L si X P sk) /\
    beal_pci_probe u L sj X (beal_pci_probe_res u L si X Q sj) /\
    beal_pci_probe u L sk X (beal_pci_probe_res u L si X Q sk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_SHIFT_SEQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_probe (u:(I)net) (L:I->beal_pm) sk X
      (beal_pci_probe_shift_seq u L sk X
         (beal_pci_probe_res u L si X P sk) s) /\
    beal_pci_probe u L sk X
      (beal_pci_probe_shift_seq u L sk X
         (beal_pci_probe_res u L si X Q sk) s) /\
    beal_pci_probe u L sj X
      (beal_pci_probe_shift_seq u L sj X
         (beal_pci_probe_res u L si X P sj) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ]; ALL_TAC] THEN
  ABBREV_TAC
   `Ps = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X P s` THEN
  ABBREV_TAC
   `Qs = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X Q s` THEN
  ABBREV_TAC
   `PJ = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P sj` THEN
  ABBREV_TAC
   `PK = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P sk` THEN
  ABBREV_TAC
   `QJ = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sj` THEN
  ABBREV_TAC
   `QK = beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sk` THEN
  ABBREV_TAC
   `PKs = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) sk X PK s` THEN
  ABBREV_TAC
   `QKs = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) sk X QK s` THEN
  ABBREV_TAC
   `PJs = beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) sj X PJ s` THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) sk X
      (beal_pci_probe_sup u L sk X QK PKs) PKs =
    beal_pci_probe_sup u L sk X QK PKs`
  (LABEL_TAC "idem") THENL
   [ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP_ASSOC; BEAL_PCI_PROBE_SUP_IDEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `X:I->(idx)group`; `Q:beal_probe`;
                 `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X Ps P`]
    BEAL_PCI_PROBE_DEFECT_RES_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sk:beal_sector`; `X:I->(idx)group`; `Qs:beal_probe`;
                 `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X Q Ps`]
    BEAL_PCI_PROBE_DEFECT_RES_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `QK:beal_probe`; `PK:beal_probe`;
                 `s:I->real^2`] BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `QKs:beal_probe`;
                 `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) sk X QK PKs`;
                 `PKs:beal_probe`] BEAL_PCI_PROBE_DEFECT_TRIANGLE) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP; BEAL_PCI_PROBE_RES_SUP;
    beal_pci_probe_defect_sup_eq_right] THEN REPEAT DISCH_TAC THEN
  USE_THEN "idem" (fun th ->
    beal_pci_probe_angular_asym_tac [beal_pci_probe_defect; th] []));;

(* The two steps of the proof of BEAL_PCI_PROBE_LEN_SPLIT: the discrepancy   *)
(* len P - (len of P on sj + len of P on sk) is monotone in P and vanishes   *)
(* on the taps                                                               *)
let BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X A B.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X A /\ beal_pci_probe u L si X B /\
        beal_pci_probe_le A B /\ beal_cone_sector_split si sj sk
        ==> beal_asym_le u
              (\i. beal_pci_probe_len u L si X A i -
                   (beal_pci_probe_len u L sj X
                      (beal_pci_probe_res u L si X A sj) i +
                    beal_pci_probe_len u L sk X
                      (beal_pci_probe_res u L si X A sk) i))
              (\i. beal_pci_probe_len u L si X B i -
                   (beal_pci_probe_len u L sj X
                      (beal_pci_probe_res u L si X B sj) i +
                    beal_pci_probe_len u L sk X
                      (beal_pci_probe_res u L si X B sk) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_RIGHT_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `sk:beal_sector`; `X:I->(idx)group`;
                 `A:beal_probe`; `B:beal_probe`]
    BEAL_PCI_PROBE_ADD_DEFECT_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `B:beal_probe`; `A:beal_probe`]
    BEAL_PCI_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X B sj`;
                 `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X A sj`]
    BEAL_PCI_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X B sk`;
                 `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X A sk`]
    BEAL_PCI_PROBE_DEFECT_OF_GE) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_RES_MONO] THEN
  REPEAT DISCH_TAC THEN beal_pci_probe_angular_asym_tac [] []);;

let BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X a.
        beal_pc_series (u,L) /\ beal_pc_groups X /\
        beal_cone_sector_split si sj sk
        ==> beal_asym_eq u
              (\i. beal_pci_probe_len u L si X
                     (beal_pci_probe_tap_seq u L si X a) i -
                   (beal_pci_probe_len u L sj X
                      (beal_pci_probe_res u L si X
                         (beal_pci_probe_tap_seq u L si X a) sj) i +
                    beal_pci_probe_len u L sk X
                      (beal_pci_probe_res u L si X
                         (beal_pci_probe_tap_seq u L si X a) sk) i))
              (\i. &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_RIGHT_LE) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES_TAP_SEQ] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_LEN_TAP_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sj:beal_sector`;
                 `X:I->(idx)group`; `a:I->real^2`]
    BEAL_PCI_PROBE_LEN_TAP_SEQ) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`;
                 `X:I->(idx)group`; `a:I->real^2`]
    BEAL_PCI_PROBE_LEN_TAP_SEQ) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP BEAL_CONE_SECTOR_SPLIT_DOT th]) THEN
  REPEAT DISCH_TAC THEN beal_pci_probe_angular_asym_tac [] []);;

let BEAL_PCI_PROBE_LEN_SPLIT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_cone_sector_split si sj sk
        ==> beal_asym_eq u (beal_pci_probe_len u L si X P)
              (\i. beal_pci_probe_len u L sj X
                     (beal_pci_probe_res u L si X P sj) i +
                   beal_pci_probe_len u L sk X
                     (beal_pci_probe_res u L si X P sk) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_EXISTS_TAP_SEQ_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t1:I->real`) THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_EXISTS_LE_TAP_SEQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t2:I->real`) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `sk:beal_sector`; `X:I->(idx)group`;
                 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) si X
                    (\i. beal_cone_up (t1 i))`; `P:beal_probe`]
    BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_MONO) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `sk:beal_sector`; `X:I->(idx)group`;
                 `P:beal_probe`;
                 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) si X
                    (\i. beal_cone_up (t2 i))`]
    BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_MONO) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `sk:beal_sector`; `X:I->(idx)group`;
                 `\i:I. beal_cone_up ((t1:I->real) i)`]
    BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_TAP) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `sj:beal_sector`; `sk:beal_sector`; `X:I->(idx)group`;
                 `\i:I. beal_cone_up ((t2:I->real) i)`]
    BEAL_PCI_PROBE_ANGULAR_LEN_SPLIT_TAP) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_TAP_SEQ] THEN
  REPEAT DISCH_TAC THEN beal_pci_probe_angular_asym_tac [] []);;

(* From BEAL_PCI_PROBE_LEN_SPLIT *)
let BEAL_PCI_PROBE_LEN_BISECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_cone_sector_bisect si sj sk
        ==> beal_asym_eq u (beal_pci_probe_len u L si X P)
              (\i. beal_pci_probe_len u L sj X
                     (beal_pci_probe_res u L si X P sj) i +
                   beal_pci_probe_len u L sk X
                     (beal_pci_probe_res u L si X P sk) i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_sector_bisect] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_LEN_SPLIT THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `sk:beal_sector`;
      `sj:beal_sector`; `X:I->(idx)group`; `P:beal_probe`]
     BEAL_PCI_PROBE_LEN_SPLIT) THEN
    ASM_SMT_TAC[FUN_EQ_THM]]);;

(* p is a set of sectors; FINITE p is a conjunct of                          *)
(* beal_cone_sector_partition                                                *)
let BEAL_PCI_PROBE_LEN_PARTITION = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P p.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        beal_cone_sector_partition si p
        ==> beal_asym_eq u (beal_pci_probe_len u L si X P)
              (\i. sum p (\sj. beal_pci_probe_len u L sj X
                                 (beal_pci_probe_res u L si X P sj) i))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `pr:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\i:I. sum p (\sj. beal_pci_probe_len (u:(I)net) (L:I->beal_pm) sj X
                        (beal_pci_probe_res u L si X
                           (beal_pci_probe_mk u L si X pr) sj) i)) =
    (\i. sum p (\sj. beal_pci_probe_len u L sj X
                        (beal_pci_probe_mk u L sj X pr) i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_PCI_PROBE_MK_RES; beal_cone_sector_partition];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `si:beal_sector`; `p:beal_sector->bool`;
    `\sx:beal_sector. beal_pci_probe_len (u:(I)net) (L:I->beal_pm) sx X
                        (beal_pci_probe_mk u L sx X pr)`]
   BEAL_CONE_SECTOR_PARTITION_SUM_ASYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`sx:beal_sector`; `sy:beal_sector`; `sz:beal_sector`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `sx:beal_sector`;
                 `sy:beal_sector`; `sz:beal_sector`; `X:I->(idx)group`;
                 `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) sx X pr`]
    BEAL_PCI_PROBE_LEN_SPLIT) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_MK] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_RIGHT_LE) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_RES]);;

let BEAL_PCI_PROBE_DEFECT_PARTITION = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q p.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_partition si p
        ==> beal_asym_eq u (beal_pci_probe_defect u L si X P Q)
              (\i. sum p (\sj. beal_pci_probe_defect u L sj X
                                 (beal_pci_probe_res u L si X P sj)
                                 (beal_pci_probe_res u L si X Q sj) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\i:I. sum p (\sj. beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) sj X
                        (beal_pci_probe_res u L si X P sj)
                        (beal_pci_probe_res u L si X Q sj) i)) =
    (\i. sum p (\sj. beal_pci_probe_len u L sj X
                       (beal_pci_probe_res u L si X
                          (beal_pci_probe_sup u L si X P Q) sj) i) -
         sum p (\sj. beal_pci_probe_len u L sj X
                       (beal_pci_probe_res u L si X Q sj) i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_cone_sector_partition; SUM_SUB; SUM_EQ;
     beal_pci_probe_defect; BEAL_PCI_PROBE_RES_SUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_sup (u:(I)net) (L:I->beal_pm) si X P Q`;
                 `p:beal_sector->bool`] BEAL_PCI_PROBE_LEN_PARTITION) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `Q:beal_probe`;
                 `p:beal_sector->bool`] BEAL_PCI_PROBE_LEN_PARTITION) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SUP] THEN REPEAT DISCH_TAC THEN
  beal_pci_probe_angular_asym_tac [beal_pci_probe_defect] []);;

let BEAL_PCI_PROBE_LE_PARTITION = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q p.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_partition si p
        ==> (beal_pci_probe_le P Q <=>
             !sj. sj IN p
                  ==> beal_pci_probe_le (beal_pci_probe_res u L si X P sj)
                                        (beal_pci_probe_res u L si X Q sj))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cone_sector_partition]) THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_PROBE_RES_MONO];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_DEFECT_EQ_ZERO] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\i:I. sum p (\sj. beal_pci_probe_defect
    (u:(I)net) (L:I->beal_pm) sj X (beal_pci_probe_res u L si X P sj)
    (beal_pci_probe_res u L si X Q sj) i)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_PROBE_DEFECT_PARTITION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `p:beal_sector->bool`;
    `\sj:beal_sector. beal_pci_probe_defect (u:(I)net) (L:I->beal_pm) sj X
                        (beal_pci_probe_res u L si X P sj)
                        (beal_pci_probe_res u L si X Q sj)`;
    `\(sj:beal_sector) (i:I). &0`] BEAL_ASYM_EQ_SUM) THEN
  ASM_SIMP_TAC[SUM_0; BEAL_PCI_PROBE_DEFECT_EQ_ZERO; BEAL_PCI_PROBE_RES]);;

(* From BEAL_PCI_PROBE_LE_PARTITION at the pair *)
let BEAL_PCI_PROBE_LE_BISECT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_bisect si sj sk
        ==> (beal_pci_probe_le P Q <=>
             beal_pci_probe_le (beal_pci_probe_res u L si X P sj)
                               (beal_pci_probe_res u L si X Q sj) /\
             beal_pci_probe_le (beal_pci_probe_res u L si X P sk)
                               (beal_pci_probe_res u L si X Q sk))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`; `Q:beal_probe`; `{sj:beal_sector,sk}`]
   BEAL_PCI_PROBE_LE_PARTITION) THEN
  ASM_SIMP_TAC[BEAL_CONE_SECTOR_BISECT_PAIR; FORALL_IN_INSERT; NOT_IN_EMPTY]);;

(* From BEAL_PCI_PROBE_LE_BISECT *)
let BEAL_PCI_PROBE_LE_SPLIT = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj sk X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_split si sj sk
        ==> (beal_pci_probe_le P Q <=>
             beal_pci_probe_le (beal_pci_probe_res u L si X P sj)
                               (beal_pci_probe_res u L si X Q sj) /\
             beal_pci_probe_le (beal_pci_probe_res u L si X P sk)
                               (beal_pci_probe_res u L si X Q sk))`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_BISECT; BEAL_CONE_SECTOR_SPLIT_BISECT]);;

(* If P and Q agree outside sj (on the subsectors of si apart from sj the    *)
(* restriction of P is below that of Q), the defect is all in sj             *)
let BEAL_PCI_PROBE_DEFECT_LOCAL = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\
        (!sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
              ==> beal_pci_probe_le (beal_pci_probe_res u L si X P sk)
                                    (beal_pci_probe_res u L si X Q sk))
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X P Q)
              (beal_pci_probe_defect u L sj X
                 (beal_pci_probe_res u L si X P sj)
                 (beal_pci_probe_res u L si X Q sj))`,
  SUBGOAL_THEN
   `!(u:(I)net) (L:I->beal_pm) sj X.
        beal_pc_series (u,L)
        ==> !si. beal_cone_sector_le sj si
                 ==> !P Q. beal_pci_probe u L si X P /\
                           beal_pci_probe u L si X Q /\
                           (!sk. beal_cone_sector_le sk si /\
                                 beal_cone_sector_apart sj sk
                                 ==> beal_pci_probe_le
                                       (beal_pci_probe_res u L si X P sk)
                                       (beal_pci_probe_res u L si X Q sk))
                           ==> beal_asym_eq u
                                 (beal_pci_probe_defect u L si X P Q)
                                 (beal_pci_probe_defect u L sj X
                                    (beal_pci_probe_res u L si X P sj)
                                    (beal_pci_probe_res u L si X Q sj))`
  MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION THEN CONJ_TAC THENL
   [SIMP_TAC[BEAL_PCI_PROBE_RES_SELF; BEAL_ASYM_EQ_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ih")))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_BISECT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_BISECT_RIGHT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_BISECT_APART) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_BISECT_PAIR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_APART_NE) THEN
  SUBGOAL_THEN `beal_cone_sector_apart sj sk /\ beal_cone_sector_le sj si`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_APART_MONO; BEAL_CONE_SECTOR_LE_REFL;
      BEAL_CONE_SECTOR_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`; `X:I->(idx)group`;
    `P:beal_probe`; `Q:beal_probe`; `{si':beal_sector,sk}`]
   BEAL_PCI_PROBE_DEFECT_PARTITION) THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
               NOT_IN_EMPTY; REAL_ADD_RID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `sk:beal_sector`; `X:I->(idx)group`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P sk`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q sk`]
   BEAL_PCI_PROBE_DEFECT_EQ_ZERO) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES] THEN DISCH_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X P si'`;
    `beal_pci_probe_res (u:(I)net) (L:I->beal_pm) si X Q si'`]) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_RES; BEAL_PCI_PROBE_RES_RES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_TRANS];
    DISCH_TAC] THEN
  beal_pci_probe_angular_asym_tac [] []);;

(* Test on a subsector and its exterior. From BEAL_PCI_PROBE_DEFECT_LOCAL    *)
(* and BEAL_PCI_PROBE_DEFECT_EQ_ZERO.                                        *)
let BEAL_PCI_PROBE_LE_OF_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\
        beal_pci_probe_le (beal_pci_probe_res u L si X P sj)
                          (beal_pci_probe_res u L si X Q sj) /\
        (!sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
              ==> beal_pci_probe_le (beal_pci_probe_res u L si X P sk)
                                    (beal_pci_probe_res u L si X Q sk))
        ==> beal_pci_probe_le P Q`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_DEFECT_EQ_ZERO] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pci_probe_defect (u:(I)net) (L:I->beal_pm)
    sj X (beal_pci_probe_res u L si X P sj) (beal_pci_probe_res u L si X Q sj)`
    THEN
  ASM_SMT_TAC[BEAL_PCI_PROBE_DEFECT_LOCAL; BEAL_PCI_PROBE_DEFECT_EQ_ZERO;
    BEAL_PCI_PROBE_RES]);;

(* From BEAL_PCI_PROBE_LE_OF_RES and the antisymmetry of the order           *)
(* (BEAL_PCI_PROBE_LE_ANTISYM)                                               *)
let BEAL_PCI_PROBE_EQ_OF_RES = prove
 (`!(u:(I)net) (L:I->beal_pm) si sj X P Q.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q /\
        beal_cone_sector_le sj si /\
        beal_pci_probe_res u L si X P sj = beal_pci_probe_res u L si X Q sj /\
        (!sk. beal_cone_sector_le sk si /\ beal_cone_sector_apart sj sk
              ==> beal_pci_probe_res u L si X P sk =
                  beal_pci_probe_res u L si X Q sk)
        ==> P = Q`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_LE_ANTISYM; BEAL_PCI_PROBE_LE_OF_RES;
    BEAL_PCI_PROBE_LE_REFL]);;

type_invention_error := false;;
