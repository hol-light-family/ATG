(* ========================================================================= *)
(* Probe calculus: the pointwise representative of the defect of raw         *)
(* probes; displacement bounds for shifts.                                   *)
(*                                                                           *)
(*   beal_pci_entry_defect M X si PY PB Pb QY QB Qb                          *)
(*                                     the defect of two entries (an entry   *)
(*                                     is the triple (Y i, B i, b i) of a    *)
(*                                     raw probe at one index, passed as     *)
(*                                     three arguments)                      *)
(*   beal_pci_raw_defect_at L X si P Q   the sequence of the defects of the  *)
(*                                     entries of two raw probes             *)
(*                                                                           *)
(* The theorems:                                                             *)
(*   BEAL_PCI_PROBE_DEFECT_EQ_MK   the pointwise representative of the       *)
(*                                 defect of two raw probes                  *)
(*   _PROBE_DEFECT_SHIFT_DOUBLE    twice the defect of a shift of P against  *)
(*                                 P is at most the defect of the doubled    *)
(*                                 shift against P                           *)
(*   _PROBE_DISPLACEMENT_LE        the defect of a shift of P against P is   *)
(*                                 at most that of the same shift of Q       *)
(*                                 against Q                                 *)
(*   _PROBE_DEFECT_SHIFT_SEQ_EQ    the defect of two shifts of P is the      *)
(*                                 defect of the two taps                    *)
(*   _PROBE_SHIFT_SEQ_MONO         the shift is monotone in the site         *)
(* and the lemma BEAL_PCI_DISPLACEMENT_REP.                                  *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; asymptotic quantities are  *)
(* representatives I->real with beal_asym_eq u, beal_asym_le u) are in the   *)
(* header of Beal/beal_probe_calculus_raw_probes.ml.                         *)
(* - An entry (the data of a raw probe at one index) is no HOL object: the   *)
(*   constants take the three components of each entry as arguments (PY, PB, *)
(*   Pb and QY, QB, Qb).                                                     *)
(* - The asymptotic quantity of beal_pci_raw_defect_at L X si p q is the     *)
(*   sequence itself (raw probes are p, q; probes P, Q).                     *)
(* - The defect is the INTERNAL beal_pci_probe_defect u L si X P Q (defined  *)
(*   with the internal sup); for probes the internal sup is the sup of       *)
(*   predicates (BEAL_PCI_PROBE_SUP_PRED).                                   *)
(* - Sites: sequences a, b, s, v:I->real^2, with v + v written               *)
(*   \i. v i + v i; r in the sector si is r IN beal_cone_sector_set si.      *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pci_raw u L X p    *)
(*   for raw probes; beal_pci_probe u L si X P for probes.                   *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_probe_shift.ml.                          *)
(*                                                                           *)
(* Proofs. BEAL_PCI_PROBE_DEFECT_EQ_MK: after BEAL_PCI_PROBE_DEFECT_MK the   *)
(* two sequences are the SAME HOL term once the carriers of port, attachment *)
(* and seed are rewritten (BEAL_PCI_RAW_PORT, BEAL_PCI_CTX_ATT,              *)
(* BEAL_PCI_RAW_SEED and the clauses): the order of the two raw probes in    *)
(* beal_pci_raw_defect_at is right.                                          *)
(* BEAL_PCI_PROBE_DEFECT_SHIFT_DOUBLE: BEAL_PCI_PROBE_DEFECT_MK three times, *)
(* BEAL_PCI_PROBE_DEFECT_SELF, BEAL_PCI_RAW_SEED_SHIFT,                      *)
(* BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE at the seed and BEAL_PCI_CTX_PRICE_MID at *)
(* the three attachments (BEAL_CONE_BODY_SLIDE_REFL, _SLIDE_ADD,             *)
(* _SLIDE_COMAP, BEAL_PCI_SLIDE_MID_SHIFT), then one call of the arithmetic  *)
(* of asymptotic values (BEAL_ASYM_ARITH_TAC).                               *)
(* BEAL_PCI_PROBE_DISPLACEMENT_LE: BEAL_PCI_RAY_BOUND at the map             *)
(* t |-> defect (shift P (t s)) P - defect (shift Q (t s)) Q and the         *)
(* constant sequence 1; its three hypotheses are the representative (the     *)
(* lemma BEAL_PCI_DISPLACEMENT_REP), the doubling inequality                 *)
(* (BEAL_PCI_PROBE_DEFECT_SHIFT_DOUBLE, _PROBE_DEFECT_TRIANGLE,              *)
(* _PROBE_SHIFT_SEQ_SHIFT_SEQ, _PROBE_DEFECT_SHIFT_SEQ) and the bound        *)
(* defect P Q + defect Q P (BEAL_PCI_PROBE_DEFECT_TRIANGLE twice,            *)
(* _PROBE_DEFECT_SHIFT_SEQ).                                                 *)
(* The other two follow from BEAL_PCI_PROBE_DISPLACEMENT_LE and from         *)
(* BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ, _PROBE_SHIFT_SEQ_TAP_SEQ,             *)
(* _PROBE_DEFECT_EQ_ZERO, _PROBE_TAP_SEQ_MONO.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_shift.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pointwise representative of the defect. An entry is the triple        *)
(* (Y,B,b) at one index; the defect of two entries.                          *)
(* ------------------------------------------------------------------------- *)

let beal_pci_entry_defect = new_definition
 `beal_pci_entry_defect (M:beal_pm) (X:(idx)group) (si:beal_sector)
      (PY:(idx)group) (PB:beal_env) (Pb:beal_body)
      (QY:(idx)group) (QB:beal_env) (Qb:beal_body) =
    beal_cone_body_cost M
      (ixprod (ixprod (group_carrier X) (group_carrier QY)) (group_carrier PY))
      (beal_cone_body_add M
         (ixprod (ixprod (group_carrier X) (group_carrier QY))
                 (group_carrier PY))
         (beal_cone_body_comap M
            (ixprod (group_carrier X) (group_carrier QY))
            (ixprod (ixprod (group_carrier X) (group_carrier QY))
                    (group_carrier PY))
            Qb ixfst)
         (beal_cone_body_comap M
            (ixprod (group_carrier X) (group_carrier PY))
            (ixprod (ixprod (group_carrier X) (group_carrier QY))
                    (group_carrier PY))
            Pb (\z. ixpair (ixfst (ixfst z)) (ixsnd z))))
      (beal_cone_env_prod
         (beal_cone_env_prod (beal_cone_env_atom si (group_carrier X)) QB)
         PB) -
    beal_cone_body_cost M (ixprod (group_carrier X) (group_carrier QY)) Qb
      (beal_cone_env_prod (beal_cone_env_atom si (group_carrier X)) QB) -
    beal_cone_body_cost M (group_carrier PY)
      (beal_cone_body_comap M (ixprod (group_carrier X) (group_carrier PY))
         (group_carrier PY) Pb (\y. ixpair (group_id X) y))
      PB`;;

(* The sequence of the defects of the entries of two raw probes *)
let beal_pci_raw_defect_at = new_definition
 `beal_pci_raw_defect_at (L:I->beal_pm) (X:I->(idx)group) (si:beal_sector)
                        (P:beal_pci_raw) (Q:beal_pci_raw) =
    \i. beal_pci_entry_defect (L i) (X i) si
          (beal_pci_raw_grp P i) (beal_pci_raw_env P i) (beal_pci_raw_body P i)
          (beal_pci_raw_grp Q i) (beal_pci_raw_env Q i) (beal_pci_raw_body Q i)`;;

(* ------------------------------------------------------------------------- *)
(* The theorems (P, Q are probes; the defect is the internal                 *)
(* beal_pci_probe_defect).                                                   *)
(* ------------------------------------------------------------------------- *)

(* The pointwise representative of the defect of two raw probes. From        *)
(* BEAL_PCI_PROBE_DEFECT_MK: the two sequences are the same term.            *)
let BEAL_PCI_PROBE_DEFECT_EQ_MK = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p q.
        beal_pc_series (u,L) /\
        beal_pci_raw u L X p /\ beal_pci_raw u L X q
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_mk u L si X p) (beal_pci_probe_mk u L si X q))
              (beal_pci_raw_defect_at L X si p q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_MK) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pci_ctx_inc; beal_pci_raw_defect_at;
              beal_pci_entry_defect; beal_pci_ctx_price] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `X:I->(idx)group`;
                 `q:beal_pci_raw`; `si:beal_sector`] BEAL_PCI_RAW_PORT) THEN
  ASM_SIMP_TAC[BEAL_PCI_CTX_ATT; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    BEAL_PCI_RAW_SEED; BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_RAW_SEED_CLAUSES;
    BEAL_PCI_RAW_PORT_CLAUSES; BEAL_PCI_RAW_CAR_GRP]);;

(* The representative of the defect of a probe against its shift along the   *)
(* ray t i % s i depends at the index i only on the value t i (the first     *)
(* hypothesis of BEAL_PCI_RAY_BOUND in the proof of                          *)
(* BEAL_PCI_PROBE_DISPLACEMENT_LE)                                           *)
let BEAL_PCI_DISPLACEMENT_REP = prove
 (`!(u:(I)net) (L:I->beal_pm) si X p s (t:I->real).
        beal_pc_series (u,L) /\ beal_pci_raw u L X p
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X
                    (beal_pci_probe_mk u L si X p) (\i. t i % s i))
                 (beal_pci_probe_mk u L si X p))
              (\i. beal_pci_raw_defect_at L X si
                     (beal_pci_raw_shift L X p (\j. t i % s j)) p i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_SHIFT] THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_raw_shift (L:I->beal_pm) X p (\i. t i % s i)`;
                 `p:beal_pci_raw`] BEAL_PCI_PROBE_DEFECT_EQ_MK) THEN
  ASM_SIMP_TAC[BEAL_PCI_RAW_SHIFT; beal_pci_raw_defect_at;
    BEAL_PCI_RAW_SHIFT_CLAUSES]);;

(* The doubling inequality (from BEAL_PCI_PROBE_DEFECT_MK,                   *)
(* BEAL_PCI_PROBE_DEFECT_SELF, BEAL_PCI_RAW_SEED_SHIFT,                      *)
(* BEAL_PCI_CTX_PRICE_MID and BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE)               *)
let BEAL_PCI_PROBE_DEFECT_SHIFT_DOUBLE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P v.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_asym_le u
              (\i. beal_pci_probe_defect u L si X
                     (beal_pci_probe_shift_seq u L si X P v) P i +
                   beal_pci_probe_defect u L si X
                     (beal_pci_probe_shift_seq u L si X P v) P i)
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X P (\i. v i + v i)) P)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM BEAL_PCI_PROBE_MK_SHIFT] THEN
  ABBREV_TAC `ps:beal_pci_raw = beal_pci_raw_shift (L:I->beal_pm) X p v` THEN
  ABBREV_TAC
   `pd:beal_pci_raw =
    beal_pci_raw_shift (L:I->beal_pm) X p (\i. v i + v i)` THEN
  ABBREV_TAC `G:beal_pci_ctx = beal_pci_raw_port (X:I->(idx)group) p si` THEN
  SUBGOAL_THEN
   `beal_pci_raw (u:(I)net) (L:I->beal_pm) X ps /\
    beal_pci_raw u L X pd /\
    beal_pci_raw_env (ps:beal_pci_raw) = beal_pci_raw_env (p:beal_pci_raw) /\
    beal_pci_raw_env (pd:beal_pci_raw) = beal_pci_raw_env p /\
    beal_pci_raw_car (ps:beal_pci_raw) = beal_pci_raw_car (p:beal_pci_raw) /\
    beal_pci_raw_car (pd:beal_pci_raw) = beal_pci_raw_car p /\
    beal_pci_raw_body ps =
    (\i. beal_cone_body_shift (L i)
           (ixprod (group_carrier (X i)) (beal_pci_raw_car p i))
           (beal_pci_raw_body p i) (v i)) /\
    beal_pci_raw_body pd =
    (\i. beal_cone_body_shift (L i)
           (ixprod (group_carrier (X i)) (beal_pci_raw_car p i))
           (beal_pci_raw_body p i) (v i + v i)) /\
    beal_pci_raw_seed L X ps =
    beal_pci_ctx_shift L (beal_pci_raw_seed L X p) v /\
    beal_pci_raw_seed L X pd =
    beal_pci_ctx_shift L (beal_pci_raw_seed L X p) (\i. v i + v i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_SHIFT_CLAUSES; BEAL_PCI_RAW_SHIFT;
     BEAL_PCI_RAW_SEED_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pci_ctx (u:(I)net) (L:I->beal_pm) G /\
    beal_pci_ctx_car (G:beal_pci_ctx) =
    (\i. ixprod (group_carrier ((X:I->(idx)group) i))
                (beal_pci_raw_car (p:beal_pci_raw) i)) /\
    beal_pci_ctx_body (G:beal_pci_ctx) = beal_pci_raw_body (p:beal_pci_raw) /\
    beal_pci_ctx u L (beal_pci_raw_seed L X p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_RAW_PORT; BEAL_PCI_RAW_SEED; BEAL_PCI_RAW_PORT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `beal_pci_ctx_att (L:I->beal_pm) X G p (\i. ixfst)`;
    `beal_pci_ctx_att (L:I->beal_pm) X G pd (\i. ixfst)`;
    `beal_pci_ctx_att (L:I->beal_pm) X G ps (\i. ixfst)`]
   BEAL_PCI_CTX_PRICE_MID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_CTX_ATT_CLAUSES; BEAL_PCI_CTX_ATT;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    BEAL_PCI_FACTS_TAC THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_REFL THEN BEAL_PC_TYPING_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_COMAP THEN CONJ_TAC THENL
     [ALL_TAC; BEAL_PC_TYPING_TAC[]] THEN
    MATCH_MP_TAC BEAL_PCI_SLIDE_MID_SHIFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `beal_pci_raw_seed (L:I->beal_pm) X p`;
    `v:I->real^2`] BEAL_PCI_CTX_PRICE_SHIFT_DOUBLE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_mk (u:(I)net) (L:I->beal_pm) si X p`]
        BEAL_PCI_PROBE_DEFECT_SELF) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `p:beal_pci_raw`; `p:beal_pci_raw`]
        BEAL_PCI_PROBE_DEFECT_MK) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `ps:beal_pci_raw`; `p:beal_pci_raw`]
        BEAL_PCI_PROBE_DEFECT_MK) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`; `pd:beal_pci_raw`; `p:beal_pci_raw`]
        BEAL_PCI_PROBE_DEFECT_MK) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_MK; beal_pci_ctx_inc] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
    DISCH_THEN(fun th4 -> DISCH_THEN(fun th5 -> DISCH_THEN(fun th6 ->
      BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4; th5; th6])))))));;

(* The displacement bound (from BEAL_PCI_RAY_BOUND) *)
let BEAL_PCI_PROBE_DISPLACEMENT_LE = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P Q s.
        beal_pc_series (u,L) /\
        beal_pci_probe u L si X P /\ beal_pci_probe u L si X Q
        ==> beal_asym_le u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X P s) P)
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X Q s) Q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PCI_SERIES_FACTS) THEN
  SUBGOAL_THEN
   `beal_asym_le (u:(I)net)
      (\i. beal_pci_probe_defect u (L:I->beal_pm) si X
             (beal_pci_probe_shift_seq u L si X P s) P i -
           beal_pci_probe_defect u L si X
             (beal_pci_probe_shift_seq u L si X Q s) Q i)
      (\i. beal_pci_probe_defect u L si X P P i -
           beal_pci_probe_defect u L si X Q Q i)`
  MP_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_SELF) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`; `Q:beal_probe`]
          BEAL_PCI_PROBE_DEFECT_SELF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
      BEAL_ASYM_ARITH_TAC[th1; th2; th3])))] THEN
  MP_TAC(ISPECL
   [`u:(I)net`;
    `\(t:I->real) (i:I).
        beal_pci_probe_defect u (L:I->beal_pm) si X
          (beal_pci_probe_shift_seq u L si X P (\i. t i % s i)) P i -
        beal_pci_probe_defect u L si X
          (beal_pci_probe_shift_seq u L si X Q (\i. t i % s i)) Q i`;
    `\i:I. &1`] BEAL_PCI_RAY_BOUND) THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO; ETA_AX; REAL_POS;
               BEAL_PCI_PROBE_SHIFT_SEQ_ZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X Q` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:beal_pci_raw` STRIP_ASSUME_TAC o
      MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
    UNDISCH_TAC `beal_pci_probe (u:(I)net) (L:I->beal_pm) si X P` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:beal_pci_raw` STRIP_ASSUME_TAC o
      MATCH_MP BEAL_PCI_PROBE_MK_SURJECTIVE) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
    EXISTS_TAC
     `\(i:I) (r:real).
         beal_pci_raw_defect_at (L:I->beal_pm) X si
           (beal_pci_raw_shift L X p (\j. r % s j)) p i -
         beal_pci_raw_defect_at L X si
           (beal_pci_raw_shift L X q (\j. r % s j)) q i` THEN
    X_GEN_TAC `t:I->real` THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_PCI_DISPLACEMENT_REP) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`; `q:beal_pci_raw`; `s:I->real^2`;
                   `t:I->real`] BEAL_PCI_DISPLACEMENT_REP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      BEAL_ASYM_ARITH_TAC[th1; th2]));
    X_GEN_TAC `t:I->real` THEN DISCH_TAC THEN
    ABBREV_TAC `v:I->real^2 = \i. (t:I->real) i % (s:I->real^2) i` THEN
    SUBGOAL_THEN
     `(\i. ((t:I->real) i + t i) % (s:I->real^2) i) = (\i. v i + v i)`
    SUBST1_TAC THENL
     [EXPAND_TAC "v" THEN REWRITE_TAC[VECTOR_ADD_RDISTRIB]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_SELF) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`; `Q:beal_probe`]
          BEAL_PCI_PROBE_DEFECT_SELF) THEN
    MP_TAC(SPEC_ALL BEAL_PCI_PROBE_DEFECT_SHIFT_DOUBLE) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X Q
                      (\i. v i + v i)`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X
                      Q v`;
                   `Q:beal_probe`] BEAL_PCI_PROBE_DEFECT_TRIANGLE) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X
                      Q v`;
                   `Q:beal_probe`; `v:I->real^2`]
          BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ) THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ;
                 BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
      DISCH_THEN(fun th4 -> DISCH_THEN(fun th5 ->
        BEAL_ASYM_ARITH_TAC[th1; th2; th3; th4; th5])))));
    EXISTS_TAC
     `\i:I. beal_pci_probe_defect u (L:I->beal_pm) si X P Q i +
            beal_pci_probe_defect u L si X Q P i` THEN
    EXISTS_TAC `\i:I. &0` THEN
    X_GEN_TAC `t:I->real` THEN DISCH_THEN(K ALL_TAC) THEN
    ABBREV_TAC `v:I->real^2 = \i. (t:I->real) i % (s:I->real^2) i` THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X
                      P v`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X
                      Q v`;
                   `P:beal_probe`] BEAL_PCI_PROBE_DEFECT_TRIANGLE) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`;
                   `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X
                      Q v`;
                   `Q:beal_probe`; `P:beal_probe`]
          BEAL_PCI_PROBE_DEFECT_TRIANGLE) THEN
    MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                   `X:I->(idx)group`; `P:beal_probe`; `Q:beal_probe`;
                   `v:I->real^2`] BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ) THEN
    ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
      BEAL_ASYM_ARITH_TAC[th1; th2; th3])))]);;

(* From BEAL_PCI_PROBE_DISPLACEMENT_LE in both directions,                   *)
(* BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ and BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ   *)
let BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ_EQ = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a b.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P
        ==> beal_asym_eq u
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_shift_seq u L si X P a)
                 (beal_pci_probe_shift_seq u L si X P b))
              (beal_pci_probe_defect u L si X
                 (beal_pci_probe_tap_seq u L si X a)
                 (beal_pci_probe_tap_seq u L si X b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PCI_PROBE_GROUPS) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X P b`;
                 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) si X b`;
                 `\i:I. (a:I->real^2) i - b i`]
        BEAL_PCI_PROBE_DISPLACEMENT_LE) THEN
  MP_TAC(ISPECL [`u:(I)net`; `L:I->beal_pm`; `si:beal_sector`;
                 `X:I->(idx)group`;
                 `beal_pci_probe_tap_seq (u:(I)net) (L:I->beal_pm) si X b`;
                 `beal_pci_probe_shift_seq (u:(I)net) (L:I->beal_pm) si X P b`;
                 `\i:I. (a:I->real^2) i - b i`]
        BEAL_PCI_PROBE_DISPLACEMENT_LE) THEN
  ASM_SIMP_TAC[BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_PCI_PROBE_TAP_SEQ;
               BEAL_PCI_PROBE_SHIFT_SEQ_SHIFT_SEQ;
               BEAL_PCI_PROBE_SHIFT_SEQ_TAP_SEQ;
               VECTOR_ARITH `b + (a - b):real^2 = a`; ETA_AX;
               beal_asym_eq]);;

(* From BEAL_PCI_PROBE_DEFECT_EQ_ZERO, BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ_EQ    *)
(* and BEAL_PCI_PROBE_TAP_SEQ_MONO                                           *)
let BEAL_PCI_PROBE_SHIFT_SEQ_MONO = prove
 (`!(u:(I)net) (L:I->beal_pm) si X P a b.
        beal_pc_series (u,L) /\ beal_pci_probe u L si X P /\
        eventually
         (\i. !r. r IN beal_cone_sector_set si
                  ==> beal_cone_temp r (a i) <= beal_cone_temp r (b i)) u
        ==> beal_pci_probe_le (beal_pci_probe_shift_seq u L si X P a)
                              (beal_pci_probe_shift_seq u L si X P b)`,
  ASM_SMT_TAC[BEAL_PCI_PROBE_GROUPS; BEAL_PCI_PROBE_DEFECT_EQ_ZERO;
    BEAL_PCI_PROBE_SHIFT_SEQ; BEAL_ASYM_EQ_TRANS;
    BEAL_PCI_PROBE_DEFECT_SHIFT_SEQ_EQ; BEAL_PCI_PROBE_TAP_SEQ;
    BEAL_PCI_PROBE_TAP_SEQ_MONO]);;

type_invention_error := false;;
