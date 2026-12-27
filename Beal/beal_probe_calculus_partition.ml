(* ========================================================================= *)
(* Splits and partitions of a sector: apartness and splits, bisections,      *)
(* partitions with the two inductions over them, and the additivity of mass, *)
(* width and dot over splits and of mass over partitions.                    *)
(*                                                                           *)
(*   beal_cone_sector_bisect si sj sk    si is split into sj and sk, in      *)
(*                                       either order                        *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - Apartness and splits: BEAL_CONE_SECTOR_APART_MONO, _NOT_APART_SELF,     *)
(*   _APART_NOT_LE, _APART_NE, _SPLIT_MEM, _SPLIT_EQ_SUP, _SPLIT_OF_LEFT,    *)
(*   _SPLIT_OF_RIGHT.                                                        *)
(* - Bisections: BEAL_CONE_SECTOR_SPLIT_BISECT, _BISECT_SYMM,                *)
(*   _BISECT_LEFT_LE, _BISECT_RIGHT_LE, _BISECT_APART, _BISECT_MEM,          *)
(*   _SUBSECTOR_INDUCTION.                                                   *)
(* - Partitions: BEAL_CONE_SECTOR_PARTITION_SINGLETON,                       *)
(*   _PARTITION_EQ_SINGLETON, _BISECT_UNION, _BISECT_INSERT, _BISECT_PAIR,   *)
(*   _PARTITION_SPLIT_OFF, _PARTITION_INDUCTION, _PARTITION_SUM,             *)
(*   _PARTITION_SUM_ASYM.                                                    *)
(* - Additivity: BEAL_CONE_SECTOR_SPLIT_MASS, _SPLIT_WIDTH, _SPLIT_DOT,      *)
(*   _PARTITION_MASS.                                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - In BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION and                             *)
(*   BEAL_CONE_SECTOR_PARTITION_INDUCTION the property P is a predicate on   *)
(*   sectors, resp. on a sector and a set of sectors, and the conclusion is  *)
(*   asked where beal_cone_sector_le sj si, resp.                            *)
(*   beal_cone_sector_partition si p holds.                                  *)
(* - The sum over a partition is stated twice: for real values               *)
(*   (BEAL_CONE_SECTOR_PARTITION_SUM, used for _PARTITION_MASS) and for      *)
(*   asymptotic quantities                                                   *)
(*   (BEAL_CONE_SECTOR_PARTITION_SUM_ASYM, used in                           *)
(*   Beal/beal_probe_calculus_probe_angular.ml), where the values are        *)
(*   representatives I->real and the equality is beal_asym_eq u.             *)
(* - BEAL_CONE_SECTOR_SPLIT_WIDTH: the function f is continuous,             *)
(*   f real_continuous_on (:real).                                           *)
(* - BEAL_CONE_SECTOR_FINITE_GAP (finitely many values above a have a common *)
(*   strict lower bound above a) is a lemma for                              *)
(*   BEAL_CONE_SECTOR_PARTITION_SPLIT_OFF.                                   *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_sector.ml (beal_cone_sector_apart,       *)
(* beal_cone_sector_split, beal_cone_sector_partition);                      *)
(* Beal/beal_cone_geometry.ml (for the four theorems on additivity; the      *)
(* definition does not use it); Beal/beal_asymptotic.ml (for                 *)
(* BEAL_CONE_SECTOR_PARTITION_SUM_ASYM).                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_sector.ml";;
needs "Beal/beal_cone_geometry.ml";;
needs "Beal/beal_asymptotic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_cone_sector_bisect = new_definition
 `beal_cone_sector_bisect (si:beal_sector) (sj:beal_sector)
                          (sk:beal_sector) <=>
    beal_cone_sector_split si sj sk \/ beal_cone_sector_split si sk sj`;;

(* ------------------------------------------------------------------------- *)
(* Apartness and splits.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_APART_MONO = prove
 (`!si sj si' sj'.
        beal_cone_sector_apart si sj /\ beal_cone_sector_le si' si /\
        beal_cone_sector_le sj' sj
        ==> beal_cone_sector_apart si' sj'`,
  REWRITE_TAC[beal_cone_sector_apart; BEAL_CONE_SECTOR_LE_IFF] THEN
  REAL_ARITH_TAC);;

let BEAL_CONE_SECTOR_NOT_APART_SELF = prove
 (`!si. ~beal_cone_sector_apart si si`,
  ASM_SMT_TAC[beal_cone_sector_apart; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_APART_NOT_LE = prove
 (`!si sj. beal_cone_sector_apart si sj ==> ~beal_cone_sector_le si sj`,
  ASM_SMT_TAC[beal_cone_sector_apart; BEAL_CONE_SECTOR_LE_IFF;
    BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_APART_NE = prove
 (`!si sj. beal_cone_sector_apart si sj ==> ~(si = sj)`,
  MESON_TAC[BEAL_CONE_SECTOR_NOT_APART_SELF]);;

let BEAL_CONE_SECTOR_SPLIT_MEM = prove
 (`!si sj sk r.
        beal_cone_sector_split si sj sk
        ==> (r IN beal_cone_sector_set si <=>
             r IN beal_cone_sector_set sj \/ r IN beal_cone_sector_set sk)`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_MEM_IFF;
    BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_SPLIT_EQ_SUP = prove
 (`!si sj sk. beal_cone_sector_split si sj sk
              ==> si = beal_cone_sector_sup sj sk`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_EXT;
    BEAL_CONE_SECTOR_LO_SUP; BEAL_CONE_SECTOR_HI_SUP; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_SPLIT_OF_LEFT = prove
 (`!si sj. beal_cone_sector_lo si = beal_cone_sector_lo sj /\
           beal_cone_sector_hi sj < beal_cone_sector_hi si
           ==> ?sk. beal_cone_sector_split si sj sk`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_MK]);;

let BEAL_CONE_SECTOR_SPLIT_OF_RIGHT = prove
 (`!si sk. beal_cone_sector_lo si < beal_cone_sector_lo sk /\
           beal_cone_sector_hi sk = beal_cone_sector_hi si
           ==> ?sj. beal_cone_sector_split si sj sk`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_MK]);;

(* ------------------------------------------------------------------------- *)
(* Bisections.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_SPLIT_BISECT = prove
 (`!si sj sk. beal_cone_sector_split si sj sk
              ==> beal_cone_sector_bisect si sj sk`,
  SIMP_TAC[beal_cone_sector_bisect]);;

let BEAL_CONE_SECTOR_BISECT_SYMM = prove
 (`!si sj sk. beal_cone_sector_bisect si sj sk
              ==> beal_cone_sector_bisect si sk sj`,
  REWRITE_TAC[beal_cone_sector_bisect] THEN MESON_TAC[]);;

let BEAL_CONE_SECTOR_BISECT_LEFT_LE = prove
 (`!si sj sk. beal_cone_sector_bisect si sj sk ==> beal_cone_sector_le sj si`,
  REWRITE_TAC[beal_cone_sector_bisect] THEN
  MESON_TAC[BEAL_CONE_SECTOR_SPLIT_LEFT_LE; BEAL_CONE_SECTOR_SPLIT_RIGHT_LE]);;

let BEAL_CONE_SECTOR_BISECT_RIGHT_LE = prove
 (`!si sj sk. beal_cone_sector_bisect si sj sk ==> beal_cone_sector_le sk si`,
  REWRITE_TAC[beal_cone_sector_bisect] THEN
  MESON_TAC[BEAL_CONE_SECTOR_SPLIT_LEFT_LE; BEAL_CONE_SECTOR_SPLIT_RIGHT_LE]);;

let BEAL_CONE_SECTOR_BISECT_APART = prove
 (`!si sj sk. beal_cone_sector_bisect si sj sk
              ==> beal_cone_sector_apart sj sk`,
  REWRITE_TAC[beal_cone_sector_bisect] THEN
  MESON_TAC[BEAL_CONE_SECTOR_SPLIT_APART; BEAL_CONE_SECTOR_APART_SYMM]);;

let BEAL_CONE_SECTOR_BISECT_MEM = prove
 (`!si sj sk r.
        beal_cone_sector_bisect si sj sk
        ==> (r IN beal_cone_sector_set si <=>
             r IN beal_cone_sector_set sj \/ r IN beal_cone_sector_set sk)`,
  REWRITE_TAC[beal_cone_sector_bisect] THEN
  MESON_TAC[BEAL_CONE_SECTOR_SPLIT_MEM]);;

(* Induction over the sectors above sj: P is a predicate on sectors, used    *)
(* at the sectors above sj only.                                             *)
let BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION = prove
 (`!sj (P:beal_sector->bool).
        P sj /\
        (!si si' sk.
            beal_cone_sector_bisect si si' sk /\ beal_cone_sector_le sj si' /\
            (!su. beal_cone_sector_le su si /\ beal_cone_sector_apart sj su
                  ==> beal_cone_sector_le su si' \/ beal_cone_sector_le su sk) /\
            P si'
            ==> P si)
        ==> !si. beal_cone_sector_le sj si ==> P si`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  SUBGOAL_THEN
   `!si. beal_cone_sector_le sj si /\
         beal_cone_sector_hi sj = beal_cone_sector_hi si
         ==> (P:beal_sector->bool) si`
   (LABEL_TAC "left") THENL
   [X_GEN_TAC `si:beal_sector` THEN REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `beal_cone_sector_lo si = beal_cone_sector_lo sj` THENL
     [SUBGOAL_THEN `si:beal_sector = sj` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[BEAL_CONE_SECTOR_EXT];
      ALL_TAC] THEN
    MP_TAC(SPECL [`beal_cone_sector_lo si`; `beal_cone_sector_lo sj`]
      BEAL_CONE_SECTOR_MK) THEN
    ASM_SMT_TAC[beal_cone_sector_bisect; beal_cone_sector_split;
      BEAL_CONE_SECTOR_LE_IFF; beal_cone_sector_apart];
    ALL_TAC] THEN
  X_GEN_TAC `si:beal_sector` THEN DISCH_TAC THEN
  ASM_CASES_TAC `beal_cone_sector_hi sj = beal_cone_sector_hi si` THENL
   [REMOVE_THEN "left" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [BEAL_CONE_SECTOR_LE_IFF]) THEN
  MP_TAC(SPEC `sj:beal_sector` BEAL_CONE_SECTOR_LT) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`beal_cone_sector_lo si`; `beal_cone_sector_hi sj`]
    BEAL_CONE_SECTOR_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `si' = beal_cone_sector_mk (beal_cone_sector_lo si)
                                        (beal_cone_sector_hi sj)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`beal_cone_sector_hi sj`; `beal_cone_sector_hi si`]
    BEAL_CONE_SECTOR_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `sk = beal_cone_sector_mk (beal_cone_sector_hi sj)
                                       (beal_cone_sector_hi si)` THEN
  STRIP_TAC THEN REMOVE_THEN "step" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`si':beal_sector`; `sk:beal_sector`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_cone_sector_bisect; beal_cone_sector_split];
    ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF; REAL_LE_REFL];
    X_GEN_TAC `su:beal_sector` THEN
    ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF; beal_cone_sector_apart] THEN
    MP_TAC(SPEC `su:beal_sector` BEAL_CONE_SECTOR_LT) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[BEAL_CONE_SECTOR_LE_IFF; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Partitions.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_PARTITION_SINGLETON = prove
 (`!si. beal_cone_sector_partition si {si}`,
  ASM_SMT_TAC[beal_cone_sector_partition; FINITE_SING;
    BEAL_CONE_SECTOR_LE_REFL]);;

let BEAL_CONE_SECTOR_PARTITION_EQ_SINGLETON = prove
 (`!si p. beal_cone_sector_partition si p /\ si IN p ==> p = {si}`,
  REWRITE_TAC[beal_cone_sector_partition; EXTENSION; IN_SING] THEN
  MESON_TAC[BEAL_CONE_SECTOR_APART_NOT_LE]);;

let BEAL_CONE_SECTOR_BISECT_UNION = prove
 (`!si sj sk p q.
        beal_cone_sector_bisect si sj sk /\
        beal_cone_sector_partition sj p /\ beal_cone_sector_partition sk q
        ==> beal_cone_sector_partition si (p UNION q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_sector_partition; FINITE_UNION; IN_UNION] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_BISECT_LEFT_LE; BEAL_CONE_SECTOR_BISECT_RIGHT_LE;
    BEAL_CONE_SECTOR_LE_TRANS; BEAL_CONE_SECTOR_BISECT_APART;
    BEAL_CONE_SECTOR_APART_MONO; BEAL_CONE_SECTOR_APART_SYMM;
    BEAL_CONE_SECTOR_BISECT_MEM]);;

let BEAL_CONE_SECTOR_BISECT_INSERT = prove
 (`!si sj sk p.
        beal_cone_sector_bisect si sj sk /\ beal_cone_sector_partition sk p
        ==> beal_cone_sector_partition si (sj INSERT p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sj INSERT p = {sj:beal_sector} UNION p` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_BISECT_UNION;
    BEAL_CONE_SECTOR_PARTITION_SINGLETON]);;

let BEAL_CONE_SECTOR_BISECT_PAIR = prove
 (`!si sj sk. beal_cone_sector_bisect si sj sk
              ==> beal_cone_sector_partition si {sj,sk}`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_BISECT_INSERT;
    BEAL_CONE_SECTOR_PARTITION_SINGLETON]);;

(* For BEAL_CONE_SECTOR_PARTITION_SPLIT_OFF: finitely many values above a    *)
(* have a common strict lower bound above a.                                 *)
let BEAL_CONE_SECTOR_FINITE_GAP = prove
 (`!(f:A->real) a s.
        FINITE s
        ==> (!x. x IN s ==> a < f x)
            ==> ?b. a < b /\ !x. x IN s ==> b < f x`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `a + &1` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min b ((a + (f:A->real) x) / &2)` THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_SECTOR_PARTITION_SPLIT_OFF = prove
 (`!si sj sk p.
        beal_cone_sector_partition si p /\ beal_cone_sector_split si sj sk /\
        sj IN p
        ==> beal_cone_sector_partition sk (p DELETE sj)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_sector_partition; beal_cone_sector_split;
              FINITE_DELETE; IN_DELETE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "le")
     (CONJUNCTS_THEN2 (LABEL_TAC "apart") (LABEL_TAC "cover"))))
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!su. su IN p /\ ~(su = sj)
         ==> beal_cone_sector_lo sk <= beal_cone_sector_lo su /\
             beal_cone_sector_hi su <= beal_cone_sector_hi sk`
   (LABEL_TAC "inside") THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_IFF; beal_cone_sector_apart;
     BEAL_CONE_SECTOR_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_SECTOR_LE_IFF];
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `sj:beal_sector` BEAL_CONE_SECTOR_LT) THEN
  MP_TAC(SPEC `sk:beal_sector` BEAL_CONE_SECTOR_LT) THEN
  REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `beal_cone_sector_lo sk < r` THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_MEM_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `r = beal_cone_sector_lo sk` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [NOT_EXISTS_THM] THEN
  DISCH_THEN(LABEL_TAC "none") THEN
  MP_TAC(ISPECL [`beal_cone_sector_lo`; `beal_cone_sector_lo sk`;
                 `p DELETE (sj:beal_sector)`] BEAL_CONE_SECTOR_FINITE_GAP) THEN
  ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE; NOT_IMP] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LT; BEAL_CONE_SECTOR_MEM_IFF]);;

(* Induction by splitting off the leftmost piece: P is a predicate on        *)
(* sectors and sets of sectors.                                              *)
let BEAL_CONE_SECTOR_PARTITION_INDUCTION = prove
 (`!(P:beal_sector->(beal_sector->bool)->bool).
        (!si. P si {si}) /\
        (!si sj sk p.
            beal_cone_sector_split si sj sk /\
            beal_cone_sector_partition sk p /\ ~(sj IN p) /\ P sk p
            ==> P si (sj INSERT p))
        ==> !si p. beal_cone_sector_partition si p ==> P si p`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "step")) THEN
  SUBGOAL_THEN
   `!n:num. !p si. CARD p = n /\ beal_cone_sector_partition si p
                   ==> (P:beal_sector->(beal_sector->bool)->bool) si p`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_cone_sector_partition]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_cone_sector_lo si`) THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_LO_MEM; BEAL_CONE_SECTOR_MEM_IFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `sj:beal_sector` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sj:beal_sector` o
     check (free_in `beal_cone_sector_le` o concl)) THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN STRIP_TAC THEN
  ASM_CASES_TAC `beal_cone_sector_hi sj = beal_cone_sector_hi si` THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_EXT; BEAL_CONE_SECTOR_PARTITION_EQ_SINGLETON];
    ALL_TAC] THEN
  MP_TAC(SPECL [`beal_cone_sector_hi sj`; `beal_cone_sector_hi si`]
    BEAL_CONE_SECTOR_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `sk = beal_cone_sector_mk (beal_cone_sector_hi sj)
                                       (beal_cone_sector_hi si)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `p = (sj:beal_sector) INSERT (p DELETE sj)` SUBST1_TAC THENL
   [UNDISCH_TAC `(sj:beal_sector) IN p` THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_PARTITION_SPLIT_OFF; CARD_DELETE; CARD_EQ_0;
    beal_cone_sector_split]);;

(* The sum over a partition, for real values *)
let BEAL_CONE_SECTOR_PARTITION_SUM = prove
 (`!si p (f:beal_sector->real).
        beal_cone_sector_partition si p /\
        (!si sj sk. beal_cone_sector_split si sj sk ==> f si = f sj + f sk)
        ==> f si = sum p f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN DISCH_TAC THEN
  SPEC_TAC(`p:beal_sector->bool`,`p:beal_sector->bool`) THEN
  SPEC_TAC(`si:beal_sector`,`si:beal_sector`) THEN
  MATCH_MP_TAC BEAL_CONE_SECTOR_PARTITION_INDUCTION THEN
  ASM_SMT_TAC[SUM_SING; beal_cone_sector_partition; SUM_CLAUSES]);;

(* The sum over a partition, for asymptotic quantities: the values are       *)
(* representatives I->real and equality is beal_asym_eq u                    *)
let BEAL_CONE_SECTOR_PARTITION_SUM_ASYM = prove
 (`!(u:(I)net) si p (f:beal_sector->I->real).
        beal_cone_sector_partition si p /\
        (!si sj sk. beal_cone_sector_split si sj sk
                    ==> beal_asym_eq u (f si) (\i. f sj i + f sk i))
        ==> beal_asym_eq u (f si) (\i. sum p (\sj. f sj i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN DISCH_TAC THEN
  SPEC_TAC(`p:beal_sector->bool`,`p:beal_sector->bool`) THEN
  SPEC_TAC(`si:beal_sector`,`si:beal_sector`) THEN
  MATCH_MP_TAC BEAL_CONE_SECTOR_PARTITION_INDUCTION THEN
  REWRITE_TAC[SUM_SING; ETA_AX; BEAL_ASYM_EQ_REFL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_cone_sector_partition]) THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_TRANS THEN
  EXISTS_TAC `\i:I. (f:beal_sector->I->real) sj i + f sk i` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `beal_asym_eq (u:(I)net) ((f:beal_sector->I->real) sk)
                 (\i. sum p (\sj. f sj i))` THEN
  REWRITE_TAC[beal_asym_eq] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`u:(I)net`; `(f:beal_sector->I->real) sk`;
                   `\i:I. sum p (\sj. (f:beal_sector->I->real) sj i)`;
                   `(f:beal_sector->I->real) sj`] BEAL_ASYM_LE_LADD);
    MP_TAC(ISPECL [`u:(I)net`;
                   `\i:I. sum p (\sj. (f:beal_sector->I->real) sj i)`;
                   `(f:beal_sector->I->real) sk`;
                   `(f:beal_sector->I->real) sj`] BEAL_ASYM_LE_LADD)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Mass, width and dot add over splits, mass over partitions.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_SPLIT_MASS = prove
 (`!si sj sk. beal_cone_sector_split si sj sk
              ==> beal_cone_sector_mass si =
                  beal_cone_sector_mass sj + beal_cone_sector_mass sk`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_SPLIT_EQ_SUP; BEAL_CONE_SECTOR_MASS_ADD;
    beal_cone_sector_split]);;

let BEAL_CONE_SECTOR_SPLIT_WIDTH = prove
 (`!si sj sk f.
        beal_cone_sector_split si sj sk /\ f real_continuous_on (:real)
        ==> beal_cone_sector_width si f =
            beal_cone_sector_width sj f + beal_cone_sector_width sk f`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_SPLIT_EQ_SUP; BEAL_CONE_SECTOR_WIDTH_SPLIT;
    beal_cone_sector_split]);;

let BEAL_CONE_SECTOR_SPLIT_DOT = prove
 (`!si sj sk a.
        beal_cone_sector_split si sj sk
        ==> beal_cone_sector_dot si a =
            beal_cone_sector_dot sj a + beal_cone_sector_dot sk a`,
  ASM_SMT_TAC[beal_cone_sector_dot; BEAL_CONE_SECTOR_SPLIT_WIDTH;
    BEAL_CONE_CONTINUOUS_TEMP]);;

let BEAL_CONE_SECTOR_PARTITION_MASS = prove
 (`!si p. beal_cone_sector_partition si p
          ==> beal_cone_sector_mass si = sum p beal_cone_sector_mass`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_PARTITION_SUM; BEAL_CONE_SECTOR_SPLIT_MASS]);;

type_invention_error := false;;
