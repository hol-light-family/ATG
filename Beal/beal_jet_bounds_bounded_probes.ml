(* ========================================================================= *)
(* Bounded probes, FIRST PART: all the definitions, the lattice and the      *)
(* capacity. The second part (pull, ceilings, cooling down to the floor) is  *)
(* Beal/beal_jet_bounds_bounded_probes_b.ml, which needs this file: A FILE   *)
(* THAT USES BOUNDED PROBES NEEDS THE SECOND PART.                           *)
(*                                                                           *)
(* Bounded probes: the probes above the tap at the zero site whose length is *)
(* bounded by a constant. They form a lattice with bot; the length of a      *)
(* bounded probe is a real number, the capacity (normalized by the mass of   *)
(* the sector), and the defect of two bounded probes is a real number.       *)
(*                                                                           *)
(*   beal_pc_b_probe L si X P            P is a bounded probe (a bounded     *)
(*                                       probe IS its probe)                 *)
(*   beal_pc_probe_le P Q, beal_pc_probe_sup P Q, beal_pc_probe_inf X P Q    *)
(*                                       order, sup, inf: THE PUBLIC         *)
(*                                       CONSTANTS of the probe calculus     *)
(*   beal_pc_b_probe_bot L si X          bot, the tap at the zero site       *)
(*   beal_pc_b_probe_fsup L si X d p     the finite sup over d (bot for {})  *)
(*   beal_pc_b_probe_scale u si r        r times the mass of the sector, as  *)
(*                                       an asymptotic quantity              *)
(*   beal_pc_b_probe_cap L si X P        the capacity                        *)
(*   beal_pc_b_probe_defect L si X P Q   the defect                          *)
(*   beal_pc_b_probe_pull L si X Y F' f  the pull (F' on Y, f : X -> Y,      *)
(*                                       result on X)                        *)
(*   beal_pc_b_probe_ceil L si X P t     P has the ceiling t                 *)
(*   beal_pc_b_probe_tap L si G t        the tap at t (G the group of the    *)
(*                                       alphabet; a bounded probe on \i. G) *)
(*   beal_pc_b_probe_cool L si X P t     P cooled by t                       *)
(*                                                                           *)
(* The statements (all BEAL_PC_B_PROBE_...), in the order of the file.       *)
(* The conditions of a bounded probe: _RAW, _FLOOR, _BD, _GROUPS.            *)
(* The lattice: _BOT, _BOT_LE, _LE_BOT, _BOT_SUP, _SUP_BOT, _BD_OF_LE, _INF, *)
(* _LEN_NONNEG, _SUP.                                                        *)
(* The finite sups: _FSUP_EMPTY, _FSUP_INSERT, _LE_FSUP, _FSUP_LE,           *)
(* _FSUP_MONO, _FSUP_AGREE, _FSUP (typing), _RAW_FINSET_SUP, _THROUGH_SUP.   *)
(* The capacity: _SCALE_ADD, _SCALE_SUB, _SCALE_SUM, _SCALE_INJ, _SCALE_LE,  *)
(* _SCALE_CAP, _LEN_RAW, _CAP_BOT, _CAP_MONO, _CAP_NONNEG, _EQ_OF_CAP_LE,    *)
(* _CAP_LE_ZERO, _CAP_EQ_ZERO, _CAP_MODULAR, _CAP_SUP_LE,                    *)
(* _CAP_FINSET_SUP_LE.                                                       *)
(* The defect: _SCALE_DEFECT, _DEFECT_RAW, _DEFECT_OF_GE, _DEFECT_INF,       *)
(* _CAP_SUB_LE_DEFECT, _DEFECT_BOT, _DEFECT_TRIANGLE, _DEFECT_MONO,          *)
(* _DEFECT_SUP_RIGHT, _DEFECT_SUP, _DEFECT_FINSET_SUP.                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - L:beal_series, the sector is si, X:I->(idx)group a family of finite     *)
(*   abelian groups, P, Q, R:beal_probe normalized predicates. A bounded     *)
(*   probe is determined by its probe, so the bounded probes are given by    *)
(*   the PREDICATE beal_pc_b_probe L si X P on the public probes: P is a     *)
(*   probe, the tap at the zero site is below it, its length is bounded by a *)
(*   constant. Equality of bounded probes is equality of probes.             *)
(* - THE LATTICE. The order, sup and inf of bounded probes are those of the  *)
(*   probes: the public constants beal_pc_probe_le, beal_pc_probe_sup,       *)
(*   beal_pc_probe_inf X, with the closure statements BEAL_PC_B_PROBE_SUP,   *)
(*   _INF. So the laws of the lattice are the public laws of the lattice of  *)
(*   probes, which hold for all predicates (order, sup) or for probes (inf). *)
(*   bot is the constant beal_pc_b_probe_bot L si X, the tap at the zero     *)
(*   site (BEAL_PC_B_PROBE_BOT, _BOT_LE, _LE_BOT, _BOT_SUP, _SUP_BOT). The   *)
(*   finite sup is beal_pc_b_probe_fsup L si X d p, the sup of bot and of    *)
(*   the public finite sup beal_pc_probe_fsup d p (so that it is bot at      *)
(*   d = {}), d a set of any type, with FINITE d where it is needed.         *)
(* - Typing hypotheses: beal_pc_series L; beal_pc_b_probe L si X P for       *)
(*   every bounded probe variable (it gives beal_pc_probe L si X P and       *)
(*   beal_pc_groups X); beal_pc_groups X where no bounded probe is given     *)
(*   (bot, the finite sup over a set that may be empty). A hypothesis is     *)
(*   omitted exactly where the statement is proved here without it.          *)
(* - Asymptotic quantities are representatives I->real                       *)
(*   (Beal/beal_asymptotic.ml): their equality and order are                 *)
(*   beal_asym_eq (FST L) and beal_asym_le (FST L), a constant is \i. r,     *)
(*   a < b is ~(beal_asym_le u b a). The capacity and the defect of bounded  *)
(*   probes are REAL NUMBERS: equations and inequalities between them are    *)
(*   those of the reals.                                                     *)
(* - beal_pc_b_probe_scale u si r = \i. beal_cone_sector_mass si * r is      *)
(*   linear in r: BEAL_PC_B_PROBE_SCALE_ADD, _SCALE_SUB, _SCALE_SUM,         *)
(*   equalities of the representatives.                                      *)
(* - BEAL_PC_B_PROBE_RAW_FINSET_SUP, the laws of the finite sup and          *)
(*   BEAL_PC_B_PROBE_CEIL_FINSET_SUP (second part) have no hypothesis        *)
(*   FINITE d: they are proved for every index set.                          *)
(* - BEAL_PC_B_PROBE_THROUGH_SUP is a lemma of lattice theory. Its source    *)
(*   is the lattice of bounded probes (it is used for                        *)
(*   BEAL_PC_B_PROBE_PULL_FINSET_SUP, _COOL_FINSET_SUP, and for              *)
(*   BEAL_PC_B_PROBE_READ_FINSET_SUP of Beal/beal_jet_bounds_tile.ml with    *)
(*   the readings as target) and its target is ANY type with a binary        *)
(*   operation sp, an element bt and a function fs of the index set that     *)
(*   satisfies the clauses of the empty set and of insertion on the subsets  *)
(*   of d: for the bounded probes on Y as target take                        *)
(*   fs = \e. beal_pc_b_probe_fsup L si Y e (\j. f (p j)) with               *)
(*   BEAL_PC_B_PROBE_FSUP_EMPTY, _FSUP_INSERT; for the readings              *)
(*   fs = \e. beal_pc_read_fsup L A e (\j. f (p j)) with                     *)
(*   BEAL_PC_READ_FSUP_CLAUSES.                                              *)
(* - BEAL_PC_B_PROBE_CAP_BOT, _CAP_FINSET_SUP_LE, _DEFECT_FINSET_SUP:        *)
(*   beal_pc_groups X is a hypothesis (bot is a probe only on a family of    *)
(*   finite abelian groups; the finite sup over d = {} is bot).              *)
(* - BEAL_PC_B_PROBE_DEFECT_OF_GE has no typing hypothesis (it holds for     *)
(*   all predicates).                                                        *)
(* - BEAL_PC_B_PROBE_SCALE_INJ: injective is written out, with beal_asym_eq  *)
(*   for the equality of asymptotic quantities.                              *)
(*                                                                           *)
(* Inputs: Beal/beal_jet_bounds_descent.ml (through it                       *)
(* Beal/beal_probe_calculus_definitions.ml, the public constants, and        *)
(* Beal/beal_probe_calculus_reading_laws.ml, the public laws);               *)
(* Beal/beal_cone_geometry.ml (the mass of a sector is positive). No cost    *)
(* law is used directly (no needs line for Beal/beal_cone.ml). Only public   *)
(* constants beal_pc_ of the probe calculus occur. EVERY statement is        *)
(* proved here from the public laws (parts a and b of the reading laws),     *)
(* the laws of Beal/beal_asymptotic.ml with its tactic                       *)
(* BEAL_ASYM_LINARITH_TAC, and BEAL_CONE_SECTOR_MASS_POS.                    *)
(* Used in Beal/beal_jet_bounds_frame.ml and with it the files of the jet    *)
(* bounds; Beal/beal_jets_base.ml, Beal/beal_jets_build_profile.ml,          *)
(* Beal/beal_jets_lower.ml, Beal/beal_jets_main.ml,                          *)
(* Beal/beal_jets_project.ml, Beal/beal_jets_tap.ml.                         *)
(* Arithmetic priority: real. The file has no natural-number binder and no   *)
(* set abstraction.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 72 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_descent.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* THE DEFINITIONS (those of both parts).                                    *)
(* ------------------------------------------------------------------------- *)

(* A bounded probe: a probe above the tap at the zero site whose length is   *)
(* bounded by a constant. The bounded probe IS its probe.                    *)
let beal_pc_b_probe = new_definition
 `beal_pc_b_probe (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                  (P:beal_probe) <=>
    beal_pc_probe L si X P /\
    beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) P /\
    ?r. beal_asym_le (FST L) (beal_pc_probe_len L si X P) (\i. r)`;;

(* bot, the tap at the zero site *)
let beal_pc_b_probe_bot = new_definition
 `beal_pc_b_probe_bot (L:beal_series) (si:beal_sector) (X:I->(idx)group) =
    beal_pc_probe_tap L si X (vec 0)`;;

(* The finite sup of a family p of bounded probes (the sup of the lattice    *)
(* with bot: bot for the empty set); d is a set of any type                  *)
let beal_pc_b_probe_fsup = new_definition
 `beal_pc_b_probe_fsup (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (d:B->bool) (p:B->beal_probe) =
    beal_pc_probe_sup (beal_pc_b_probe_bot L si X) (beal_pc_probe_fsup d p)`;;

(* scale: r times the mass of the sector (a representative) *)
let beal_pc_b_probe_scale = new_definition
 `beal_pc_b_probe_scale (u:(I)net) (si:beal_sector) (r:real) =
    \i:I. beal_cone_sector_mass si * r`;;

(* The capacity of P, a real number *)
let beal_pc_b_probe_cap = new_definition
 `beal_pc_b_probe_cap (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                      (P:beal_probe) =
    beal_asym_st (FST L) (beal_pc_probe_len L si X P) /
    beal_cone_sector_mass si`;;

(* The defect of P and Q, a real number *)
let beal_pc_b_probe_defect = new_definition
 `beal_pc_b_probe_defect (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                         (P:beal_probe) (Q:beal_probe) =
    beal_pc_b_probe_cap L si X (beal_pc_probe_sup P Q) -
    beal_pc_b_probe_cap L si X Q`;;

(* The pull of a bounded probe on Y along homomorphisms f i from X i to      *)
(* Y i, a bounded probe on X; the arguments X Y as in beal_pc_probe_pull     *)
let beal_pc_b_probe_pull = new_definition
 `beal_pc_b_probe_pull (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (Y:I->(idx)group) (P:beal_probe) (f:I->idx->idx) =
    beal_pc_probe_pull L si X Y P (vec 0) f`;;

(* P has the ceiling t *)
let beal_pc_b_probe_ceil = new_definition
 `beal_pc_b_probe_ceil (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (P:beal_probe) (t:real) <=>
    beal_pc_probe_le P (beal_pc_probe_tap L si X (beal_cone_up t))`;;

(* The tap at t as a bounded probe on a constant alphabet; G is the group    *)
(* of the alphabet, the family is \i. G                                      *)
let beal_pc_b_probe_tap = new_definition
 `beal_pc_b_probe_tap (L:beal_series) (si:beal_sector) (G:(idx)group)
                      (t:real) =
    beal_pc_probe_tap L si (\i:I. G) (beal_cone_up (max t (&0)))`;;

(* P cooled by t *)
let beal_pc_b_probe_cool = new_definition
 `beal_pc_b_probe_cool (L:beal_series) (si:beal_sector) (X:I->(idx)group)
                       (P:beal_probe) (t:real) =
    beal_pc_probe_sup
      (beal_pc_probe_shift L si X P (--(beal_cone_up (max t (&0)))))
      (beal_pc_probe_tap L si X (vec 0))`;;

(* ------------------------------------------------------------------------- *)
(* The conditions of a bounded probe.                                        *)
(* ------------------------------------------------------------------------- *)

(* a bounded probe is a probe *)
let BEAL_PC_B_PROBE_RAW = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P ==> beal_pc_probe L si X P`,
  SIMP_TAC[beal_pc_b_probe]);;

(* the tap at the zero site is below it *)
let BEAL_PC_B_PROBE_FLOOR = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> beal_pc_probe_le (beal_pc_probe_tap L si X (vec 0)) P`,
  SIMP_TAC[beal_pc_b_probe]);;

(* its length is bounded by a constant *)
let BEAL_PC_B_PROBE_BD = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> ?r. beal_asym_le (FST L) (beal_pc_probe_len L si X P) (\i. r)`,
  SIMP_TAC[beal_pc_b_probe]);;

(* X is a family of finite abelian groups *)
let BEAL_PC_B_PROBE_GROUPS = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P ==> beal_pc_groups X`,
  SMT_TAC[beal_pc_b_probe; BEAL_PC_PROBE_GROUPS]);;

(* ------------------------------------------------------------------------- *)
(* The lattice.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The order of bounded probes is beal_pc_probe_le; its laws are             *)
(* BEAL_PC_PROBE_LE_REFL, _LE_TRANS, _LE_ANTISYM.                            *)

(* bot is a bounded probe (for a family of finite abelian groups: no probe   *)
(* gives it) ...                                                             *)
let BEAL_PC_B_PROBE_BOT = prove
 (`!(L:beal_series) si X.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_b_probe L si X (beal_pc_b_probe_bot L si X)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_pc_b_probe; beal_pc_b_probe_bot; BEAL_PC_PROBE_LE_REFL;
    BEAL_PC_PROBE_TAP] THEN EXISTS_TAC `&0` THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LEN_TAP_ZERO; beal_asym_eq]);;

(* ... and it is below every bounded probe *)
let BEAL_PC_B_PROBE_BOT_LE = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> beal_pc_probe_le (beal_pc_b_probe_bot L si X) P`,
  SIMP_TAC[beal_pc_b_probe; beal_pc_b_probe_bot]);;

(* The laws of bot: what is below bot is bot; bot is neutral for sup *)
let BEAL_PC_B_PROBE_LE_BOT = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> (beal_pc_probe_le P (beal_pc_b_probe_bot L si X) <=>
             P = beal_pc_b_probe_bot L si X)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM; BEAL_PC_B_PROBE_BOT_LE]);;

let BEAL_PC_B_PROBE_BOT_SUP = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> beal_pc_probe_sup (beal_pc_b_probe_bot L si X) P = P`,
  SIMP_TAC[BEAL_PC_PROBE_SUP_EQ_RIGHT; BEAL_PC_B_PROBE_BOT_LE]);;

let BEAL_PC_B_PROBE_SUP_BOT = prove
 (`!(L:beal_series) si X P.
        beal_pc_b_probe L si X P
        ==> beal_pc_probe_sup P (beal_pc_b_probe_bot L si X) = P`,
  SIMP_TAC[BEAL_PC_PROBE_SUP_EQ_LEFT; BEAL_PC_B_PROBE_BOT_LE]);;

(* a probe below a bounded probe has bounded length *)
let BEAL_PC_B_PROBE_BD_OF_LE = prove
 (`!(L:beal_series) si X P q.
        beal_pc_series L /\ beal_pc_b_probe L si X P /\
        beal_pc_probe L si X q /\ beal_pc_probe_le q P
        ==> ?r. beal_asym_le (FST L) (beal_pc_probe_len L si X q) (\i. r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_b_probe] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `r:real`) THEN EXISTS_TAC `r:real` THEN
  MATCH_MP_TAC BEAL_ASYM_LE_TRANS THEN
  EXISTS_TAC `beal_pc_probe_len (L:beal_series) si X P` THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LEN_MONO]);;

(* The inf of two bounded probes is a bounded probe; the operation is        *)
(* beal_pc_probe_inf X                                                       *)
let BEAL_PC_B_PROBE_INF = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe L si X (beal_pc_probe_inf X P Q)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_pc_b_probe] THEN ASM_SIMP_TAC[BEAL_PC_PROBE_INF;
    BEAL_PC_B_PROBE_RAW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_INF THEN
    MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_FLOOR; BEAL_PC_PROBE_TAP;
      BEAL_PC_B_PROBE_GROUPS];
    MATCH_MP_TAC BEAL_PC_B_PROBE_BD_OF_LE THEN
    EXISTS_TAC `P:beal_probe` THEN ASM_SIMP_TAC[BEAL_PC_PROBE_INF;
      BEAL_PC_B_PROBE_RAW] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_INF_LE_LEFT THEN
    MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`] THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW]]);;

let BEAL_PC_B_PROBE_LEN_NONNEG = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_asym_le (FST L) (\i. &0) (beal_pc_probe_len L si X P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_LEN_TAP_ZERO) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_tap (L:beal_series) si X (vec 0)`;
                `P:beal_probe`] BEAL_PC_PROBE_LEN_MONO) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_B_PROBE_RAW;
               BEAL_PC_B_PROBE_FLOOR] THEN
  REPEAT DISCH_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_le (FST(L:beal_series))
              (beal_pc_probe_len L si X (beal_pc_probe_tap L si X (vec 0)))
              (beal_pc_probe_len L si X P)`;
    ASSUME `beal_asym_eq (FST(L:beal_series))
              (beal_pc_probe_len L si X (beal_pc_probe_tap L si X (vec 0)))
              (\i. &0)`]);;

(* The sup of two bounded probes is a bounded probe; the operation is        *)
(* beal_pc_probe_sup                                                         *)
let BEAL_PC_B_PROBE_SUP = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe L si X (beal_pc_probe_sup P Q)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [beal_pc_b_probe] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SUP THEN ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW];
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC `P:beal_probe` THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_FLOOR; BEAL_PC_PROBE_LE_SUP_LEFT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_INF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_inf X (P:beal_probe) Q`]
               BEAL_PC_B_PROBE_LEN_NONNEG) THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW] THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_BD) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`] BEAL_PC_B_PROBE_BD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
  REPEAT DISCH_TAC THEN EXISTS_TAC `a + b:real` THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite sups of bounded probes (the finite sup of the lattice with     *)
(* bot). The index set d is a set of any type; the laws of this block hold   *)
(* for EVERY d and need no typing of the probes unless it is stated.         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_B_PROBE_FSUP_EMPTY = prove
 (`!(L:beal_series) si X (p:B->beal_probe).
        beal_pc_b_probe_fsup L si X {} p = beal_pc_b_probe_bot L si X`,
  REWRITE_TAC[beal_pc_b_probe_fsup; beal_pc_probe_fsup; beal_pc_probe_sup;
              NOT_IN_EMPTY; ETA_AX]);;

let BEAL_PC_B_PROBE_FSUP_INSERT = prove
 (`!(L:beal_series) si X (d:B->bool) p j.
        beal_pc_b_probe_fsup L si X (j INSERT d) p =
        beal_pc_probe_sup (p j) (beal_pc_b_probe_fsup L si X d p)`,
  REWRITE_TAC[beal_pc_b_probe_fsup; BEAL_PC_PROBE_FSUP_INSERT; beal_pc_probe_sup;
    FUN_EQ_THM] THEN
  CONV_TAC TAUT);;

let BEAL_PC_B_PROBE_LE_FSUP = prove
 (`!(L:beal_series) si X (d:B->bool) p j.
        j IN d
        ==> beal_pc_probe_le (p j) (beal_pc_b_probe_fsup L si X d p)`,
  ASM_SMT_TAC[beal_pc_b_probe_fsup; beal_pc_probe_sup; beal_pc_probe_fsup;
    beal_pc_probe_le]);;

(* The finite sup is below Q exactly when every member is (the bound Q is a  *)
(* bounded probe: for d = {} the left side says bot <= Q)                    *)
let BEAL_PC_B_PROBE_FSUP_LE = prove
 (`!(L:beal_series) si X (d:B->bool) p Q.
        beal_pc_b_probe L si X Q
        ==> (beal_pc_probe_le (beal_pc_b_probe_fsup L si X d p) Q <=>
             !j. j IN d ==> beal_pc_probe_le (p j) Q)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_BOT_LE; beal_pc_b_probe_fsup; beal_pc_probe_sup;
    beal_pc_probe_fsup; beal_pc_probe_le]);;

let BEAL_PC_B_PROBE_FSUP_MONO = prove
 (`!(L:beal_series) si X (d:B->bool) p q.
        (!j. j IN d ==> beal_pc_probe_le (p j) (q j))
        ==> beal_pc_probe_le (beal_pc_b_probe_fsup L si X d p)
                             (beal_pc_b_probe_fsup L si X d q)`,
  ASM_SMT_TAC[beal_pc_b_probe_fsup; beal_pc_probe_sup; beal_pc_probe_fsup;
    beal_pc_probe_le]);;

(* the finite sup depends on the family on d only *)
let BEAL_PC_B_PROBE_FSUP_AGREE = prove
 (`!(L:beal_series) si X (d:B->bool) p q.
        (!j. j IN d ==> p j = q j)
        ==> beal_pc_b_probe_fsup L si X d p = beal_pc_b_probe_fsup L si X d q`,
  ASM_SIMP_TAC[beal_pc_b_probe_fsup; beal_pc_probe_sup; beal_pc_probe_fsup;
    FUN_EQ_THM]);;

(* The finite sup of bounded probes is a bounded probe (for d = {} it is     *)
(* bot: beal_pc_groups X is a hypothesis)                                    *)
let BEAL_PC_B_PROBE_FSUP = prove
 (`!(L:beal_series) si X (d:B->bool) p.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (p j))
        ==> beal_pc_b_probe L si X (beal_pc_b_probe_fsup L si X d p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:B->bool`,`d:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
    FORALL_IN_INSERT; BEAL_PC_B_PROBE_BOT; BEAL_PC_B_PROBE_SUP]);;

(* Over a nonempty set the finite sup is the public finite sup of probes     *)
let BEAL_PC_B_PROBE_RAW_FINSET_SUP = prove
 (`!(L:beal_series) si X (d:B->bool) p.
        ~(d = {}) /\ (!j. j IN d ==> beal_pc_b_probe L si X (p j))
        ==> beal_pc_b_probe_fsup L si X d p = beal_pc_probe_fsup d p`,
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_BOT_LE; beal_pc_b_probe_fsup; beal_pc_probe_sup;
    beal_pc_probe_fsup; beal_pc_probe_le; FUN_EQ_THM]);;

(* A map that respects the binary sup and bot respects the finite sups. The  *)
(* source is the lattice of bounded probes; the target is given by its       *)
(* binary sup sp, its bot bt and its finite sups fs of the family            *)
(* \j. f (p j) (a function of the index set with the clauses of the empty    *)
(* set and of insertion on the subsets of d).                                *)
let BEAL_PC_B_PROBE_THROUGH_SUP = prove
 (`!(L:beal_series) si X (d:B->bool) p (f:beal_probe->C) sp bt fs.
        beal_pc_series L /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (p j)) /\
        (!P Q. beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
               ==> f (beal_pc_probe_sup P Q) = sp (f P) (f Q)) /\
        f (beal_pc_b_probe_bot L si X) = bt /\
        fs {} = bt /\
        (!j e. j IN d /\ e SUBSET d
               ==> fs (j INSERT e) = sp (f (p j)) (fs e))
        ==> f (beal_pc_b_probe_fsup L si X d p) = fs d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:B->bool.
        FINITE e
        ==> e SUBSET d
            ==> (f:beal_probe->C) (beal_pc_b_probe_fsup L si X e p) = fs e`
  (fun th -> ASM_MESON_TAC[th; SUBSET_REFL]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
    INSERT_SUBSET; BEAL_PC_B_PROBE_FSUP; BEAL_PC_B_PROBE_GROUPS]);;

(* ------------------------------------------------------------------------- *)
(* The capacity and the defect.                                              *)
(* ------------------------------------------------------------------------- *)

(* scale is linear (the operations of asymptotic quantities are taken at     *)
(* the indices)                                                              *)
let BEAL_PC_B_PROBE_SCALE_ADD = prove
 (`!(u:(I)net) si r r'.
        beal_pc_b_probe_scale u si (r + r') =
        \i. beal_pc_b_probe_scale u si r i + beal_pc_b_probe_scale u si r' i`,
  REWRITE_TAC[beal_pc_b_probe_scale; REAL_ADD_LDISTRIB]);;

let BEAL_PC_B_PROBE_SCALE_SUB = prove
 (`!(u:(I)net) si r r'.
        beal_pc_b_probe_scale u si (r - r') =
        \i. beal_pc_b_probe_scale u si r i - beal_pc_b_probe_scale u si r' i`,
  REWRITE_TAC[beal_pc_b_probe_scale; REAL_SUB_LDISTRIB]);;

let BEAL_PC_B_PROBE_SCALE_SUM = prove
 (`!(u:(I)net) si (d:B->bool) c.
        beal_pc_b_probe_scale u si (sum d c) =
        \i. sum d (\j. beal_pc_b_probe_scale u si (c j) i)`,
  REWRITE_TAC[beal_pc_b_probe_scale; SUM_LMUL]);;

(* scale is injective *)
let BEAL_PC_B_PROBE_SCALE_INJ = prove
 (`!(u:(I)net) si r r'.
        lib_ultrafilter u /\
        beal_asym_eq u (beal_pc_b_probe_scale u si r)
                       (beal_pc_b_probe_scale u si r')
        ==> r = r'`,
  REWRITE_TAC[beal_pc_b_probe_scale] THEN
  ASM_SMT_TAC[BEAL_ASYM_CONST_INJ; REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ;
    BEAL_CONE_SECTOR_MASS_POS]);;

let BEAL_PC_B_PROBE_SCALE_LE = prove
 (`!(u:(I)net) si r r'.
        lib_ultrafilter u
        ==> (beal_asym_le u (beal_pc_b_probe_scale u si r)
                            (beal_pc_b_probe_scale u si r') <=>
             r <= r')`,
  SIMP_TAC[beal_pc_b_probe_scale; BEAL_ASYM_CONST_LE; REAL_LE_LMUL_EQ;
           BEAL_CONE_SECTOR_MASS_POS]);;

let BEAL_PC_B_PROBE_SCALE_CAP = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_asym_eq (FST L)
              (beal_pc_b_probe_scale (FST L) si (beal_pc_b_probe_cap L si X P))
              (beal_pc_probe_len L si X P)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[beal_pc_b_probe_scale; beal_pc_b_probe_cap; REAL_DIV_LMUL;
    REAL_LT_IMP_NZ; BEAL_CONE_SECTOR_MASS_POS] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:real` o MATCH_MP BEAL_PC_B_PROBE_BD) THEN
  MATCH_MP_TAC BEAL_ASYM_CONST_ST_OF_NONNEG THEN EXISTS_TAC `b:real` THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_LEN_NONNEG] THEN
  ASM_MESON_TAC[beal_pc_series]);;

let BEAL_PC_B_PROBE_LEN_RAW = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_asym_eq (FST L) (beal_pc_probe_len L si X P)
              (\i. beal_cone_sector_mass si * beal_pc_b_probe_cap L si X P)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_SCALE_CAP; beal_pc_b_probe_scale;
    BEAL_ASYM_EQ_SYM]);;

let BEAL_PC_B_PROBE_CAP_BOT = prove
 (`!(L:beal_series) si X.
        beal_pc_series L /\ beal_pc_groups X
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_bot L si X) = &0`,
  ASM_SMT_TAC[beal_pc_b_probe_cap; beal_pc_b_probe_bot; BEAL_ASYM_ST;
    beal_pc_series; BEAL_PC_PROBE_LEN_TAP_ZERO]);;

let BEAL_PC_B_PROBE_CAP_MONO = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_probe_le P Q
        ==> beal_pc_b_probe_cap L si X P <= beal_pc_b_probe_cap L si X Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_LEN_MONO) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_CAP_NONNEG = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> &0 <= beal_pc_b_probe_cap L si X P`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_GROUPS; BEAL_PC_B_PROBE_CAP_MONO;
    BEAL_PC_B_PROBE_BOT; BEAL_PC_B_PROBE_BOT_LE; BEAL_PC_B_PROBE_CAP_BOT]);;

(* the capacity squeeze *)
let BEAL_PC_B_PROBE_EQ_OF_CAP_LE = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_probe_le P Q /\
        beal_pc_b_probe_cap L si X Q <= beal_pc_b_probe_cap L si X P
        ==> P = Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN_LE THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW] THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(L:beal_series)`; `si:beal_sector`;
    `beal_pc_b_probe_cap (L:beal_series) si X Q`;
    `beal_pc_b_probe_cap (L:beal_series) si X P`]
   BEAL_PC_B_PROBE_SCALE_LE) THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_CAP_LE_ZERO = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> (beal_pc_b_probe_cap L si X P <= &0 <=>
             P = beal_pc_b_probe_bot L si X)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_GROUPS) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
    MAP_EVERY EXISTS_TAC
     [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_BOT; BEAL_PC_B_PROBE_BOT_LE;
                 BEAL_PC_B_PROBE_CAP_BOT];
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_CAP_BOT; REAL_LE_REFL]]);;

let BEAL_PC_B_PROBE_CAP_EQ_ZERO = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> (beal_pc_b_probe_cap L si X P = &0 <=>
             P = beal_pc_b_probe_bot L si X)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_LE_ZERO; BEAL_PC_B_PROBE_CAP_NONNEG]);;

let BEAL_PC_B_PROBE_CAP_MODULAR = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_cap L si X (beal_pc_probe_sup P Q) +
            beal_pc_b_probe_cap L si X (beal_pc_probe_inf X P Q) =
            beal_pc_b_probe_cap L si X P + beal_pc_b_probe_cap L si X Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_SCALE_INJ THEN
  MAP_EVERY EXISTS_TAC [`FST(L:beal_series)`; `si:beal_sector`] THEN
  ASM_REWRITE_TAC[BEAL_PC_B_PROBE_SCALE_ADD] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_LEN_SUP_ADD_LEN_INF) THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_sup (P:beal_probe) Q`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_inf X (P:beal_probe) Q`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_SUP;
               BEAL_PC_B_PROBE_INF] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_CAP_SUP_LE = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_cap L si X (beal_pc_probe_sup P Q) <=
            beal_pc_b_probe_cap L si X P + beal_pc_b_probe_cap L si X Q`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_MODULAR; BEAL_PC_B_PROBE_CAP_NONNEG;
    BEAL_PC_B_PROBE_INF]);;

(* The capacity of a finite sup (for d = {} it says cap bot <= 0:            *)
(* beal_pc_groups X is a hypothesis)                                         *)
let BEAL_PC_B_PROBE_CAP_FINSET_SUP_LE = prove
 (`!(L:beal_series) si X (d:B->bool) p.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (p j))
        ==> beal_pc_b_probe_cap L si X (beal_pc_b_probe_fsup L si X d p) <=
            sum d (\j. beal_pc_b_probe_cap L si X (p j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:B->bool`,`d:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
           SUM_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_BOT; BEAL_PC_B_PROBE_CAP_SUP_LE;
    BEAL_PC_B_PROBE_FSUP]);;

let BEAL_PC_B_PROBE_SCALE_DEFECT = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_asym_eq (FST L)
              (beal_pc_b_probe_scale (FST L) si
                 (beal_pc_b_probe_defect L si X P Q))
              (beal_pc_probe_defect L si X P Q)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_b_probe_defect; BEAL_PC_B_PROBE_SCALE_SUB;
              beal_pc_probe_defect] THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`] BEAL_PC_B_PROBE_SCALE_CAP) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_sup (P:beal_probe) Q`]
               BEAL_PC_B_PROBE_SCALE_CAP) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_SUP] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_DEFECT_RAW = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_asym_eq (FST L) (beal_pc_probe_defect L si X P Q)
              (\i. beal_cone_sector_mass si *
                   beal_pc_b_probe_defect L si X P Q)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_SCALE_DEFECT; beal_pc_b_probe_scale;
    BEAL_ASYM_EQ_SYM]);;

(* the defect when Q is below P (for all predicates: sup P Q = P) *)
let BEAL_PC_B_PROBE_DEFECT_OF_GE = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_probe_le Q P
        ==> beal_pc_b_probe_defect L si X P Q =
            beal_pc_b_probe_cap L si X P - beal_pc_b_probe_cap L si X Q`,
  ASM_SMT_TAC[BEAL_PC_PROBE_SUP_EQ_LEFT; beal_pc_b_probe_defect]);;

let BEAL_PC_B_PROBE_DEFECT_INF = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_defect L si X P Q =
            beal_pc_b_probe_cap L si X P -
            beal_pc_b_probe_cap L si X (beal_pc_probe_inf X P Q)`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_MODULAR; beal_pc_b_probe_defect]);;

let BEAL_PC_B_PROBE_CAP_SUB_LE_DEFECT = prove
 (`!(L:beal_series) si X P Q.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q
        ==> beal_pc_b_probe_cap L si X P - beal_pc_b_probe_cap L si X Q <=
            beal_pc_b_probe_defect L si X P Q`,
  ASM_SMT_TAC[beal_pc_b_probe_defect; BEAL_PC_B_PROBE_CAP_MONO;
    BEAL_PC_B_PROBE_SUP; BEAL_PC_PROBE_LE_SUP_LEFT]);;

let BEAL_PC_B_PROBE_DEFECT_BOT = prove
 (`!(L:beal_series) si X P.
        beal_pc_series L /\ beal_pc_b_probe L si X P
        ==> beal_pc_b_probe_defect L si X P (beal_pc_b_probe_bot L si X) =
            beal_pc_b_probe_cap L si X P`,
  ASM_SMT_TAC[BEAL_PC_B_PROBE_GROUPS; beal_pc_b_probe_defect;
    BEAL_PC_B_PROBE_SUP_BOT; BEAL_PC_B_PROBE_CAP_BOT]);;

let BEAL_PC_B_PROBE_DEFECT_TRIANGLE = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_b_probe L si X R
        ==> beal_pc_b_probe_defect L si X P R <=
            beal_pc_b_probe_defect L si X P Q +
            beal_pc_b_probe_defect L si X Q R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  REWRITE_TAC[BEAL_PC_B_PROBE_SCALE_ADD] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_DEFECT_TRIANGLE) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `P:beal_probe`; `R:beal_probe`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `Q:beal_probe`; `R:beal_probe`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_DEFECT_MONO = prove
 (`!(L:beal_series) si X P Q P' Q'.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_b_probe L si X P' /\ beal_pc_b_probe L si X Q' /\
        beal_pc_probe_le P P' /\ beal_pc_probe_le Q' Q
        ==> beal_pc_b_probe_defect L si X P Q <=
            beal_pc_b_probe_defect L si X P' Q'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_DEFECT_MONO) THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `P':beal_probe`; `Q':beal_probe`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_DEFECT_SUP_RIGHT = prove
 (`!(L:beal_series) si X P Q R.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_b_probe L si X R
        ==> beal_pc_b_probe_defect L si X (beal_pc_probe_sup P R)
                                          (beal_pc_probe_sup Q R) <=
            beal_pc_b_probe_defect L si X P Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lib_ultrafilter (FST(L:beal_series))` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`FST(L:beal_series)`; `si:beal_sector`]
    BEAL_PC_B_PROBE_SCALE_LE)] THEN
  MP_TAC(SPEC_ALL BEAL_PC_PROBE_DEFECT_SUP_RIGHT) THEN
  MP_TAC(SPEC_ALL BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_sup (P:beal_probe) R`;
                `beal_pc_probe_sup (Q:beal_probe) R`]
               BEAL_PC_B_PROBE_SCALE_DEFECT) THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_RAW; BEAL_PC_B_PROBE_SUP] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_PC_B_PROBE_DEFECT_SUP = prove
 (`!(L:beal_series) si X P Q P' Q'.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si X Q /\
        beal_pc_b_probe L si X P' /\ beal_pc_b_probe L si X Q'
        ==> beal_pc_b_probe_defect L si X (beal_pc_probe_sup P P')
                                          (beal_pc_probe_sup Q Q') <=
            beal_pc_b_probe_defect L si X P Q +
            beal_pc_b_probe_defect L si X P' Q'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
                `beal_pc_probe_sup (P:beal_probe) P'`;
                `beal_pc_probe_sup (Q:beal_probe) P'`;
                `beal_pc_probe_sup (Q:beal_probe) Q'`]
               BEAL_PC_B_PROBE_DEFECT_TRIANGLE) THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_SUP_RIGHT; BEAL_PC_B_PROBE_SUP;
    BEAL_PC_PROBE_SUP_SYM]);;

(* The defect of finite sups (beal_pc_groups X for d = {}) *)
let BEAL_PC_B_PROBE_DEFECT_FINSET_SUP = prove
 (`!(L:beal_series) si X (d:B->bool) p q.
        beal_pc_series L /\ beal_pc_groups X /\ FINITE d /\
        (!j. j IN d ==> beal_pc_b_probe L si X (p j)) /\
        (!j. j IN d ==> beal_pc_b_probe L si X (q j))
        ==> beal_pc_b_probe_defect L si X
              (beal_pc_b_probe_fsup L si X d p)
              (beal_pc_b_probe_fsup L si X d q) <=
            sum d (\j. beal_pc_b_probe_defect L si X (p j) (q j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`d:B->bool`,`d:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[BEAL_PC_B_PROBE_FSUP_EMPTY; BEAL_PC_B_PROBE_FSUP_INSERT;
           SUM_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[beal_pc_b_probe_defect; BEAL_PC_PROBE_SUP_IDEM;
    BEAL_PC_B_PROBE_DEFECT_SUP; BEAL_PC_B_PROBE_FSUP]);;

type_invention_error := false;;
