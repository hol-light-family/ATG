(* ========================================================================= *)
(* Taps of functions with values in any type as readings (through the code   *)
(* of the level sets in the bits group).                                     *)
(*                                                                           *)
(*   beal_pci_tap_code X f x           the code of the level set of x        *)
(*   beal_pci_request_tap L X s f      the tap request                       *)
(*   beal_pci_read_tap_seq u L A s f   the tap as a reading, s:I->real^2     *)
(*   beal_pci_read_tap u L A a f       the same at the constant family \i. a *)
(*                                                                           *)
(* Theorems (names BEAL_PCI_...; in brackets what the proof rests on):       *)
(*   _TAP_CODE_EQ                                                            *)
(*   _WORLD_SEES_TAP_SEQ        (BEAL_PCI_WORLD_SUPPLIES_TAP)                *)
(*   _WORLD_SEES_TAP            (_WORLD_SEES_TAP_SEQ)                        *)
(*   _READ_REALIZES_TAP_SEQ     (_READ_REALIZES_MK_OF_BODY)                  *)
(*   _READ_REALIZES_TAP         (_READ_REALIZES_TAP_SEQ)                     *)
(*   _READ_TAP_ZERO             (_WORLD_SEES_TAP, _WORLD_SEES_BOT)           *)
(*   _READ_COST_TAP_SEQ_ATOM    (BEAL_CONE_COSTS_COST_ATOM)                  *)
(*   _READ_COMAP_TAP_SEQ        (_WORLD_SEES_COMAP)                          *)
(*                                                                           *)
(* Unfolding and typing:                                                     *)
(* - BEAL_PCI_REQUEST_TAP_CLAUSES: the components of the tap request,        *)
(*   projections folded; its raw probe is beal_pci_raw_tap on the bits       *)
(*   group.                                                                  *)
(* - BEAL_PCI_REQUEST_TAP: the tap request is a request on finite letters    *)
(*   (from BEAL_PCI_REQUEST_OF_BODY, BEAL_PCI_VALID_TAP,                     *)
(*   BEAL_IX_BITS_GROUP).                                                    *)
(* - BEAL_PCI_READ_TAP_SEQ, BEAL_PCI_READ_TAP: the two taps are readings.    *)
(*                                                                           *)
(* Encoding: the general rules (finite types are finite sets of idx; the     *)
(* series is the two arguments u:(I)net, L:I->beal_pm; maps between families *)
(* are x:I->idx->idx, meaningful on the carriers; equivalences are maps with *)
(* BIJ; asymptotic quantities are representatives I->real with               *)
(* beal_asym_eq u, beal_asym_le u) are in the head of                        *)
(* Beal/beal_probe_calculus_raw_probes.ml.                                   *)
(* - The tapped function f:I->idx->B has values in any type B (no typing);   *)
(*   its code beal_pci_tap_code X f x is the indicator of the level set of   *)
(*   x, an element of the bits group beal_ix_bits_group X of                 *)
(*   Beal/beal_lib_ix.ml. The code is ixfun on X, which has no meaning for   *)
(*   an infinite X: every statement has finite letters.                      *)
(* - The logarithm of the number of letters is lib_rlog(&(CARD(X i))); the   *)
(*   identity map is \(i:I) (x:idx). x.                                      *)
(* - Typing in the statements: beal_pc_series (u,L); beal_pc_envs A (the     *)
(*   letters are finite and not empty; no reading variable carries this      *)
(*   here); the map f of a comap typed on the carriers at every index.       *)
(* - BEAL_PCI_TAP_CODE_EQ: FINITE X and x, x' IN X (the code is taken on the *)
(*   carrier).                                                               *)
(* - BEAL_PCI_WORLD_SEES_TAP_SEQ, _WORLD_SEES_TAP: the left side is a        *)
(*   normalized reading. As in BEAL_PCI_WORLD_HAS_TAP_SEQ of                 *)
(*   Beal/beal_probe_calculus_probe_elementary.ml and                        *)
(*   BEAL_PCI_WORLD_SEES_BOT of Beal/beal_probe_calculus_read_logic.ml the   *)
(*   right side carries the conjuncts beal_pci_world u L W and               *)
(*   beal_pc_val (carriers) x, so that the equivalence is unconditional in W *)
(*   and x: where W is not a world or x is not typed both sides are false    *)
(*   (the public law BEAL_PC_WORLD_SEES_TAP_SEQ, which has the two as        *)
(*   hypotheses, follows by simplification).                                 *)
(* - BEAL_PCI_READ_TAP_ZERO, _READ_COMAP_TAP_SEQ: equations of readings are  *)
(*   equations of the normalized predicates; bot is the internal             *)
(*   beal_pci_read_bot.                                                      *)
(* - BEAL_PCI_READ_COST_TAP_SEQ_ATOM: X is any family of finite nonempty     *)
(*   sets, the environment is the atom on it (as in the public law           *)
(*   BEAL_PC_READ_COST_TAP_SEQ_ATOM).                                        *)
(*                                                                           *)
(* The cost laws. No statement mentions them. One proof cites a cost law:    *)
(* BEAL_PCI_READ_COST_TAP_SEQ_ATOM uses BEAL_CONE_COSTS_COST_ATOM of         *)
(* Beal/beal_cone.ml, so the file has the needs line of Beal/beal_cone.ml    *)
(* (no load cycle: the cone files load no probe file). Inputs:               *)
(* Beal/beal_probe_calculus_read_realization.ml and Beal/beal_cone.ml.       *)
(* BEAL_PCI_READ_TAP_ZERO and BEAL_PCI_READ_COMAP_TAP_SEQ are proved         *)
(* pointwise in W and x from BEAL_PCI_WORLD_SEES_TAP, _WORLD_SEES_TAP_SEQ,   *)
(* _WORLD_SEES_BOT, _WORLD_SEES_COMAP. Arithmetic priority: real.            *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_read_realization.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Taps of functions with values in any type.                                *)
(* ------------------------------------------------------------------------- *)

(* The code of the level set of x: an element of the bits group of X *)
let beal_pci_tap_code = new_definition
 `beal_pci_tap_code (X:idx->bool) (f:idx->B) (x:idx) =
    ixfun X (\z. if f x = f z then Ixn 1 else Ixn 0)`;;

(* The tap request *)
let beal_pci_request_tap = new_definition
 `beal_pci_request_tap (L:I->beal_pm) (X:I->idx->bool) (s:I->real^2)
                      (f:I->idx->B) =
    beal_pci_request_of_body L (\i. beal_ix_bits_group (X i))
      (\i. beal_cone_body_tap (L i)
             (group_carrier (beal_ix_bits_group (X i))) (s i) (\c:idx. c))
      (\i. beal_pci_tap_code (X i) (f i))`;;

(* The taps as readings: at the family s, at the constant a *)
let beal_pci_read_tap_seq = new_definition
 `beal_pci_read_tap_seq (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                       (s:I->real^2) (f:I->idx->B) =
    beal_pci_read_mk u L A
      (beal_pci_request_tap L (\i. beal_cone_env_carrier (A i)) s f)`;;

let beal_pci_read_tap = new_definition
 `beal_pci_read_tap (u:(I)net) (L:I->beal_pm) (A:I->beal_env)
                   (a:real^2) (f:I->idx->B) =
    beal_pci_read_tap_seq u L A (\i. a) f`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding clauses and typing.                                             *)
(* ------------------------------------------------------------------------- *)

(* The components of the tap request, projections folded: its raw probe is   *)
(* beal_pci_raw_tap on the bits group                                        *)
let BEAL_PCI_REQUEST_TAP_CLAUSES = prove
 (`(!(L:I->beal_pm) X s (f:I->idx->B).
        beal_pci_request_grp (beal_pci_request_tap L X s f) =
        (\i. beal_ix_bits_group (X i))) /\
   (!(L:I->beal_pm) X s (f:I->idx->B).
        beal_pci_request_raw (beal_pci_request_tap L X s f) =
        beal_pci_raw_tap L (\i. beal_ix_bits_group (X i)) s) /\
   (!(L:I->beal_pm) X s (f:I->idx->B).
        beal_pci_request_fun (beal_pci_request_tap L X s f) =
        (\i. beal_pci_tap_code (X i) (f i)))`,
  REWRITE_TAC[beal_pci_request_tap; BEAL_PCI_REQUEST_OF_BODY_CLAUSES;
              beal_pci_raw_tap]);;

(* The tap request is a request on finite letters (with BEAL_PCI_VALID_TAP) *)
let BEAL_PCI_REQUEST_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) X s (f:I->idx->B).
        beal_pc_series (u,L) /\ (!i. FINITE (X i))
        ==> beal_pci_request u L X (beal_pci_request_tap L X s f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pci_request_tap] THEN
  SUBGOAL_THEN `beal_pc_groups (\i:I. beal_ix_bits_group (X i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; BEAL_IX_BITS_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PCI_REQUEST_OF_BODY THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAP; BEAL_IX_BITS_GROUP; BEAL_PC_SERIES_PAIR];
    ASM_SMT_TAC[BEAL_PCI_VALID_TAP];
    ASM_SMT_TAC[BEAL_IX_BITS_GROUP; beal_pci_tap_code;
      TR_BASIC_IXFUN_IN_IXPI]]);;

(* The two taps are readings *)
let BEAL_PCI_READ_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) A s (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read u L A (beal_pci_read_tap_seq u L A s f)`,
  ASM_SMT_TAC[beal_pci_read_tap_seq; BEAL_PCI_READ_MK; BEAL_PCI_REQUEST_TAP;
    beal_pc_envs]);;

let BEAL_PCI_READ_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A a (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read u L A (beal_pci_read_tap u L A a f)`,
  REWRITE_TAC[beal_pci_read_tap; BEAL_PCI_READ_TAP_SEQ]);;

(* ------------------------------------------------------------------------- *)
(* The theorems.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_PCI_TAP_CODE_EQ = prove
 (`!X (f:idx->B) x x'.
        FINITE X /\ x IN X /\ x' IN X
        ==> (beal_pci_tap_code X f x = beal_pci_tap_code X f x' <=>
             f x = f x')`,
  ASM_SMT_TAC[beal_pci_tap_code; TR_BASIC_IXFUN_EQ]);;

let BEAL_PCI_WORLD_SEES_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) W A s (f:I->idx->B) x.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> (beal_pci_world_sees W (beal_pci_read_tap_seq u L A s f) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x /\
             beal_pci_world_at_seq u L W s (\i w. f i (x i w)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pci_read_tap_seq; BEAL_PCI_WORLD_SEES_MK;
              BEAL_PCI_REQUEST_TAP_CLAUSES] THEN
  ASM_CASES_TAC `beal_pci_world (u:(I)net) (L:I->beal_pm) W` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_pc_val (\i:I. beal_cone_env_carrier ((A:I->beal_env) i))
                (x:beal_val)` THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_envs; beal_pc_val]) THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `W:beal_pc_world`;
    `\i:I. beal_ix_bits_group (beal_cone_env_carrier ((A:I->beal_env) i))`;
    `s:I->real^2`;
    `\(i:I) (w:beal_pc_samples).
        beal_pci_tap_code (beal_cone_env_carrier ((A:I->beal_env) i))
                          ((f:I->idx->B) i) ((x:beal_val) i w)`]
   BEAL_PCI_WORLD_SUPPLIES_TAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_pc_groups; beal_pc_val; BEAL_IX_BITS_GROUP;
     beal_pci_tap_code; TR_BASIC_IXFUN_IN_IXPI];
    DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THEN ASM_SMT_TAC[BEAL_PCI_WORLD_AT_SEQ_OF_FACTORS; ALWAYS_EVENTUALLY;
    BEAL_PCI_TAP_CODE_EQ]);;

(* By the definitions of beal_pci_read_tap and beal_pci_world_at *)
let BEAL_PCI_WORLD_SEES_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) W A a (f:I->idx->B) x.
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> (beal_pci_world_sees W (beal_pci_read_tap u L A a f) x <=>
             beal_pci_world u L W /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pci_world_assigns u L W A x /\
             beal_pci_world_at u L W a (\i w. f i (x i w)))`,
  SIMP_TAC[beal_pci_read_tap; beal_pci_world_at;
           BEAL_PCI_WORLD_SEES_TAP_SEQ]);;

let BEAL_PCI_READ_REALIZES_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) A s (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read_realizes u L A (beal_pci_read_tap_seq u L A s f)
              (\i. beal_cone_body_tap (L i)
                     (beal_cone_env_carrier (A i)) (s i) (f i))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [beal_pc_envs]) THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. beal_ix_bits_group
                            (beal_cone_env_carrier ((A:I->beal_env) i)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_pc_groups] THEN ASM_SIMP_TAC[BEAL_IX_BITS_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PCI_READ_TAP_SEQ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`; `A:I->beal_env`;
    `\i:I. beal_ix_bits_group (beal_cone_env_carrier ((A:I->beal_env) i))`;
    `\i:I. beal_cone_body_tap ((L:I->beal_pm) i)
             (group_carrier (beal_ix_bits_group
                (beal_cone_env_carrier ((A:I->beal_env) i))))
             ((s:I->real^2) i) (\c:idx. c)`;
    `\i:I. beal_pci_tap_code (beal_cone_env_carrier ((A:I->beal_env) i))
                             ((f:I->idx->B) i)`]
   BEAL_PCI_READ_REALIZES_MK_OF_BODY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_CONE_BODY_TAP; BEAL_IX_BITS_GROUP];
      ASM_SMT_TAC[BEAL_PCI_VALID_TAP];
      ASM_SMT_TAC[BEAL_IX_BITS_GROUP; beal_pci_tap_code;
        TR_BASIC_IXFUN_IN_IXPI]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pci_read_tap_seq; beal_pci_request_tap] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PCI_READ_REALIZES_CONGR THEN
  EXISTS_TAC
   `\i:I. beal_cone_body_comap ((L:I->beal_pm) i)
      (group_carrier (beal_ix_bits_group
          (beal_cone_env_carrier ((A:I->beal_env) i))))
      (beal_cone_env_carrier (A i))
      (beal_cone_body_tap (L i)
       (group_carrier (beal_ix_bits_group (beal_cone_env_carrier (A i))))
       ((s:I->real^2) i) (\c:idx. c))
      (beal_pci_tap_code (beal_cone_env_carrier (A i)) ((f:I->idx->B) i))` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_TAP; BEAL_IX_BITS_GROUP; beal_pci_tap_code;
    TR_BASIC_IXFUN_IN_IXPI; BEAL_CONE_BODY_TAP_CONGR;
    BEAL_PCI_TAP_CODE_EQ; BEAL_CONE_BODY_TAP; ALWAYS_EVENTUALLY]);;

(* By the definition of beal_pci_read_tap *)
let BEAL_PCI_READ_REALIZES_TAP = prove
 (`!(u:(I)net) (L:I->beal_pm) A a (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read_realizes u L A (beal_pci_read_tap u L A a f)
              (\i. beal_cone_body_tap (L i)
                     (beal_cone_env_carrier (A i)) a (f i))`,
  ASM_SMT_TAC[beal_pci_read_tap; BEAL_PCI_READ_REALIZES_TAP_SEQ]);;

let BEAL_PCI_READ_TAP_ZERO = prove
 (`!(u:(I)net) (L:I->beal_pm) A (f:I->idx->B).
        beal_pc_series (u,L) /\ beal_pc_envs A
        ==> beal_pci_read_tap u L A (vec 0) f = beal_pci_read_bot u L A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_BOT; BEAL_PCI_WORLD_SEES_TAP;
    beal_pci_world_sees; BEAL_PCI_WORLD_AT_MAP; BEAL_PCI_WORLD_ASSIGNS_ZERO]);;

let BEAL_PCI_READ_COST_TAP_SEQ_ATOM = prove
 (`!(u:(I)net) (L:I->beal_pm) si (X:I->idx->bool) a.
        beal_pc_series (u,L) /\ (!i. FINITE (X i) /\ ~(X i = {}))
        ==> beal_asym_eq u
              (beal_pci_read_cost u L (\i. beal_cone_env_atom si (X i))
                 (beal_pci_read_tap_seq u L (\i. beal_cone_env_atom si (X i))
                                        a (\(i:I) (x:idx). x)))
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r (a i)) (&0)) *
                   lib_rlog(&(CARD(X i))))`,
  REPEAT STRIP_TAC THEN BEAL_PCI_FACTS_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_atom si ((X:I->idx->bool) i)`;
    `a:I->real^2`; `\(i:I) (x:idx). x`] BEAL_PCI_READ_REALIZES_TAP_SEQ) THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; beal_pc_envs] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(I)net`; `L:I->beal_pm`;
    `\i:I. beal_cone_env_atom si ((X:I->idx->bool) i)`;
    `beal_pci_read_tap_seq (u:(I)net) (L:I->beal_pm)
       (\i. beal_cone_env_atom si ((X:I->idx->bool) i)) a
       (\(i:I) (x:idx). x)`;
    `\i:I. beal_cone_body_tap ((L:I->beal_pm) i) ((X:I->idx->bool) i)
                              ((a:I->real^2) i) (\x:idx. x)`]
   BEAL_PCI_READ_REALIZES_COST) THEN
  ASM_SIMP_TAC[BEAL_PCI_READ_TAP_SEQ; BEAL_CONE_ENV_ATOM;
               BEAL_CONE_BODY_TAP; beal_pc_envs] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_TAPS_SINGLETON;
    GSYM BEAL_CONE_BODY_TAPS_UNION; FINITE_SING; BEAL_CONE_COSTS_COST_ATOM;
      FINITE_UNION; EMPTY_UNION;
    NOT_INSERT_EMPTY] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[SET_RULE `{a:real^2} UNION {b} = {b,a}`;
              BEAL_CONE_SECTOR_W_PAIR; BEAL_CONE_TEMP_ZERO]);;

let BEAL_PCI_READ_COMAP_TAP_SEQ = prove
 (`!(u:(I)net) (L:I->beal_pm) A B f s (g:I->idx->C).
        beal_pc_series (u,L) /\ beal_pc_envs A /\ beal_pc_envs B /\
        (!i y. y IN beal_cone_env_carrier (B i)
               ==> f i y IN beal_cone_env_carrier (A i)) /\
        eventually (\i. beal_cone_env_local (B i) (A i) (f i)) u
        ==> beal_pci_read_comap u L A B (beal_pci_read_tap_seq u L A s g) f =
            beal_pci_read_tap_seq u L B s (\i y. g i (f i y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[BEAL_PCI_WORLD_SEES_COMAP; BEAL_PCI_READ_TAP_SEQ;
    beal_pci_world_sees; BEAL_PCI_WORLD_SEES_TAP_SEQ; beal_pc_val;
    BEAL_PCI_WORLD_ASSIGNS_MAP]);;

type_invention_error := false;;
