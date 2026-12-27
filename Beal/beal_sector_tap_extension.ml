(* ========================================================================= *)
(* Sector taps, extensions: extensions of an environment by auxiliary        *)
(* readings (a comparison of original readings may be carried out upstairs   *)
(* given e, paying error delta), their composition, and the fresh-variable   *)
(* trick of the shadow lemma (attach a tap of a function that allows         *)
(* recovery of the fresh variable from the old ones).                        *)
(*                                                                           *)
(*   beal_stap_extension L A B f e dl  B extends A along f, with the         *)
(*                                     auxiliary reading e and the error dl  *)
(*                                     (A, B:beal_env; f:idx->idx from the   *)
(*                                     carrier of B to that of A;            *)
(*                                     e:beal_probe; dl:real)                *)
(*   BEAL_STAP_EXTENSION_LOC, _UB, _BOUND                                    *)
(*                                     its three conditions                  *)
(*   BEAL_STAP_EXTENSION_MAP           the typing of f                       *)
(*   BEAL_STAP_EXTENSION_LOC_EV, _SEES, _SEES_SUP, _UB_OF_LE, _OF_SEES       *)
(*                                     first consequences                    *)
(*   BEAL_STAP_EXTENSION_COMP          the composition of two extensions     *)
(*   BEAL_STAP_EXTENSION_FRESH_TAP     the fresh-variable trick              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A, B are single environments A, B:beal_env; a reading on A is a         *)
(*   reading on the constant family \i. A. That the carrier is finite and    *)
(*   not empty is FINITE (beal_cone_env_carrier A) /\                        *)
(*   ~(beal_cone_env_carrier A = {}); it is a hypothesis where no reading on *)
(*   the environment is among the hypotheses (a reading on \i. A gives it:   *)
(*   BEAL_PC_READ_ENVS).                                                     *)
(* - beal_stap_extension is the conjunction of the three conditions, on      *)
(*   given data; the typing of the data is not part of it. Inside the        *)
(*   conditions r, s range over the readings on \i. A                        *)
(*   (beal_pc_read L (\i. A) r) and d over all sequences I->real (an         *)
(*   asymptotic quantity is a representative, Beal/beal_asymptotic.ml);      *)
(*   d plus the constant dl is \i. d i + dl. The conditions are stable       *)
(*   under beal_asym_eq of d because beal_pc_read_ub and beal_pc_read_bound  *)
(*   are (for beal_pc_read_ub: BEAL_PC_READ_UB_CONGR).                       *)
(* - The comap of r along f is                                               *)
(*   beal_pc_read_comap L (\i. A) (\i. B) r (\i. f) (the environment of the  *)
(*   reading first, then that of the result); that f is local is             *)
(*   beal_cone_env_local B A f. This first condition gives the typing of f:  *)
(*   it maps the carrier of B into the carrier of A                          *)
(*   (BEAL_STAP_EXTENSION_MAP).                                              *)
(* - The typing of e (beal_pc_read L (\i. B) e) is a hypothesis of the       *)
(*   statements that use e as a reading, and a conjunct beside               *)
(*   beal_stap_extension where an extension is asserted to exist             *)
(*   (Beal/beal_sector_tap_casting.ml).                                      *)
(* - BEAL_STAP_EXTENSION_FRESH_TAP: the fresh variable ranges over a finite  *)
(*   nonempty set Y of idx, the extended environment is                      *)
(*   beal_cone_env_prod A (beal_cone_env_atom sj Y) (carrier                 *)
(*   ixprod (beal_cone_env_carrier A) Y), the map to A is ixfst, g:idx->C is *)
(*   a function on the codes of pairs (any type C), the number of its        *)
(*   values is CARD (IMAGE g (ixprod (carrier of A) Y)), the logarithm of a  *)
(*   natural number is lib_rlog (as in the probe laws and in                 *)
(*   Beal/beal_sector_tap_box.ml), the width integrand is                    *)
(*   \r. max (beal_cone_temp r p) (&0). Sectors: J is sj, I is si. That      *)
(*   y |-> g (x,y) is injective for every x is relative to the carriers      *)
(*   (x in the carrier of A; y, y' in Y).                                    *)
(* - BEAL_STAP_EXTENSION_UB_OF_LE: the hypothesis quantifies over the        *)
(*   worlds of the series and the values in the carrier of B.                *)
(* - BEAL_STAP_EXTENSION_OF_SEES has two clauses, for beal_pc_read_ub and    *)
(*   for beal_pc_read_bound: a comparison upstairs of readings r', s' on     *)
(*   \i. B gives the comparison downstairs of r, s with the error dl added,  *)
(*   when every world that sees e carries r' to r and s to s'. The           *)
(*   hypothesis on the worlds has the world, the typing of y and of \i w. f  *)
(*   (y i w) and the two assignments among its antecedents (they follow      *)
(*   from beal_pc_world_sees W e y).                                         *)
(* - BEAL_STAP_EXTENSION_COMP has no finiteness hypothesis on A: the         *)
(*   environments B, C are finite and nonempty because e, e' are readings on *)
(*   them, and the conditions of the conclusion quantify over readings on A. *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (the public constants    *)
(* and laws of the probe calculus).                                          *)
(* Proofs. The theorems up to BEAL_STAP_EXTENSION_OF_SEES follow from the    *)
(* definition and the probe laws. Lemmas for the other two:                  *)
(* BEAL_STAP_EXTENSION_COMP_READS (the readings and the two rewritings in    *)
(* the proof of BEAL_STAP_EXTENSION_COMP), BEAL_STAP_EXTENSION_FRESH_HE,     *)
(* _FRESH_HT, _FRESH_HC (three steps of the proof of                         *)
(* BEAL_STAP_EXTENSION_FRESH_TAP, for families of environments),             *)
(* BEAL_STAP_EXTENSION_FRESH_FIELDS (the last two conditions of the          *)
(* extension by a fresh tap, for families).                                  *)
(* Used in Beal/beal_sector_tap_casting.ml (BEAL_STAP_EXTENSION_COMP,        *)
(* _FRESH_TAP, _SEES_SUP), Beal/beal_sector_tap_exact.ml (_UB_OF_LE),        *)
(* Beal/beal_sector_tap_tile.ml, Beal/beal_sector_tap_sweep.ml (_OF_SEES).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extensions.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Extend an environment, with auxiliary readings e in the extension *)
let beal_stap_extension = new_definition
 `beal_stap_extension (L:beal_series) (A:beal_env) (B:beal_env)
                      (f:idx->idx) (e:beal_probe) (dl:real) <=>
    beal_cone_env_local B A f /\
    (!r s d. beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
             beal_pc_read_ub L (\i. B)
               (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f))
               (beal_pc_read_sup
                  (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e) d
             ==> beal_pc_read_ub L (\i. A) r s (\i. d i + dl)) /\
    (!r s d. beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
             beal_pc_read_bound L (\i. B)
               (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f))
               (beal_pc_read_sup
                  (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e) d
             ==> beal_pc_read_bound L (\i. A) r s (\i. d i + dl))`;;

let BEAL_STAP_EXTENSION_LOC = prove
 (`!(L:beal_series) A B f e dl.
        beal_stap_extension L A B f e dl ==> beal_cone_env_local B A f`,
  SIMP_TAC[beal_stap_extension]);;

(* The typing of f: a local map sends the carrier into the carrier *)
let BEAL_STAP_EXTENSION_MAP = prove
 (`!(L:beal_series) A B f e dl.
        beal_stap_extension L A B f e dl
        ==> !y. y IN beal_cone_env_carrier B
                ==> f y IN beal_cone_env_carrier A`,
  REWRITE_TAC[beal_stap_extension; beal_cone_env_local] THEN
  SMT_TAC[BEAL_CONE_ENV_REL_REFL; BEAL_CONE_ENV_REL_IN]);;

let BEAL_STAP_EXTENSION_UB = prove
 (`!(L:beal_series) A B f e dl r s d.
        beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
        beal_pc_read_ub L (\i. B)
          (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f))
          (beal_pc_read_sup
             (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e) d
        ==> beal_pc_read_ub L (\i. A) r s (\i. d i + dl)`,
  ASM_SMT_TAC[beal_stap_extension]);;

let BEAL_STAP_EXTENSION_BOUND = prove
 (`!(L:beal_series) A B f e dl r s d.
        beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
        beal_pc_read_bound L (\i. B)
          (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f))
          (beal_pc_read_sup
             (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e) d
        ==> beal_pc_read_bound L (\i. A) r s (\i. d i + dl)`,
  ASM_SMT_TAC[beal_stap_extension]);;

let BEAL_STAP_EXTENSION_LOC_EV = prove
 (`!(L:beal_series) A B f e dl.
        beal_stap_extension L A B f e dl
        ==> eventually (\i:I. beal_cone_env_local B A f) (FST L)`,
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_STAP_EXTENSION_LOC]);;

(* The typing of y is a hypothesis: the right side does not give it *)
let BEAL_STAP_EXTENSION_SEES = prove
 (`!(L:beal_series) A B f e dl r W y.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier B) /\
        ~(beal_cone_env_carrier B = {}) /\
        beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. A) r /\
        beal_pc_val (\i. beal_cone_env_carrier B) y
        ==> (beal_pc_world_sees W
               (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f)) y <=>
             beal_pc_world_assigns L W (\i. B) y /\
             beal_pc_world_sees W r (\i w. f (y i w)))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_COMAP; beal_pc_envs; BEAL_STAP_EXTENSION_MAP;
    BEAL_STAP_EXTENSION_LOC_EV]);;

(* Both sides give the world and the typing of y, because e is a reading *)
let BEAL_STAP_EXTENSION_SEES_SUP = prove
 (`!(L:beal_series) A B f e dl r W y.
        beal_pc_series L /\
        beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. B) e /\ beal_pc_read L (\i. A) r
        ==> (beal_pc_world_sees W
               (beal_pc_read_sup
                  (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f)) e) y <=>
             beal_pc_world_sees W r (\i w. f (y i w)) /\
             beal_pc_world_sees W e y)`,
  ASM_SMT_TAC[BEAL_PC_WORLD_SEES_SUP; BEAL_PC_READ_NORMAL; beal_pc_world_sees;
    BEAL_PC_READ_ENVS; beal_pc_envs; BEAL_STAP_EXTENSION_SEES]);;

let BEAL_STAP_EXTENSION_UB_OF_LE = prove
 (`!(L:beal_series) A B f e dl r s.
        beal_pc_series L /\
        beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. B) e /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
        (!W y. beal_pc_world L W /\
               beal_pc_val (\i. beal_cone_env_carrier B) y /\
               beal_pc_world_sees W e y /\
               beal_pc_world_sees W s (\i w. f (y i w))
               ==> beal_pc_world_sees W r (\i w. f (y i w)))
        ==> beal_pc_read_ub L (\i. A) r s (\i. dl)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:beal_env`; `B:beal_env`; `f:idx->idx`;
    `e:beal_probe`; `dl:real`; `r:beal_probe`; `s:beal_probe`;
    `\i:I. &0`] BEAL_STAP_EXTENSION_UB) THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_ZERO THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_COMAP; BEAL_STAP_EXTENSION_MAP;
    BEAL_PC_READ_ENVS; BEAL_PC_READ_LE_IFF] THEN
  ASM_SMT_TAC[BEAL_STAP_EXTENSION_SEES_SUP; BEAL_PC_READ_NORMAL; beal_pc_world_sees;
    BEAL_STAP_EXTENSION_SEES; beal_pc_envs; BEAL_PC_READ_ENVS]);;

(* A comparison upstairs of r' with s' gives the comparison downstairs of r  *)
(* with s, when the worlds that see e carry r' to r and s to s'; the first   *)
(* clause for upper bounds, the second for bounds                            *)
let BEAL_STAP_EXTENSION_OF_SEES = prove
 (`(!(L:beal_series) A B f e dl r s r' s' d.
        beal_pc_read_ub L (\i. B) r' s' d /\
        beal_pc_series L /\ beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. B) e /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
        beal_pc_read L (\i. B) r' /\ beal_pc_read L (\i. B) s' /\
        (!W y. beal_pc_world L W /\
               beal_pc_val (\i. beal_cone_env_carrier B) y /\
               beal_pc_world_assigns L W (\i. B) y /\
               beal_pc_val (\i. beal_cone_env_carrier A) (\i w. f (y i w)) /\
               beal_pc_world_assigns L W (\i. A) (\i w. f (y i w)) /\
               beal_pc_world_sees W e y
               ==> (beal_pc_world_sees W r' y
                    ==> beal_pc_world_sees W r (\i w. f (y i w))) /\
                   (beal_pc_world_sees W s (\i w. f (y i w))
                    ==> beal_pc_world_sees W s' y))
        ==> beal_pc_read_ub L (\i. A) r s (\i. d i + dl)) /\
   (!(L:beal_series) A B f e dl r s r' s' d.
        beal_pc_read_bound L (\i. B) r' s' d /\
        beal_pc_series L /\ beal_stap_extension L A B f e dl /\
        beal_pc_read L (\i. B) e /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s /\
        beal_pc_read L (\i. B) r' /\ beal_pc_read L (\i. B) s' /\
        (!W y. beal_pc_world L W /\
               beal_pc_val (\i. beal_cone_env_carrier B) y /\
               beal_pc_world_assigns L W (\i. B) y /\
               beal_pc_val (\i. beal_cone_env_carrier A) (\i w. f (y i w)) /\
               beal_pc_world_assigns L W (\i. A) (\i w. f (y i w)) /\
               beal_pc_world_sees W e y
               ==> (beal_pc_world_sees W r' y
                    ==> beal_pc_world_sees W r (\i w. f (y i w))) /\
                   (beal_pc_world_sees W s (\i w. f (y i w))
                    ==> beal_pc_world_sees W s' y))
        ==> beal_pc_read_bound L (\i. A) r s (\i. d i + dl))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN INTRO_TAC "u L x e r s r' s' H" THEN
  (FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_STAP_EXTENSION_MAP) THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_STAP_EXTENSION_LOC_EV) THEN
   MP_TAC(ISPECL [`L:beal_series`; `\i:I. (B:beal_env)`; `e:beal_probe`]
     BEAL_PC_READ_ENVS) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
     ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[beal_pc_envs] th)) THEN
   SUBGOAL_THEN
    `beal_pc_read_le
       (beal_pc_read_comap (L:beal_series) (\i. A) (\i. B) r (\i. f))
       (beal_pc_read_sup r' e) /\
     beal_pc_read_le (beal_pc_read_sup s' e)
       (beal_pc_read_sup (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e)`
   STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
     CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `y:beal_val`] THEN
     DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
     BEAL_PC_NORMAL_TAC[] THEN
     MP_TAC(ISPECL
      [`L:beal_series`; `W:beal_pc_world`; `\i:I. (B:beal_env)`;
       `\i:I. (A:beal_env)`; `y:beal_val`; `\i:I. (f:idx->idx)`]
      BEAL_PC_WORLD_ASSIGNS_MAP) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     REMOVE_THEN "H" (MP_TAC o SPECL [`W:beal_pc_world`; `y:beal_val`]) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
     ASM_SIMP_TAC[beal_pc_val; BEAL_STAP_EXTENSION_SEES];
     ALL_TAC]) THENL
   [MATCH_MP_TAC BEAL_STAP_EXTENSION_UB THEN
    MAP_EVERY EXISTS_TAC [`B:beal_env`; `f:idx->idx`; `e:beal_probe`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_sup r' (e:beal_probe)`;
      `beal_pc_read_sup s' (e:beal_probe)`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_COMAP;
                 BEAL_PC_READ_UB_SUP_RIGHT];
    MATCH_MP_TAC BEAL_STAP_EXTENSION_BOUND THEN
    MAP_EVERY EXISTS_TAC [`B:beal_env`; `f:idx->idx`; `e:beal_probe`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_PC_READ_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_sup r' (e:beal_probe)`;
      `beal_pc_read_sup s' (e:beal_probe)`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_COMAP;
                 BEAL_PC_READ_BOUND_SUP_RIGHT]]);;

(* The readings of the proof of BEAL_STAP_EXTENSION_COMP, and its two        *)
(* rewritings (BEAL_PC_READ_COMAP_COMAP, BEAL_PC_READ_COMAP_SUP,             *)
(* BEAL_PC_READ_SUP_ASSOC)                                                   *)
let BEAL_STAP_EXTENSION_COMP_READS = prove
 (`!(L:beal_series) A B C f g e e' dl dl' r s.
        beal_pc_series L /\
        beal_pc_read L (\i. B) e /\ beal_pc_read L (\i. C) e' /\
        beal_stap_extension L A B f e dl /\
        beal_stap_extension L B C g e' dl' /\
        beal_pc_read L (\i. A) r /\ beal_pc_read L (\i. A) s
        ==> beal_pc_read L (\i. B) (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f)) /\
            beal_pc_read L (\i. B)
              (beal_pc_read_sup (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e) /\
            beal_pc_read_comap L (\i. A) (\i. C) r (\i z. f (g z)) =
            beal_pc_read_comap L (\i. B) (\i. C)
               (beal_pc_read_comap L (\i. A) (\i. B) r (\i. f)) (\i. g) /\
            beal_pc_read_sup (beal_pc_read_comap L (\i. A) (\i. C) s (\i z. f (g z)))
              (beal_pc_read_sup (beal_pc_read_comap L (\i. B) (\i. C) e (\i. g)) e') =
            beal_pc_read_sup
              (beal_pc_read_comap L (\i. B) (\i. C)
                 (beal_pc_read_sup (beal_pc_read_comap L (\i. A) (\i. B) s (\i. f)) e)
                 (\i. g)) e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `\i:I. (B:beal_env)`; `e:beal_probe`]
    BEAL_PC_READ_ENVS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `\i:I. (C:beal_env)`; `e':beal_probe`]
    BEAL_PC_READ_ENVS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_COMAP; BEAL_PC_READ_COMAP_COMAP;
    EVENTUALLY_TRUE; BEAL_STAP_EXTENSION_MAP; BEAL_STAP_EXTENSION_LOC;
    BEAL_PC_READ_COMAP_SUP; BEAL_PC_READ_SUP_ASSOC]);;

let BEAL_STAP_EXTENSION_COMP = prove
 (`!(L:beal_series) A B C f g e e' dl dl'.
        beal_pc_series L /\
        beal_pc_read L (\i. B) e /\ beal_pc_read L (\i. C) e' /\
        beal_stap_extension L A B f e dl /\
        beal_stap_extension L B C g e' dl'
        ==> beal_stap_extension L A C (\z. f (g z))
              (beal_pc_read_sup
                 (beal_pc_read_comap L (\i. B) (\i. C) e (\i. g)) e')
              (dl' + dl)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_extension] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_LOCAL_COMP; BEAL_STAP_EXTENSION_LOC];
    ALL_TAC] THEN
  CONJ_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EXTENSION_COMP_READS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_ASSOC] THENL
   [MATCH_MP_TAC BEAL_STAP_EXTENSION_UB THEN MAP_EVERY EXISTS_TAC [`B:beal_env`;
      `f:idx->idx`; `e:beal_probe`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[BEAL_STAP_EXTENSION_UB];
    MATCH_MP_TAC BEAL_STAP_EXTENSION_BOUND THEN MAP_EVERY EXISTS_TAC [`B:beal_env`;
      `f:idx->idx`; `e:beal_probe`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_STAP_EXTENSION_BOUND THEN
    MAP_EVERY EXISTS_TAC [`C:beal_env`; `g:idx->idx`; `e':beal_probe`] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fresh-variable trick.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The price of a tap of g, as an upper bound against the bottom reading *)
let BEAL_STAP_EXTENSION_FRESH_HE = prove
 (`!(L:beal_series) AB si p (g:I->idx->C).
        beal_pc_series L /\ beal_pc_envs AB /\
        eventually (\i. beal_cone_env_typed (AB i) si (g i)) (FST L)
        ==> beal_pc_read_ub L AB (beal_pc_read_tap L AB p g)
              (beal_pc_read_bot L AB)
              (\i. beal_cone_sector_width si
                     (\r. max (beal_cone_temp r p) (&0)) *
                   lib_rlog(&(CARD(IMAGE (g i)
                                         (beal_cone_env_carrier (AB i))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `AB:I->beal_env`; `si:beal_sector`;
                 `p:real^2`; `vec 0:real^2`; `g:I->idx->C`]
        BEAL_PC_READ_TAP_UB) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_ZERO; BEAL_CONE_TEMP_ZERO; REAL_SUB_RZERO]);;

(* The tap of the fresh variable is below the sup of the tap of g and the    *)
(* tap of the old variables                                                  *)
let BEAL_STAP_EXTENSION_FRESH_HT = prove
 (`!(L:beal_series) A sj (Y:I->idx->bool) p (g:I->idx->C).
        beal_pc_series L /\ beal_pc_envs A /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i x y y'. x IN beal_cone_env_carrier (A i) /\ y IN Y i /\ y' IN Y i /\
                    g i (ixpair x y) = g i (ixpair x y') ==> y = y')
        ==> beal_pc_read_le
              (beal_pc_read_right L A (\i. beal_cone_env_atom sj (Y i))
                 (beal_pc_read_tap L (\i. beal_cone_env_atom sj (Y i)) p
                                   (\(i:I) (y:idx). y)))
              (beal_pc_read_sup
                 (beal_pc_read_tap L
                    (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
                    p g)
                 (beal_pc_read_left L A (\i. beal_cone_env_atom sj (Y i))
                    (beal_pc_read_tap L A p (\(i:I) (x:idx). x))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `BB = \i:I. beal_cone_env_atom sj ((Y:I->idx->bool) i)` THEN
  ABBREV_TAC `AB = \i:I. beal_cone_env_prod ((A:I->beal_env) i) (BB i)` THEN
  SUBGOAL_THEN `beal_pc_envs (BB:I->beal_env)` ASSUME_TAC THENL
   [EXPAND_TAC "BB" THEN ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_envs (AB:I->beal_env)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. beal_cone_env_carrier ((BB:I->beal_env) i) = (Y:I->idx->bool) i) /\
    (!i. beal_cone_env_carrier ((AB:I->beal_env) i) =
         ixprod (beal_cone_env_carrier ((A:I->beal_env) i)) (Y i))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["AB"; "BB"] THEN
    REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i:I. beal_cone_env_prod ((A:I->beal_env) i)
             (beal_cone_env_atom sj ((Y:I->idx->bool) i))) = AB`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["AB"; "BB"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pc_read_right; beal_pc_read_left] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `BB:I->beal_env`; `AB:I->beal_env`; `\i:I. ixsnd`;
    `p:real^2`; `\(i:I) (y:idx). y`] BEAL_PC_READ_COMAP_TAP) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `A:I->beal_env`; `AB:I->beal_env`; `\i:I. ixfst`;
    `p:real^2`; `\(i:I) (x:idx). x`] BEAL_PC_READ_COMAP_TAP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!i. beal_cone_env_local ((AB:I->beal_env) i) (A i) ixfst) /\
    (!i. beal_cone_env_local ((AB:I->beal_env) i) (BB i) ixsnd)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "AB" THEN
    REWRITE_TAC[BEAL_CONE_ENV_LOCAL_FST; BEAL_CONE_ENV_LOCAL_SND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EVENTUALLY_TRUE] THEN
  ANTS_TAC THENL
   [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL
   [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN
  DISCH_THEN(LABEL_TAC "s") THEN
  BEAL_PC_NORMAL_TAC[] THEN
  REMOVE_THEN "s" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `p:real^2`;
    `\(i:I) (w:beal_pc_samples).
        (g:I->idx->C) i ((z:beal_val) i w),ixfst (z i w)`;
    `\(i:I) (w:beal_pc_samples). ixsnd ((z:beal_val) i w)`]
   BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_AT_PAIR; ALWAYS_EVENTUALLY; beal_pc_val;
    TR_BASIC_IXPROD_FST_SND]);;

(* The price of the fresh tap against the cost of the tap of the atom *)
let BEAL_STAP_EXTENSION_FRESH_HC = prove
 (`!(L:beal_series) (A:I->beal_env) si sj (Y:I->idx->bool) p (g:I->idx->C)
    dl d.
        beal_pc_series L /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i. beal_cone_sector_width si (\r. max (beal_cone_temp r p) (&0)) *
             lib_rlog(&(CARD(IMAGE (g i)
                (beal_cone_env_carrier
                   (beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i))))))) -
             beal_cone_sector_width sj (\r. max (beal_cone_temp r p) (&0)) *
             lib_rlog(&(CARD(Y i))) <= dl)
        ==> beal_asym_le (FST L)
             (\i. d i +
                  (beal_cone_sector_width si
                     (\r. max (beal_cone_temp r p) (&0)) *
                   lib_rlog(&(CARD(IMAGE (g i)
                     (beal_cone_env_carrier
                       (beal_cone_env_prod (A i)
                          (beal_cone_env_atom sj (Y i))))))) -
                   beal_pc_read_cost L (\i. beal_cone_env_atom sj (Y i))
                     (beal_pc_read_tap L (\i. beal_cone_env_atom sj (Y i)) p
                                       (\(i:I) (y:idx). y)) i))
             (\i. d i + dl)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `sj:beal_sector`; `Y:I->idx->bool`;
                 `p:real^2`] BEAL_PC_READ_COST_TAP_ATOM) THEN
  ASM_SMT_TAC[beal_asym_eq; beal_asym_le; EVENTUALLY_MONO]);;

(* The last two conditions of the extension by a fresh tap, for families *)
let BEAL_STAP_EXTENSION_FRESH_FIELDS = prove
 (`!(L:beal_series) A si sj (Y:I->idx->bool) p (g:I->idx->C) dl r s d.
        beal_pc_series L /\ beal_pc_read L A r /\ beal_pc_read L A s /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        eventually
         (\i. beal_cone_env_typed
                (beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i))) si (g i))
         (FST L) /\
        (!i x y y'. x IN beal_cone_env_carrier (A i) /\ y IN Y i /\ y' IN Y i /\
                    g i (ixpair x y) = g i (ixpair x y') ==> y = y') /\
        (!i. beal_cone_sector_width si (\r. max (beal_cone_temp r p) (&0)) *
             lib_rlog(&(CARD(IMAGE (g i)
                (beal_cone_env_carrier
                   (beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i))))))) -
             beal_cone_sector_width sj (\r. max (beal_cone_temp r p) (&0)) *
             lib_rlog(&(CARD(Y i))) <= dl)
        ==> (beal_pc_read_ub L
               (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
               (beal_pc_read_left L A (\i. beal_cone_env_atom sj (Y i)) r)
               (beal_pc_read_sup
                  (beal_pc_read_left L A (\i. beal_cone_env_atom sj (Y i)) s)
                  (beal_pc_read_tap L
                     (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
                     p g))
               d
             ==> beal_pc_read_ub L A r s (\i. d i + dl)) /\
            (beal_pc_read_bound L
               (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
               (beal_pc_read_left L A (\i. beal_cone_env_atom sj (Y i)) r)
               (beal_pc_read_sup
                  (beal_pc_read_left L A (\i. beal_cone_env_atom sj (Y i)) s)
                  (beal_pc_read_tap L
                     (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
                     p g))
               d
             ==> beal_pc_read_bound L A r s (\i. d i + dl))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (A:I->beal_env)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_atom sj ((Y:I->idx->bool) i))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_prod ((A:I->beal_env) i)
                          (beal_cone_env_atom sj ((Y:I->idx->bool) i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EXTENSION_FRESH_HC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`;
    `\i:I. beal_cone_env_prod ((A:I->beal_env) i)
             (beal_cone_env_atom sj ((Y:I->idx->bool) i))`;
    `si:beal_sector`; `p:real^2`; `g:I->idx->C`]
   BEAL_STAP_EXTENSION_FRESH_HE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_EXTENSION_FRESH_HT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series) A (beal_pc_read_tap L A p (\(i:I) (x:idx). x)) /\
    beal_pc_read L (\i. beal_cone_env_atom sj ((Y:I->idx->bool) i))
      (beal_pc_read_tap L (\i. beal_cone_env_atom sj (Y i)) p
                        (\(i:I) (y:idx). y)) /\
    beal_pc_read L
      (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
      (beal_pc_read_tap L
         (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
         p (g:I->idx->C)) /\
    beal_pc_read L
      (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i)))
      (beal_pc_read_bot L
         (\i. beal_cone_env_prod (A i) (beal_cone_env_atom sj (Y i))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_TAP; BEAL_PC_READ_BOT];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_WEAKEN)) THEN
    ASM_SIMP_TAC[BEAL_PC_READ_UB_FRESH];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_BOUND_WEAKEN)) THEN
    MATCH_MP_TAC BEAL_PC_READ_BOUND_FRESH THEN
    ASM_SMT_TAC[BEAL_PC_READ_UB_BOUND]]);;

(* Attach a tap of a difference (or any function allowing recovery of the    *)
(* fresh variable given old ones)                                            *)
let BEAL_STAP_EXTENSION_FRESH_TAP = prove
 (`!(L:beal_series) A sj p si (Y:idx->bool) (g:idx->C) dl.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_env_typed
          (beal_cone_env_prod A (beal_cone_env_atom sj Y)) si g /\
        (!x y y'. x IN beal_cone_env_carrier A /\ y IN Y /\ y' IN Y /\
                  g (ixpair x y) = g (ixpair x y')
                  ==> y = y') /\
        beal_cone_sector_width si (\r. max (beal_cone_temp r p) (&0)) *
        lib_rlog (&(CARD (IMAGE g (ixprod (beal_cone_env_carrier A) Y)))) -
        beal_cone_sector_width sj (\r. max (beal_cone_temp r p) (&0)) *
        lib_rlog (&(CARD Y)) <= dl
        ==> beal_stap_extension L A
              (beal_cone_env_prod A (beal_cone_env_atom sj Y)) ixfst
              (beal_pc_read_tap L
                 (\i. beal_cone_env_prod A (beal_cone_env_atom sj Y))
                 p (\i. g))
              dl`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_stap_extension; BEAL_CONE_ENV_LOCAL_FST] THEN
  CONJ_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. (A:beal_env)`; `si:beal_sector`;
    `sj:beal_sector`; `\i:I. (Y:idx->bool)`; `p:real^2`;
    `\i:I. (g:idx->C)`; `dl:real`; `r:beal_probe`; `s:beal_probe`;
    `d:I->real`] BEAL_STAP_EXTENSION_FRESH_FIELDS) THEN
  ASM_REWRITE_TAC[beal_pc_read_left; EVENTUALLY_TRUE; BEAL_CONE_ENV_PROD;
    BEAL_CONE_ENV_ATOM] THEN
  SIMP_TAC[]);;

type_invention_error := false;;
