(* ========================================================================= *)
(* Functions of sectors that are additive under splitting a sector in two,   *)
(* the mass as the first example, and the comparison principle: a            *)
(* nonnegative additive function below g is bounded by the limit of g along  *)
(* larger and larger sectors.                                                *)
(*                                                                           *)
(*   beal_lm_bose_impl_angular f       f is additive under splitting         *)
(*   BEAL_LM_BOSE_IMPL_ANGULAR_SUB     differences                           *)
(*   BEAL_LM_BOSE_IMPL_ANGULAR_MASS    the mass is additive                  *)
(*   BEAL_LM_BOSE_IMPL_EVENTUALLY_SPLIT                                      *)
(*                                     every sufficiently large sector can   *)
(*                                     be split around a given one           *)
(*   BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO                                 *)
(*                                     the comparison principle              *)
(*   BEAL_LM_BOSE_IMPL_TENDS_MASS      the mass tends to 1                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Sectors are the type beal_sector, with the names si, sj, sk, sd, se; a  *)
(*   split is beal_cone_sector_split si sj sk                                *)
(*   (Beal/beal_probe_calculus_sector.ml), the mass is                       *)
(*   beal_cone_sector_mass, the order of sectors is beal_cone_sector_le.     *)
(* - Limits along larger and larger sectors are limits of the net            *)
(*       beal_nets_at_top (:beal_sector) beal_cone_sector_le                 *)
(*   (beal_nets_at_top of Beal/beal_lib_nets.ml; no new constant; every file *)
(*   that uses it writes this term). The set of all sectors is directed      *)
(*   (BEAL_LM_BOSE_IMPL_SECTOR_DIRECTED), so                                 *)
(*   eventually P is ?s0. !s. beal_cone_sector_le s0 s ==> P s               *)
(*   (BEAL_LM_BOSE_IMPL_EVENTUALLY_SECTOR) and the net is not trivial        *)
(*   (BEAL_LM_BOSE_IMPL_SECTOR_AT_TOP_NONTRIVIAL: limits along it are        *)
(*   unique).                                                                *)
(* No statement needs a typing hypothesis (sectors are a type).              *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_geometry.ml (BEAL_CONE_SECTOR_MASS_MONO,           *)
(* _MASS_LE_ONE, _MASS_EQ, the slope measure) and through it                 *)
(* Beal/beal_cone_sector.ml (beal_cone_sector_mass, beal_cone_sector_le);    *)
(* Beal/beal_probe_calculus_sector.ml (beal_cone_sector_split);              *)
(* Beal/beal_lib_nets.ml (beal_nets_at_top, beal_nets_directed).             *)
(* BEAL_LM_BOSE_IMPL_ANGULAR_MASS and BEAL_LM_BOSE_IMPL_TENDS_MASS use the   *)
(* closed formula BEAL_CONE_SECTOR_MASS_EQ and BEAL_CONE_SLOPE_VOL_LIMIT.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_geometry.ml";;
needs "Beal/beal_probe_calculus_sector.ml";;
needs "Beal/beal_lib_nets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sector additivity.                                                        *)
(* ------------------------------------------------------------------------- *)

let beal_lm_bose_impl_angular = new_definition
 `beal_lm_bose_impl_angular (f:beal_sector->real) <=>
    !si sj sk. beal_cone_sector_split si sj sk ==> f si = f sj + f sk`;;

let BEAL_LM_BOSE_IMPL_ANGULAR_SUB = prove
 (`!f g. beal_lm_bose_impl_angular f /\ beal_lm_bose_impl_angular g
         ==> beal_lm_bose_impl_angular (\si. f si - g si)`,
  REWRITE_TAC[beal_lm_bose_impl_angular] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    SPECL [`si:beal_sector`; `sj:beal_sector`; `sk:beal_sector`])) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let BEAL_LM_BOSE_IMPL_ANGULAR_MASS = prove
 (`beal_lm_bose_impl_angular beal_cone_sector_mass`,
  REWRITE_TAC[beal_lm_bose_impl_angular; beal_cone_sector_split;
              BEAL_CONE_SECTOR_MASS_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The net of the sectors.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_SECTOR_DIRECTED = prove
 (`beal_nets_directed (:beal_sector) beal_cone_sector_le`,
  REWRITE_TAC[beal_nets_directed; IN_UNIV; UNIV_NOT_EMPTY] THEN CONJ_TAC THENL
   [MESON_TAC[BEAL_CONE_SECTOR_LE_TRANS];
    MESON_TAC[BEAL_CONE_SECTOR_LE_SUP_LEFT; BEAL_CONE_SECTOR_LE_SUP_RIGHT]]);;

let BEAL_LM_BOSE_IMPL_EVENTUALLY_SECTOR = prove
 (`!p. eventually p (beal_nets_at_top (:beal_sector) beal_cone_sector_le) <=>
       ?s0. !si. beal_cone_sector_le s0 si ==> p si`,
  SIMP_TAC[BEAL_NETS_EVENTUALLY_AT_TOP; BEAL_LM_BOSE_IMPL_SECTOR_DIRECTED;
           IN_UNIV]);;

let BEAL_LM_BOSE_IMPL_SECTOR_AT_TOP_NONTRIVIAL = prove
 (`~trivial_limit (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`,
  SIMP_TAC[BEAL_NETS_TRIVIAL_LIMIT_AT_TOP;
           BEAL_LM_BOSE_IMPL_SECTOR_DIRECTED]);;

(* ------------------------------------------------------------------------- *)
(* Large sectors.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Every sufficiently large sector can be split around si *)
let BEAL_LM_BOSE_IMPL_EVENTUALLY_SPLIT = prove
 (`!si. eventually
          (\sd. ?sj sk se. beal_cone_sector_split sd sj se /\
                           beal_cone_sector_split se si sk)
          (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`,
  GEN_TAC THEN REWRITE_TAC[BEAL_LM_BOSE_IMPL_EVENTUALLY_SECTOR] THEN
  EXISTS_TAC `beal_cone_sector_mk (beal_cone_sector_lo si - &1)
                                  (beal_cone_sector_hi si + &1)` THEN
  X_GEN_TAC `sd:beal_sector` THEN REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN
  MP_TAC(SPEC `si:beal_sector` BEAL_CONE_SECTOR_LT) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`beal_cone_sector_lo si - &1`; `beal_cone_sector_hi si + &1`]
    BEAL_CONE_SECTOR_MK) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_sector_mk (beal_cone_sector_lo sd) (beal_cone_sector_lo si)`;
    `beal_cone_sector_mk (beal_cone_sector_hi si) (beal_cone_sector_hi sd)`;
    `beal_cone_sector_mk (beal_cone_sector_lo si) (beal_cone_sector_hi sd)`] THEN
  REWRITE_TAC[beal_cone_sector_split] THEN
  MP_TAC(SPECL [`beal_cone_sector_lo sd`; `beal_cone_sector_lo si`]
    BEAL_CONE_SECTOR_MK) THEN
  MP_TAC(SPECL [`beal_cone_sector_hi si`; `beal_cone_sector_hi sd`]
    BEAL_CONE_SECTOR_MK) THEN
  MP_TAC(SPECL [`beal_cone_sector_lo si`; `beal_cone_sector_hi sd`]
    BEAL_CONE_SECTOR_MK) THEN
  REPEAT(ANTS_TAC THENL
   [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])]));;

let BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO = prove
 (`!f g b si.
        beal_lm_bose_impl_angular f /\
        (!sj. &0 <= f sj) /\ (!sj. f sj <= g sj) /\
        (g ---> b) (beal_nets_at_top (:beal_sector) beal_cone_sector_le)
        ==> f si <= b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `beal_nets_at_top (:beal_sector) beal_cone_sector_le`
    REALLIM_LBOUND) THEN
  EXISTS_TAC `g:beal_sector->real` THEN
  ASM_REWRITE_TAC[BEAL_LM_BOSE_IMPL_SECTOR_AT_TOP_NONTRIVIAL] THEN
  MP_TAC(SPEC `si:beal_sector` BEAL_LM_BOSE_IMPL_EVENTUALLY_SPLIT) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `sd:beal_sector` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sj:beal_sector` (X_CHOOSE_THEN `sk:beal_sector`
   (X_CHOOSE_THEN `se:beal_sector` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `beal_lm_bose_impl_angular f` THEN
  REWRITE_TAC[beal_lm_bose_impl_angular] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`sd:beal_sector`; `sj:beal_sector`; `se:beal_sector`] th) THEN
    MP_TAC(SPECL [`se:beal_sector`; `si:beal_sector`; `sk:beal_sector`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `sd:beal_sector`
   (ASSUME `!sj:beal_sector. (f:beal_sector->real) sj <= g sj`)) THEN
  MP_TAC(SPEC `sj:beal_sector`
   (ASSUME `!sj:beal_sector. &0 <= (f:beal_sector->real) sj`)) THEN
  MP_TAC(SPEC `sk:beal_sector`
   (ASSUME `!sj:beal_sector. &0 <= (f:beal_sector->real) sj`)) THEN
  REAL_ARITH_TAC);;

let BEAL_LM_BOSE_IMPL_TENDS_MASS = prove
 (`(beal_cone_sector_mass ---> &1)
   (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`,
  REWRITE_TAC[tendsto_real; BEAL_LM_BOSE_IMPL_EVENTUALLY_SECTOR] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC BEAL_CONE_SLOPE_VOL_LIMIT THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[LE_ADD] THEN DISCH_TAC THEN
  EXISTS_TAC `beal_cone_sector_mk (-- &(N + 1)) (&(N + 1))` THEN
  X_GEN_TAC `si:beal_sector` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_sector_mass (beal_cone_sector_mk (-- &(N + 1)) (&(N + 1))) =
    &2 * (&(N + 1) / (&2 * sqrt(&1 + &(N + 1) pow 2)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_CONE_SECTOR_MASS_EQ] THEN
    MP_TAC(SPECL [`-- &(N + 1)`; `&(N + 1)`] BEAL_CONE_SECTOR_MK) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_ARITH `(--x) pow 2 = x pow 2`; real_div;
                REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `si:beal_sector` BEAL_CONE_SECTOR_MASS_LE_ONE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_SECTOR_MASS_MONO) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
