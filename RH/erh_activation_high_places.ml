(* ========================================================================= *)
(* Assigning places and tags at a surplus (general number field K): finite   *)
(* places above the primes of two bands, with a different tag and a          *)
(* different Frobenius rule for each band, and the weight accounting.        *)
(*                                                                           *)
(* General version of RH/rh_activation_high_places.ml (K = Q: primes as      *)
(* places of weight 1, no Galois argument).                                  *)
(*                                                                           *)
(*   ERH_ACTIVATION_HIGH_SELECT_PLACES   the places D and their tags         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml;                   *)
(* RH/erh_primes_frob.ml; RH/rh_primes_band.ml).                             *)
(*  - The number field K is k:A ring with number_field k. The set of the     *)
(*    places is a FINITE subset D of tr_arith_fin_place k and the tags are   *)
(*    tag:(A->bool)->num; the weight of a place v is                         *)
(*    tr_arith_place_weight k (INR v) and its residue prime is               *)
(*    tr_arith_fin_place_res_prime k v, so the summand of the accounting is  *)
(*    tr_arith_place_weight k (INR v) times &(tag v) times rh_primes_d_log   *)
(*    of the residue prime.                                                  *)
(*  - The Galois element g is a map A->A in group_carrier (galois_group      *)
(*    (subfield_generated k {},k) I); the identity is I. The weight of the   *)
(*    primes and the Frobenius condition are erh_primes_prime_weight k g     *)
(*    and erh_primes_is_frob k v g (RH/erh_primes_frob.ml). Bands are        *)
(*    those of RH/rh_primes_band.ml (rh_primes_band core and                 *)
(*    rh_primes_band boost); the primes of a band are                        *)
(*    rh_primes_band_primes B x and its weight is                            *)
(*    rh_primes_band_weight B x w.                                           *)
(*  - ERH_ACTIVATION_HIGH_PLACES_ACCOUNTING (the weight accounting for one   *)
(*    band) is internal.                                                     *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
needs "RH/erh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_ACTIVATION_HIGH_PLACES_ACCOUNTING = prove
 (`!(k:A ring) (B:real#real->bool) (g:A->A) (x:real) (c:real).
        number_field k /\ rh_primes_band B
        ==> FINITE {v | tr_arith_fin_place_res_prime k v IN
                        rh_primes_band_primes B x /\
                        erh_primes_is_frob k v g} /\
            sum {v | tr_arith_fin_place_res_prime k v IN
                     rh_primes_band_primes B x /\
                     erh_primes_is_frob k v g}
                (\v. tr_arith_place_weight k (INR v) *
                     (c * rh_primes_d_log (tr_arith_fin_place_res_prime k v))) =
            c * rh_primes_band_weight B x (erh_primes_prime_weight k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = rh_primes_band_primes B x` THEN
  SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_primes; RH_PRIMES_BAND_FINITE_PRIMES];
    ALL_TAC] THEN
  ABBREV_TAC `D = {v | tr_arith_fin_place_res_prime k v IN (S:num->bool) /\
                       erh_primes_is_frob (k:A ring) v g}` THEN
  SUBGOAL_THEN `FINITE (D:(A->bool)->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `D = UNIONS {erh_primes_frob_places (k:A ring) g p | p IN S}`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN
      REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM; EXISTS_IN_GSPEC;
                  ERH_PRIMES_MEM_FROB_PLACES] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_REWRITE_TAC[SET_RULE `{x:num | x IN s} = s`];
      ASM_SMT_TAC[FINITE_SUBSET;
        TR_ARITH_FIN_PLACE_FINITE_RES_PRIME; ERH_PRIMES_FROB_PLACES_SUBSET]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`tr_arith_fin_place_res_prime (k:A ring)`;
                 `\v:A->bool. tr_arith_place_weight k (INR v) *
                     (c * rh_primes_d_log (tr_arith_fin_place_res_prime k v))`;
                 `D:(A->bool)->bool`; `S:num->bool`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[rh_primes_band_weight; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{v | v IN (D:(A->bool)->bool) /\ tr_arith_fin_place_res_prime k v = p} =
    erh_primes_frob_places k g p`
  SUBST1_TAC THENL
   [EXPAND_TAC "D" THEN
    ASM_SMT_TAC[ERH_PRIMES_MEM_FROB_PLACES];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum (erh_primes_frob_places (k:A ring) g p)
        (\P. tr_arith_place_weight k (INR P) * (c * rh_primes_d_log p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[ERH_PRIMES_MEM_FROB_PLACES];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL; erh_primes_prime_weight; erh_primes_mass] THEN
  REAL_ARITH_TAC);;

let ERH_ACTIVATION_HIGH_SELECT_PLACES = prove
 (`!(k:A ring) (core:real#real->bool) (boost:real#real->bool) (g:A->A)
    (m:num) (x:real).
        number_field k /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        rh_primes_band core /\ rh_primes_band boost /\
        DISJOINT (rh_primes_band_carrier core) (rh_primes_band_carrier boost)
        ==> ?(D:(A->bool)->bool) (tag:(A->bool)->num).
              FINITE D /\ D SUBSET tr_arith_fin_place k /\
              sum D (\v. tr_arith_place_weight k (INR v) *
                         (&(tag v) *
                          rh_primes_d_log (tr_arith_fin_place_res_prime k v))) =
              &m * rh_primes_band_weight core x (erh_primes_prime_weight k g) +
              rh_primes_band_weight boost x (erh_primes_prime_weight k I) /\
              (!v. v IN D
                   ==> (tag v = m /\
                        tr_arith_fin_place_res_prime k v IN
                        rh_primes_band_primes core x /\
                        erh_primes_is_frob k v g) \/
                       (tag v = 1 /\
                        tr_arith_fin_place_res_prime k v IN
                        rh_primes_band_primes boost x /\
                        erh_primes_is_frob k v I))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Dc = {v | tr_arith_fin_place_res_prime k v IN
                        rh_primes_band_primes core x /\
                        erh_primes_is_frob (k:A ring) v g}` THEN
  ABBREV_TAC `Db = {v | tr_arith_fin_place_res_prime k v IN
                        rh_primes_band_primes boost x /\
                        erh_primes_is_frob (k:A ring) v I}` THEN
  MP_TAC(ISPECL [`k:A ring`; `core:real#real->bool`; `g:A->A`; `x:real`; `&m`]
    ERH_ACTIVATION_HIGH_PLACES_ACCOUNTING) THEN
  MP_TAC(ISPECL [`k:A ring`; `boost:real#real->bool`; `I:A->A`; `x:real`; `&1`]
    ERH_ACTIVATION_HIGH_PLACES_ACCOUNTING) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `DISJOINT (Dc:(A->bool)->bool) Db` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Dc"; "Db"] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY;
                RH_PRIMES_BAND_MEM_PRIMES] THEN
    ASM_SMT_TAC[DISJOINT];
    ALL_TAC] THEN
  EXISTS_TAC `(Dc:(A->bool)->bool) UNION Db` THEN
  EXISTS_TAC `\v:A->bool. if v IN Dc then m else 1` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Dc"; "Db"] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; erh_primes_is_frob] THEN
    MESON_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((v:A->bool) IN Dc)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM SET_TAC[]; REWRITE_TAC[REAL_MUL_LID]]];
    X_GEN_TAC `v:A->bool` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(v:A->bool) IN Dc` THEN EXPAND_TAC "Dc" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      DISJ2_TAC THEN
      SUBGOAL_THEN `~((v:A->bool) IN Dc)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(v:A->bool) IN Db` THEN EXPAND_TAC "Db" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]]);;
