(* ========================================================================= *)
(* The desired properties of a sweep place (a finite place whose residue     *)
(* prime is large, with small representatives of the residue classes modulo  *)
(* the square of the prime), and the existence of such places above every    *)
(* bound for all large rates.                                                *)
(*                                                                           *)
(* The constants and theorems (prefix beal_cal_sweep_).                      *)
(*   beal_cal_sweep_prime_ok k g v     the desired properties of the place v *)
(*   BEAL_CAL_SWEEP_PRIME_OK_LARGE, _PRIME_OK_SMALL                          *)
(*                                     its two conditions                    *)
(*   BEAL_CAL_SWEEP_PRIME_OK_HI        the first one, in the form            *)
(*                                     exp r <= exp (--r) * p (p the         *)
(*                                     residue prime, r the power            *)
(*                                     beal_rate_r g (&70000))               *)
(*   BEAL_CAL_SWEEP_PLACE_EXISTS       a place with residue prime above x    *)
(*                                     and at most &2 * x                    *)
(*   BEAL_CAL_SWEEP_SCALE_GAP          &6 * beal_rate_r g (&70000) <=        *)
(*                                     beal_rate_r g (&490000)               *)
(*   BEAL_CAL_SWEEP_PRIME_EXISTS       the existence of the sweep places     *)
(*   BEAL_CAL_SWEEP_BASIS              the chosen basis is a basis           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Generic in the field: k:K ring with number_field k. A finite place is   *)
(*   v IN tr_arith_fin_place k (Tensor/tr_arith_place_defs.ml) and its       *)
(*   residue prime is tr_arith_fin_place_res_prime k v : num.                *)
(* - beal_cal_sweep_prime_ok is the conjunction of its two conditions, with  *)
(*   one theorem for each. The ring of the integers modulo n is              *)
(*   beal_residue_mod_o k n and a residue class is X IN ring_carrier         *)
(*   (beal_residue_mod_o k n) (Beal/beal_residue.ml); an embedding of K into *)
(*   the complex numbers is sg IN complex_embeddings k.                      *)
(* - The chosen integral basis is, as in                                     *)
(*   Beal/beal_scaled_model_construction.ml, the term                        *)
(*     @w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)      *)
(*                    (extension_degree (subfield_generated k {},k) I) w     *)
(*   with the index set {i | i < extension_degree ..}: no constant. It is a  *)
(*   basis for a number field (BEAL_CAL_SWEEP_BASIS, from                    *)
(*   RING_OF_INTEGERS_FREE). The representative of a residue class X in      *)
(*   this basis is beal_residue_mod_o_rep k d w n X with this d and w.       *)
(*   Beal/beal_calibration_sweep_instantiate.ml (the tile noise) must use    *)
(*   the same term.                                                          *)
(* - For all large rates g is ?g0. !g. beal_rate_le g0 g ==> ..; the power   *)
(*   n of the rate g is beal_rate_r g (&n).                                  *)
(* Inputs: Beal/beal_calibration_sweep_setup.ml (nothing of it is used       *)
(* here), Beal/beal_residue.ml, Beal/beal_residue_norm.ml                    *)
(* (beal_residue_mod_o_rep, beal_residue_mod_o_rep_constant,                 *)
(* BEAL_RESIDUE_MOD_O_NORM_REP_LE); Tensor/tr_arith_place_padic.ml (a place  *)
(* above every prime), Bertrand's postulate (BERTRAND of 100/bertrand.ml)    *)
(* and TR_ARITH_P_PLACES_NONEMPTY (Tensor/tr_arith_place_below.ml).          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_sweep_setup.ml";;
needs "Beal/beal_residue.ml";;
needs "Beal/beal_residue_norm.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The chosen integral basis is a basis *)
let BEAL_CAL_SWEEP_BASIS = prove
 (`!k:K ring.
        number_field k
        ==> free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
              (extension_degree (subfield_generated k {},k) I)
              (@w. free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w)`,
  ASM_SMT_TAC[RING_OF_INTEGERS_FREE]);;

(* ------------------------------------------------------------------------- *)
(* Desired properties of a sweep place.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_cal_sweep_prime_ok = new_definition
 `beal_cal_sweep_prime_ok (k:K ring) (g:beal_rate) (v:K->bool) <=>
    exp (&2 * beal_rate_r g (&70000)) <=
    &(tr_arith_fin_place_res_prime k v) /\
    (!sg X. sg IN complex_embeddings k /\
            X IN ring_carrier
                   (beal_residue_mod_o k
                      (tr_arith_fin_place_res_prime k v EXP 2))
            ==> norm(sg (beal_residue_mod_o_rep k
                           (extension_degree (subfield_generated k {},k) I)
                           (@w. free_basis (integer_ring,ring_of_integers k)
                                  (ring_of_int k)
                                  (extension_degree
                                     (subfield_generated k {},k) I) w)
                           (tr_arith_fin_place_res_prime k v EXP 2) X)) <=
                exp (beal_rate_r g (&490000)))`;;

let BEAL_CAL_SWEEP_PRIME_OK_LARGE = prove
 (`!(k:K ring) g v.
        beal_cal_sweep_prime_ok k g v
        ==> exp (&2 * beal_rate_r g (&70000)) <=
            &(tr_arith_fin_place_res_prime k v)`,
  ASM_SMT_TAC[beal_cal_sweep_prime_ok]);;

let BEAL_CAL_SWEEP_PRIME_OK_SMALL = prove
 (`!(k:K ring) g v.
        beal_cal_sweep_prime_ok k g v
        ==> (!sg X. sg IN complex_embeddings k /\
                    X IN ring_carrier
                           (beal_residue_mod_o k
                              (tr_arith_fin_place_res_prime k v EXP 2))
                    ==> norm(sg (beal_residue_mod_o_rep k
                                   (extension_degree
                                      (subfield_generated k {},k) I)
                                   (@w. free_basis
                                          (integer_ring,ring_of_integers k)
                                          (ring_of_int k)
                                          (extension_degree
                                             (subfield_generated k {},k) I) w)
                                   (tr_arith_fin_place_res_prime k v EXP 2)
                                   X)) <=
                        exp (beal_rate_r g (&490000)))`,
  ASM_SMT_TAC[beal_cal_sweep_prime_ok]);;

let BEAL_CAL_SWEEP_PRIME_OK_HI = prove
 (`!(k:K ring) g v.
        beal_cal_sweep_prime_ok k g v
        ==> exp (beal_rate_r g (&70000)) <=
            exp (--(beal_rate_r g (&70000))) *
            &(tr_arith_fin_place_res_prime k v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_CAL_SWEEP_PRIME_OK_LARGE) THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `exp (--(beal_rate_r g (&70000))) * exp (&2 * beal_rate_r g (&70000))` THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_LMUL; REAL_EXP_POS_LE]);;

let BEAL_CAL_SWEEP_PLACE_EXISTS = prove
 (`!(k:K ring) x.
        number_field k /\ &1 <= x
        ==> ?v. v IN tr_arith_fin_place k /\
                x < &(tr_arith_fin_place_res_prime k v) /\
                &(tr_arith_fin_place_res_prime k v) <= &2 * x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `x:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BERTRAND) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] TR_ARITH_P_PLACES_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; tr_arith_p_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let BEAL_CAL_SWEEP_SCALE_GAP = prove
 (`!g. &6 * beal_rate_r g (&70000) <= beal_rate_r g (&490000)`,
  GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `beal_rate_r g (&1) * beal_rate_r g (&70000)` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; BEAL_RATE_R_POS; BEAL_RATE_BIG; BEAL_RATE_R_ADD;
    BEAL_RATE_R_MONOTONE]);;

let BEAL_CAL_SWEEP_PRIME_EXISTS = prove
 (`!(k:K ring) (N:num).
        number_field k
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> ?v. v IN tr_arith_fin_place k /\
                             N < tr_arith_fin_place_res_prime k v /\
                             beal_cal_sweep_prime_ok k g v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CAL_SWEEP_BASIS) THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  ABBREV_TAC
   `w = @w. free_basis (integer_ring,ring_of_integers (k:K ring))
                       (ring_of_int k) d w` THEN
  ABBREV_TAC `C = beal_residue_mod_o_rep_constant (k:K ring) d w` THEN
  MP_TAC(SPEC `&N + &4 * C` BEAL_RATE_BIG_R) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC `E = exp(&2 * beal_rate_r g (&70000))` THEN
  SUBGOAL_THEN `&1 <= E /\ &N <= E /\ &4 * C <= E` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; BEAL_RATE_R_MONOTONE; BEAL_RESIDUE_MOD_O_REP_CONSTANT_NONNEG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:K ring`; `E:real`] BEAL_CAL_SWEEP_PLACE_EXISTS) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:K->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_sweep_prime_ok] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `C * &(p EXP 2)` THEN CONJ_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC BEAL_RESIDUE_MOD_O_NORM_REP_LE THEN
    ASM_SIMP_TAC[EXP_EQ_0] THEN CONJ_TAC THENL
     [DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `E * E pow 2` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `C * (&2 * E) pow 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; BEAL_RESIDUE_MOD_O_REP_CONSTANT_NONNEG];
      REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC(REAL_ARITH
       `(&4 * C) * e2 <= E * e2 ==> C * &4 * e2 <= E * e2`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_POW_2]];
    ASM_SMT_TAC[REAL_EXP_N; REAL_EXP_ADD; REAL_EXP_MONO_LE; BEAL_CAL_SWEEP_SCALE_GAP]]);;

type_invention_error := false;;
