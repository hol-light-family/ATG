(* ========================================================================= *)
(* Seed payload basics, for a general number field K: passing to a larger    *)
(* uniform constant, and pulling the payload along a projection respecting   *)
(* centered views. General version of RH/rh_resonance_seed_basic.ml          *)
(* (K = Q).                                                                  *)
(*                                                                           *)
(*   ERH_RESONANCE_SEED_BANK_VALID_AT_MONO  a larger constant C              *)
(*   ERH_RESONANCE_SEED_BANK_VALID_AT_PULL  the pulled bank                  *)
(*                                                                           *)
(* Encoding: seed banks, erh_resonance_seed_bank_valid_at and                *)
(* erh_resonance_seed_bank_pull are those of RH/erh_resonance_seed_bank.ml   *)
(* (number field kh:A ring, n lanes, output signal out, phantom types        *)
(* (kty:K->bool) (bty:B->bool) for the fields and spectral algebras of the   *)
(* last two conditions). The logarithm of m is log(&m). In                   *)
(* ERH_RESONANCE_SEED_BANK_VALID_AT_PULL the map is f:idx->idx with f        *)
(* mapping the carrier of V' into the carrier of V, and the output signal    *)
(* of the pulled bank is \i e. out i (f e). Both theorems assume             *)
(* number_field kh.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_resonance_seed_bank.ml";;
needs "RH/erh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ERH_RESONANCE_SEED_BANK_VALID_AT_MONO = prove
 (`!(kh:A ring) n (S:(A)erh_resonance_seed_bank) q m C C' Z (V:(real^2)view)
    out (kty:K->bool) (bty:B->bool).
        number_field kh /\
        erh_resonance_seed_bank_valid_at kh n S q m C Z V out kty bty /\
        1 <= m /\ &1 <= log(&m) /\ C <= C'
        ==> erh_resonance_seed_bank_valid_at kh n S q m C' Z V out kty bty`,
  ASM_SMT_TAC[erh_resonance_seed_bank_valid_at; REAL_POW_MONO; LE_EXP;
    REAL_LE_TRANS; LE_TRANS; ERH_WIDTH_LE_MONO]);;

let ERH_RESONANCE_SEED_BANK_VALID_AT_PULL = prove
 (`!(kh:A ring) n (S:(A)erh_resonance_seed_bank) q m C Z (V:(real^2)view)
    (V':(real^2)view) (f:idx->idx) out (kty:K->bool) (bty:B->bool).
        number_field kh /\
        erh_resonance_seed_bank_valid_at kh n S q m C Z V out kty bty /\
        (!e. e IN rh_view_carrier V' ==> f e IN rh_view_carrier V) /\
        rh_view_le (rh_view_comap (rh_view_carrier V') (rh_view_center V) f)
                   (rh_view_center V')
        ==> erh_resonance_seed_bank_valid_at kh n
              (erh_resonance_seed_bank_pull S f) q m C Z V'
              (\i e. out i (f e)) kty bty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_le (rh_view_comap (rh_view_carrier (V':(real^2)view)) V f)
               (rh_view_center V')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER];
    ALL_TAC] THEN
  UNDISCH_TAC `erh_resonance_seed_bank_valid_at (kh:A ring) n S q m C Z V out
                 (kty:K->bool) (bty:B->bool)` THEN
  REWRITE_TAC[erh_resonance_seed_bank_valid_at] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_RESONANCE_SEED_BANK_PULL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[erh_resonance_seed_bank_pull; erh_resonance_seed_bank_big_m;
    erh_resonance_seed_bank_big_x; erh_resonance_seed_bank_big_w;
    erh_resonance_seed_bank_key; erh_resonance_seed_bank_ix;
    erh_resonance_seed_bank_iy; erh_resonance_seed_bank_iw;
    erh_resonance_seed_bank_ux; erh_resonance_seed_bank_uy;
    erh_resonance_seed_bank_x; erh_resonance_seed_bank_y;
    erh_resonance_seed_bank_w; erh_resonance_seed_bank_perm] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL_CENTER THEN
    EXISTS_TAC `V:(real^2)view` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL_CENTER THEN
    EXISTS_TAC `V:(real^2)view` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_PULL_CENTER THEN
    EXISTS_TAC `V:(real^2)view` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_PULL_CENTER THEN
    EXISTS_TAC `V:(real^2)view` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RH_RESONANCE_SCRAMBLE_APPLY];
    ALL_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`k:K ring`; `A:B ring`; `alg:K->B`;
                  `spec:num->B->momentum->bool`; `red:A->K`;
                  `rh_core_test_project (ph:(idx->K)->B) f`] th) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ERH_CORE_TEST_PROJECT; RH_CORE_TEST_AVAILABLE_PROJECT];
      DISCH_THEN(MP_TAC o SPECL [`i:idx`; `j:num`; `P:momentum`]) THEN
      ASM_REWRITE_TAC[ERH_CORE_TEST_PROJECT_EVAL]] THEN NO_TAC));;
