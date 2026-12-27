(* ========================================================================= *)
(* Covers: beal_prof_covers q s says that the set s of frequencies contains  *)
(* every positive frequency up to a power of q.                              *)
(*                                                                           *)
(* Encoding. The integer powers are q zpow k (real_zpow of the core), the    *)
(* natural powers q pow n. The preimage of s under r |-> a * r is            *)
(* {r | a * r IN s}; the half-open interval from a to b is written out:      *)
(* {r | a <= r /\ r < b}. Bands are bi with the set beal_band_set bi         *)
(* (BEAL_BAND_COVERS).                                                       *)
(* Inputs: Beal/beal_profile_band.ml and through it Beal/beal_band.ml        *)
(* (beal_band_set, beal_band_lo, beal_band_hi) and                           *)
(* Beal/beal_profile_radial.ml (beal_prof_is_band).                          *)
(* Proofs. BEAL_PROF_COVERS_ICO: the exponent is minus the floor of          *)
(* log(r / a) / log q, compared through LOG_ZPOW and the monotonicity of     *)
(* log.                                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_band.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Every positive frequency is in the set up to a power of q *)
let beal_prof_covers = new_definition
 `beal_prof_covers (q:real) (s:real->bool) <=>
    !r. &0 < r ==> ?k:int. q zpow k * r IN s`;;

let BEAL_PROF_COVERS_MONO = prove
 (`!q s s'. beal_prof_covers q s /\ s SUBSET s' ==> beal_prof_covers q s'`,
  REWRITE_TAC[beal_prof_covers; SUBSET] THEN MESON_TAC[]);;

let BEAL_PROF_COVERS_DILATE = prove
 (`!q s a. beal_prof_covers q s /\ &0 < a
           ==> beal_prof_covers q {r | a * r IN s}`,
  REWRITE_TAC[beal_prof_covers; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_LT_MUL]);;

let BEAL_PROF_COVERS_ICO = prove
 (`!q a. &1 < q /\ &0 < a
         ==> beal_prof_covers q {r | a <= r /\ r < q * a}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_prof_covers; IN_ELIM_THM] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < q /\ &0 < log q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `m = floor((log r - log a) / log q)` THEN
  EXISTS_TAC `--(int_of_real m)` THEN
  SUBGOAL_THEN `real_of_int(int_of_real m) = m` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m * log q <= log r - log a /\ log r - log a < (m + &1) * log q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FLOOR; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM LOG_MONO_LE; REAL_LT_MUL; LOG_MUL; LOG_ZPOW;
      int_neg_th; REAL_ZPOW_LT] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM LOG_MONO_LT; REAL_LT_MUL; LOG_MUL; LOG_ZPOW;
      int_neg_th; REAL_ZPOW_LT] THEN
    ASM_REAL_ARITH_TAC]);;

let BEAL_BAND_COVERS = prove
 (`!bi q. &1 < q /\ q * beal_band_lo bi <= beal_band_hi bi
          ==> beal_prof_covers q (beal_band_set bi)`,
  ASM_SMT_TAC[BEAL_PROF_COVERS_MONO; BEAL_PROF_COVERS_ICO; BEAL_BAND_POS;
    BEAL_BAND_MEM_IFF]);;

let BEAL_PROF_COVERS_FINITE_TAIL = prove
 (`!q s. beal_prof_covers q s /\ &1 < q /\ beal_prof_is_band s
         ==> ?A. &0 < A /\
                 !D. ?N. !r. r IN real_interval[A,D]
                             ==> ?n. n < N /\ r / q pow n IN s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_IS_BAND_COMPACT_RANGE) THEN
  REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `u + &1` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `D:real` THEN
  MP_TAC(SPECL [`q:real`; `D / l:real`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r /\ &0 < q` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `beal_prof_covers q s` THEN REWRITE_TAC[beal_prof_covers] THEN
  DISCH_THEN(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q zpow k * r`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?n. k:int = -- &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `k:int <= &0` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`q:real`; `&0:int`; `k:int`] REAL_ZPOW_MONO) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; INT_LT_IMP_LE; REAL_ZPOW_0] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `r <= q zpow k * r` MP_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REAL_ARITH_TAC];
      MP_TAC(SPEC `--k:int` INT_OF_NUM_EXISTS) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_ZPOW_POW]) THEN
  EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `l * q pow n <= r` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `q pow N * l <= q pow n * l` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_MONO];
    ASM_REAL_ARITH_TAC]);;

type_invention_error := false;;
