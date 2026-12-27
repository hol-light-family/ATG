(* ========================================================================= *)
(* The cost of raising the tap of the integer parts of complex observations  *)
(* of bounded mean square, by a Kraft bound with a geometric code of the     *)
(* integers.                                                                 *)
(*                                                                           *)
(*   beal_stap_zig n : num  (n:int)    the zigzag code of the integers       *)
(*   BEAL_STAP_ZIG_BIJ                 it is a bijection                     *)
(*   BEAL_STAP_ZIG_BOUND               it is at most 2 |n|                   *)
(*   beal_stap_charge s n              the charge of the integer n           *)
(*   BEAL_STAP_CHARGE_KRAFT            the Kraft bound for the charges       *)
(*   BEAL_STAP_CHARGE_LE               a bound for the charge of the integer *)
(*                                     part of Re z + Im z                   *)
(*   BEAL_STAP_TAP_FLOOR_BOUND         the price of the taps of rounded      *)
(*                                     complex observations                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The zigzag code of the integers (k |-> 2 k for k >= 0 and               *)
(*   -(k+1) |-> 2 k + 1) is the constant beal_stap_zig of this file, with    *)
(*   the statement that it is a bijection (BEAL_STAP_ZIG_BIJ; it is used to  *)
(*   reindex a geometric series).                                            *)
(* - The integer floor of a real x is int_of_real (floor x)                  *)
(*   (Library/floor.ml: floor is real valued). The cast of a natural or an   *)
(*   integer to the reals is & or real_of_int.                               *)
(* - Sums over a finite set t of integers are sum t f with FINITE t. The     *)
(*   mean over the carrier of an environment is the sum over the carrier     *)
(*   divided by its cardinal.                                                *)
(* - BEAL_STAP_TAP_FLOOR_BOUND: A:beal_env is one environment with finite    *)
(*   nonempty carrier, the readings are on the constant family \i. A;        *)
(*   z:idx->complex is used on the carrier only; the tapped map              *)
(*   \i x. int_of_real(floor(Re (z x) + Im (z x))) has values in the type    *)
(*   int (beal_pc_read_tap takes maps into any type); the sector is sj; the  *)
(*   bound is a constant sequence.                                           *)
(* Inputs: Beal/beal_probe_calculus_reading_laws.ml (beal_pc_read_tap,       *)
(* beal_pc_read_bound; the proof uses BEAL_PC_READ_TAP_BOUND,                *)
(* BEAL_PC_READ_BOUND_WEAKEN), Beal/beal_cone_geometry.ml (the proof uses    *)
(* BEAL_CONE_SECTOR_WIDTH_CONST, BEAL_CONE_SECTOR_MASS_POS and, through it,  *)
(* BEAL_CONE_TEMP_UP of Beal/beal_cone_sector.ml).                           *)
(* Proofs. BEAL_STAP_CHARGE_KRAFT is proved without infinite series: the     *)
(* finite sum over t is carried by the zigzag code (injective) to a sum over *)
(* an initial segment of the naturals, where                                 *)
(* (1 - q) * sum (0..N) (\k. q pow k) = 1 - q pow (SUC N).                   *)
(* Lemmas: BEAL_STAP_SWEEP_PRICE_ZIG (the two values of the zigzag code),    *)
(* BEAL_STAP_SWEEP_PRICE_INT_CASES (the two cases of an integer),            *)
(* BEAL_STAP_SWEEP_PRICE_TERM (one term of the Kraft sum).                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The zigzag code of the integers and the charge of an integer.             *)
(* ------------------------------------------------------------------------- *)

(* The zigzag code: k |-> 2 k for k >= 0, -(k+1) |-> 2 k + 1 *)
let beal_stap_zig = new_definition
 `beal_stap_zig (n:int) =
    if &0 <= n then 2 * num_of_int n else 2 * num_of_int (--n) - 1`;;

(* Lemmas: the values of the zigzag code, and the two cases of an integer *)
let BEAL_STAP_SWEEP_PRICE_ZIG = prove
 (`(!a:num. beal_stap_zig (&a) = 2 * a) /\
   (!a:num. beal_stap_zig (-- &(SUC a)) = 2 * a + 1)`,
  ASM_SMT_TAC[beal_stap_zig]);;

let BEAL_STAP_SWEEP_PRICE_INT_CASES = prove
 (`!n:int. (?a:num. n = &a) \/ (?a:num. n = -- &(SUC a))`,
  GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `a:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
  THENL [MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[num_CASES]);;

(* The zigzag code is a bijection of the integers with the naturals *)
let BEAL_STAP_ZIG_BIJ = prove
 (`(!m n. beal_stap_zig m = beal_stap_zig n ==> m = n) /\
   (!k. ?n. beal_stap_zig n = k)`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_ASSUME_TAC(SPEC `m:int` BEAL_STAP_SWEEP_PRICE_INT_CASES) THEN
    STRIP_ASSUME_TAC(SPEC `n:int` BEAL_STAP_SWEEP_PRICE_INT_CASES) THEN
    ASM_REWRITE_TAC[BEAL_STAP_SWEEP_PRICE_ZIG; INT_OF_NUM_EQ; INT_EQ_NEG2;
      SUC_INJ; INT_ARITH `(&a:int = -- &(SUC b) <=> F) /\ (-- &(SUC b):int = &a
      <=> F)`] THEN
    TRY(DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
        REWRITE_TAC[EVEN_MULT; EVEN_ADD; ARITH] THEN NO_TAC) THEN
    ARITH_TAC;
    X_GEN_TAC `k:num` THEN
    ASM_SMT_TAC[EVEN_OR_ODD; BEAL_STAP_SWEEP_PRICE_ZIG]]);;

let BEAL_STAP_ZIG_BOUND = prove
 (`!n:int. &(beal_stap_zig n) <= &2 * abs(real_of_int n)`,
  ASM_SMT_TAC[BEAL_STAP_SWEEP_PRICE_INT_CASES; BEAL_STAP_SWEEP_PRICE_ZIG]);;

let beal_stap_charge = new_definition
 `beal_stap_charge (s:real) (n:int) =
    s + (&(beal_stap_zig n) + &1) * exp(--s)`;;

let BEAL_STAP_SWEEP_PRICE_TERM = prove
 (`!s (n:int).
        exp(--(beal_stap_charge s n)) <=
        (&1 - exp(--(exp(--s)))) *
        exp(--(exp(--s))) pow (beal_stap_zig n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_stap_charge] THEN
  ABBREV_TAC `E = exp(--s)` THEN
  SUBGOAL_THEN
   `--(s + (&(beal_stap_zig n) + &1) * E) =
    --s + (&(beal_stap_zig n) * --E + --E)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_EXP_ADD; REAL_EXP_N] THEN
  ABBREV_TAC `q = exp(--E)` THEN
  SUBGOAL_THEN `&0 < q /\ q * (&1 + E) <= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    TRANS_TAC REAL_LE_TRANS `exp(--E) * exp E` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X; REAL_EXP_ADD;
      REAL_EXP_0];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `E * (p * q) = (q * E) * p`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE]);;

(* The Kraft bound: compare with the probability (1-q) q^k for k the zigzag  *)
(* code                                                                      *)
let BEAL_STAP_CHARGE_KRAFT = prove
 (`!s (t:int->bool).
        FINITE t ==> sum t (\n. exp(--(beal_stap_charge s n))) <= &1`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = exp(--(exp(--s)))` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `q < &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LT; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (t:int->bool) (\n. (&1 - q) * q pow
    (beal_stap_zig n))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; BEAL_STAP_SWEEP_PRICE_TERM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_stap_zig`; `\k:num. (&1 - q) * q pow k`; `t:int->bool`]
   SUM_IMAGE) THEN
  ANTS_TAC THENL [MESON_TAC[BEAL_STAP_ZIG_BIJ]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `IMAGE beal_stap_zig (t:int->bool)` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (0..N) (\k:num. (&1 - q) * q pow k)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_NUMSEG; IN_NUMSEG; REAL_LE_MUL;
     REAL_POW_LE];
    REWRITE_TAC[SUM_LMUL; SUM_GP_BASIC] THEN
    MP_TAC(SPECL [`q:real`; `SUC N`] REAL_POW_LE) THEN ASM_REAL_ARITH_TAC]);;

let BEAL_STAP_CHARGE_LE = prove
 (`!s z. &0 <= s
         ==> beal_stap_charge s (int_of_real(floor(Re z + Im z))) <=
             (s + &5) + norm z pow 2 * (&2 * exp(--s) pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_charge] THEN
  ABBREV_TAC `fl = floor(Re z + Im z)` THEN
  MP_TAC(SPEC `Re z + Im z` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `int_of_real fl` BEAL_STAP_ZIG_BOUND) THEN
  ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN
  MP_TAC(SPEC_ALL COMPLEX_NORM_GE_RE_IM) THEN
  ABBREV_TAC `w = norm(z:complex)` THEN
  ABBREV_TAC `E = exp(--s)` THEN
  SUBGOAL_THEN `&0 < E /\ E <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `s + (&2 * (&2 * w + &1) + &1) * E` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_RMUL];
    MP_TAC(SPEC `w * E - &1` REAL_LE_POW_2) THEN
    UNDISCH_TAC `E <= &1` THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The price of the taps of rounded complex observations.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_TAP_FLOOR_BOUND = prove
 (`!(L:beal_series) A sj (a:real) (b:real) (s:real) (z:idx->complex).
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        a <= b /\ &0 <= s /\
        beal_cone_env_typed A sj z /\
        sum (beal_cone_env_carrier A) (\x. norm (z x) pow 2) /
        &(CARD (beal_cone_env_carrier A)) <= exp s pow 2
        ==> beal_pc_read_bound L (\i. A)
              (beal_pc_read_tap L (\i. A) (beal_cone_up b)
                 (\i x. int_of_real(floor(Re (z x) + Im (z x)))))
              (beal_pc_read_tap L (\i. A) (beal_cone_up a)
                 (\i x. int_of_real(floor(Re (z x) + Im (z x)))))
              (\i. beal_cone_sector_mass sj * (b - a) * (s + &7))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_BOUND_WEAKEN THEN
  EXISTS_TAC
   `\i:I. beal_cone_sector_width sj
            (\r. max (beal_cone_temp r (beal_cone_up b) -
                      beal_cone_temp r (beal_cone_up a)) (&0)) *
          (sum (beal_cone_env_carrier A)
               (\x. beal_stap_charge s
                      (int_of_real(floor(Re (z x) + Im (z x))))) /
           &(CARD(beal_cone_env_carrier A)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `\i:I. (A:beal_env)`; `sj:beal_sector`;
      `beal_cone_up b`; `beal_cone_up a`;
      `\(i:I) (x:idx). int_of_real(floor(Re (z x) + Im (z x)))`;
      `\i:I. beal_stap_charge s`] BEAL_PC_READ_TAP_BOUND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[beal_pc_envs] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN GEN_TAC THEN REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o ISPECL [`\v:complex. int_of_real(floor(Re v + Im
        v))`] o MATCH_MP BEAL_CONE_ENV_TYPED_POST) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_STAP_CHARGE_KRAFT]];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CONE_TEMP_UP; BEAL_CONE_SECTOR_WIDTH_CONST] THEN
  UNDISCH_TAC `beal_pc_series (L:beal_series)` THEN
  REWRITE_TAC[beal_pc_series] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_ASYM_CONST_LE; REAL_ARITH `a <= b ==> max (b - a) (&0) = b
    - a`; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[BEAL_CONE_SECTOR_MASS_POS; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `C = &(CARD(beal_cone_env_carrier A))` THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  UNDISCH_TAC
   `sum (beal_cone_env_carrier A) (\x. norm ((z:idx->complex) x) pow 2) / C <=
    exp s pow 2` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum (beal_cone_env_carrier A) (\x. (s + &5) + norm
    ((z:idx->complex) x) pow 2 * (&2 * exp(--s) pow 2))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; BEAL_STAP_CHARGE_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_RMUL] THEN
  ABBREV_TAC
   `P = sum (beal_cone_env_carrier A)
            (\x. norm ((z:idx->complex) x) pow 2)` THEN
  MP_TAC(SPECL [`P:real`; `exp s pow 2 * C`; `&2 * exp(--s) pow 2`]
    REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp s * exp(--s) = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0]; ALL_TAC] THEN
  SPEC_TAC(`exp(--s)`,`V:real`) THEN SPEC_TAC(`exp s`,`U:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(U pow 2 * C) * &2 * V pow 2 = &2 * C` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REAL_ARITH_TAC);;

type_invention_error := false;;
