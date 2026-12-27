(* ------------------------------------------------------------------------- *)
(* Lengths and recognizer costs of the codecs of the diagonal host (pid,     *)
(* pin, header, cables, invocations), and the cost of reading the pid of a   *)
(* hypercube neighbour.                                                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml and             *)
(* Tensor/tr_tensor_diagonal_host.ml):                                       *)
(* - The width w is universally quantified.                                  *)
(* - The recognizer bounds stated at a multiple of the scale (pin, header,   *)
(*   cables, invocations) assume the validity tr_tensor_diagonal_scale s     *)
(*   (the bounds need T large). The length statements and the pid            *)
(*   recognizer need no validity.                                            *)
(* - TR_TENSOR_DIAGONAL_SCALE_EASY_NEIGHBOR takes an explicit situation      *)
(*   carrier U (any type X); the flipped coordinate i is a number below L.   *)
(*   No typing of the pids p x is needed.                                    *)
(* - TR_TENSOR_DIAGONAL_SCALE_FAST_PID_CODEC, _FAST_PIN_CODEC and            *)
(*   _FAST_CABLES_CODEC are internal (used only in this file).               *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_host.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bounds on the scale, by hand (DIAG_BOUND_TAC is not used here).           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HCOD_T_GE_1 = prove
 (`!s. tr_tensor_diagonal_scale s ==> 1 <= tr_tensor_diagonal_scale_T s`,
  MESON_TAC[TR_TENSOR_DIAGONAL_SCALE_T_POS; ARITH_RULE `0 < t <=> 1 <= t`]);;

let TR_TENSOR_DIAGONAL_HCOD_B_GE = prove
 (`!s i. tr_tensor_diagonal_scale s ==> 2 EXP i <= tr_tensor_diagonal_scale_B s i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_B; LE_EXP; ARITH_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HCOD_T_GE_1; LE_MULT2]);;

let TR_TENSOR_DIAGONAL_HCOD_POLY = prove
 (`!x n. 2 <= x /\ 5 <= n ==> 16 * x <= x EXP n`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `x EXP 5` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x EXP 5 = x EXP 4 * x` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `5 = 4 + 1`; EXP_ADD; EXP_1]; ALL_TAC] THEN
    MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
    TRANS_TAC LE_TRANS `2 EXP 4` THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_HCOD_EXP_DOUBLE = prove
 (`!x m n. 2 <= x /\ m < n ==> 2 * x EXP m <= x EXP n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x EXP n = x EXP (n - m) * x EXP m` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
  TRANS_TAC LE_TRANS `x:num` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN ASM_SMT_TAC[LE_EXP]);;

let TR_TENSOR_DIAGONAL_HCOD_X = prove
 (`!s. tr_tensor_diagonal_scale s ==> 2 <= tr_tensor_diagonal_scale_L s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_L] THEN
  TRANS_TAC LE_TRANS `2 EXP 1000000` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HCOD_B_GE] THEN
  TRANS_TAC LE_TRANS `2 EXP 1` THEN CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV]);;

let TR_TENSOR_DIAGONAL_HCOD_B_POW = prove
 (`!s k. tr_tensor_diagonal_scale_B s (1000000 * k) = tr_tensor_diagonal_scale_L s EXP k`,
  REWRITE_TAC[tr_tensor_diagonal_scale_L; TR_TENSOR_DIAGONAL_SCALE_B_MUL]);;

let TR_TENSOR_DIAGONAL_HCOD_D = prove
 (`!s. tr_tensor_diagonal_scale_D s = 2 EXP (2 * tr_tensor_diagonal_scale_L s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_D; tr_tensor_diagonal_scale_N; EXP_EXP]);;

let TR_TENSOR_DIAGONAL_HCOD_CLOG2_PIN = prove
 (`!s. tr_tensor_diagonal_clog2 (tr_tensor_diagonal_scale_D s + 1) <= 2 * tr_tensor_diagonal_scale_L s + 1`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_CLOG2; TR_TENSOR_DIAGONAL_HCOD_D; EXP_ADD; EXP_EQ_0]);;

let TR_TENSOR_DIAGONAL_HCOD_WORD_IDX = prove
 (`!Ix:B->bool. tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_word Ix) = Ix`,
  REWRITE_TAC[tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_HCOD_CODECS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool
                                   (tr_tensor_diagonal_scale_pin_codec s))`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS]);;

let TR_TENSOR_DIAGONAL_HCOD_IDX = prove
 (`!c:diagonal_codec. tr_tensor_diagonal_codec c ==> FINITE (tr_tensor_diagonal_codec_idx c)`,
  SIMP_TAC[tr_tensor_diagonal_codec]);;

(* ------------------------------------------------------------------------- *)
(* Lengths.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SCALE_PID_LEN = prove
 (`!s. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pid_codec s) =
       tr_tensor_diagonal_scale_L s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_pid_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_WORD; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SCALE_PIN_LEN = prove
 (`!s. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pin_codec s) <=
       2 * tr_tensor_diagonal_scale_L s + 1`,
  REWRITE_TAC[tr_tensor_diagonal_scale_pin_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_FIN;
              TR_TENSOR_DIAGONAL_HCOD_CLOG2_PIN]);;

let TR_TENSOR_DIAGONAL_SCALE_HEADER_LEN = prove
 (`!s. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_header_codec s) <=
       3 * tr_tensor_diagonal_scale_L s + 2`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_header_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD;
    TR_TENSOR_DIAGONAL_HCOD_IDX; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
    TR_TENSOR_DIAGONAL_HCOD_CODECS; TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_SCALE_PID_LEN;
    TR_TENSOR_DIAGONAL_CODEC_LEN_BOOL; TR_TENSOR_DIAGONAL_SCALE_PIN_LEN]);;

let TR_TENSOR_DIAGONAL_SCALE_CABLES_LEN = prove
 (`!s. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_cables_codec s) =
       tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`,
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_cables_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_PI;
    FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_HCOD_WORD_IDX; TR_TENSOR_DIAGONAL_CODEC_LEN_WORD;
    CARD_NUMSEG_LT; NSUM_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Recognizers.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SCALE_FAST_PID_CODEC = prove
 (`!s w. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_scale_pid_codec s) w
           (tr_tensor_diagonal_scale_L s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_pid_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_WORD;
    FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SCALE_FAST_PIN_CODEC = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_scale_pin_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 8))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_pin_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `(tr_tensor_diagonal_clog2 (tr_tensor_diagonal_scale_D s + 1) + 3) * 3` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_FIN; ARITH_RULE `10 EXP 8 = 1000000 * 100`;
    TR_TENSOR_DIAGONAL_HCOD_B_POW] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HCOD_CLOG2_PIN; TR_TENSOR_DIAGONAL_HCOD_POLY;
    TR_TENSOR_DIAGONAL_HCOD_X]);;

let TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_scale_header_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 9))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_header_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_L s + (1 + tr_tensor_diagonal_scale_B s (10 EXP 8) + 1) + 1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
     TR_TENSOR_DIAGONAL_HCOD_CODECS; TR_TENSOR_DIAGONAL_SCALE_FAST_PID_CODEC;
     TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL;
     TR_TENSOR_DIAGONAL_SCALE_FAST_PIN_CODEC];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `10 EXP 8 = 1000000 * 100 /\ 10 EXP 9 = 1000000 * 1000`;
              TR_TENSOR_DIAGONAL_HCOD_B_POW] THEN
  MP_TAC(SPECL [`tr_tensor_diagonal_scale_L s`; `100`] TR_TENSOR_DIAGONAL_HCOD_POLY) THEN
  MP_TAC(SPECL [`tr_tensor_diagonal_scale_L s`; `100`; `1000`] TR_TENSOR_DIAGONAL_HCOD_EXP_DOUBLE) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HCOD_X]);;

let TR_TENSOR_DIAGONAL_SCALE_FAST_CABLES_CODEC = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_scale_cables_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 8))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_cables_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `CARD {i:num | i < tr_tensor_diagonal_scale_L s} * (tr_tensor_diagonal_scale_n s + 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PI THEN ASM_SMT_TAC[FINITE_NUMSEG_LT;
     TR_TENSOR_DIAGONAL_CODEC_WORD; TR_TENSOR_DIAGONAL_CODEC_FAST_WORD; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[CARD_NUMSEG_LT; TR_TENSOR_DIAGONAL_SCALE_B_ADD; GSYM tr_tensor_diagonal_scale_n;
    ARITH_RULE `10 EXP 8 = 1000000 * 100`; TR_TENSOR_DIAGONAL_HCOD_B_POW] THEN
  MP_TAC(SPECL [`tr_tensor_diagonal_scale_L s`; `100`] TR_TENSOR_DIAGONAL_HCOD_POLY) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HCOD_X) THEN ASM_REWRITE_TAC[ARITH] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_n s`,`n:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_L s`,`x:num`) THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `n * (2 * x)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `x * 1 <= x * n` MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ARITH_TAC];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_SCALE_FAST_INVOC_CODEC = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_scale_invoc_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 9))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_invoc_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 9) +
              tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 8) + 1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
     TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC; TR_TENSOR_DIAGONAL_SCALE_FAST_CABLES_CODEC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_peak + 10 EXP 9 = (tr_tensor_diagonal_peak + 10 EXP 8) + 900000000`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_peak + 10 EXP 8`; `900000000`]
                TR_TENSOR_DIAGONAL_SCALE_B_ADD] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_B s (10 EXP 9) <=
                tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 8)` MP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
    SUBGOAL_THEN `10 EXP 9 <= tr_tensor_diagonal_peak` MP_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_peak; LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= tr_tensor_diagonal_scale_B s 900000000` MP_TAC THENL
   [TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_B s 2` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HCOD_B_GE];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_peak + 10 EXP 8`]
           TR_TENSOR_DIAGONAL_SCALE_B_POS) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s 900000000`,`v:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 8)`,`u:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_scale_B s (10 EXP 9)`,`z:num`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u * 4 <= u * v` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reading the pid of a neighbour.                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SCALE_EASY_NEIGHBOR = prove
 (`!s w (U:X->bool) S k (p:X->num->bool) i.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p /\
     i < tr_tensor_diagonal_scale_L s
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S (k + 1)
           (\x. tr_tensor_diagonal_scale_neighbor s (p x) i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_pid_codec; tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; tr_tensor_diagonal_scale_neighbor; IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j:num = i` THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_NOT];
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_MONO]]);;
