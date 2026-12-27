(* ------------------------------------------------------------------------- *)
(* The mesoscopic separator: the separator scheme of                         *)
(* Tensor/tr_tensor_diagonal_separator_construction.ml at an intermediate    *)
(* scale, with a fast alphabet codec, an easy key and a cheap test           *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP), on the budget whose fuels are  *)
(* the scale quantities tr_tensor_diagonal_scale_B s (10 EXP 24 * 32 EXP n)  *)
(* (tr_tensor_diagonal_separator_fast_budget); this gives a mesoscopic       *)
(* scheme at every scale (TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO).           *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_fast.ml,     *)
(* Tensor/tr_tensor_diagonal_separator_graded.ml and                         *)
(* Tensor/tr_tensor_diagonal_meso_spec.ml):                                  *)
(* - The numeric rules: TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP cites        *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE and _TEST of                *)
(*   Tensor/tr_tensor_diagonal_separator_fast.ml and the first conjunct of   *)
(*   TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP                         *)
(*   (Tensor/tr_tensor_diagonal_separator_numeric.ml). The situation type of *)
(*   the separator test in TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP is the    *)
(*   type E of the local environments of the input codec,                    *)
(*     E = (num#LBL)#(num->(num#LBL)#num),  LBL = (num->num)#(num->RL),      *)
(*     RL = (num#num#num#(num->num))#                                        *)
(*          (((num+num+num)option)option->(num#num)#num#num)                 *)
(*   (LBL is the type of the separator labels                                *)
(*   tr_tensor_diagonal_separator_label M t, RL that of round labels);       *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TEST is used at that type.            *)
(* - The validity of a budget b is the hypothesis                            *)
(*   tr_tensor_diagonal_graded_budget b. The budget of the scale s is the    *)
(*   record tr_tensor_diagonal_separator_fast_budget s with the validity     *)
(*   theorem TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET, under the scale       *)
(*   validity tr_tensor_diagonal_scale s.                                    *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP is stated with                  *)
(*   tr_tensor_diagonal_codec_fast, tr_tensor_diagonal_codec_easy and        *)
(*   tr_tensor_diagonal_bit with the explicit carriers (the codec domains)   *)
(*   and sources; the key is tr_tensor_diagonal_separator_key t and the test *)
(*   is tr_tensor_diagonal_separator_test M t Q.                             *)
(* - The base, Q and the depth are the constants                             *)
(*   tr_tensor_diagonal_separator_fast_base,                                 *)
(*   tr_tensor_diagonal_separator_fast_q and                                 *)
(*   tr_tensor_diagonal_separator_fast_depth.                                *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO gives a scheme with an alphabet  *)
(*   of numbers, through TR_TENSOR_DIAGONAL_MESO_SCHEME_TO_NUM; the scheme   *)
(*   has the codec of the separator alphabet with its bits renamed into num  *)
(*   (tr_tensor_diagonal_codec_rebit), as tr_tensor_diagonal_meso_scheme     *)
(*   needs.                                                                  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_meso_spec.ml";;
needs "Tensor/tr_tensor_diagonal_separator_fast.ml";;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_separator_numeric.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cheap separator test.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SRC_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_prod c d) =
     tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src c) FST UNION
     tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src d) SND`,
  REWRITE_TAC[tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
              tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              tr_tensor_diagonal_signals_pull; IMAGE_UNION; GSYM IMAGE_o; o_DEF;
              tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SRC_PI = prove
 (`!(Ix:K->bool) (d:K->diagonal_codec).
     tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_pi Ix d) =
     UNIONS {tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src (d i)) (\x. x i) |
             i IN Ix}`,
  REWRITE_TAC[tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
              tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              tr_tensor_diagonal_signals_pull; GSYM IMAGE_o; o_DEF] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `f:(K->A)->bool` THEN
  REWRITE_TAC[IN_UNIONS; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
  EQ_TAC THEN ASM_SMT_TAC[IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_ENV_SRC_EQ = prove
 (`!(c:diagonal_codec) (d1:(C->bool)#(D->bool)#(C->D->bool))
    (d2:(C->bool)#(E->bool)#(C->E->bool)).
     tr_tensor_diagonal_codec_src d1 = tr_tensor_diagonal_codec_src d2
     ==> tr_tensor_diagonal_codec_src
           (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_codec_prod c d1)) =
         tr_tensor_diagonal_codec_src
           (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_codec_prod c d2))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_env; TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SRC_PROD;
    TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SRC_PI]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_KEY_EQ = prove
 (`!t. tr_tensor_diagonal_separator_key t = \r. FST r t`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_separator_key]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_ENV_ID =
  let tm = `tr_tensor_diagonal_codec_dom
              (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t))` in
  let ty = fst(dest_fun_ty(type_of tm)) in
  let v = mk_var("s",ty) in mk_abs(v,v);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP = prove
 (`!b M Q t k.
     tr_tensor_diagonal_graded_budget b /\
     4 * M + 1 <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
     t + 1 <= tr_tensor_diagonal_graded_budget_fuel b 0 /\
     tr_tensor_diagonal_graded_budget_fuel b 34 <= k
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_separator_fast_alphabet M t)
           (tr_tensor_diagonal_graded_budget_w b) k /\
         tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin M)
           (tr_tensor_diagonal_graded_budget_w b)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_alphabet M t))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_separator_fast_alphabet M t))
           k (tr_tensor_diagonal_separator_key t) /\
         tr_tensor_diagonal_bit (tr_tensor_diagonal_graded_budget_w b)
           (tr_tensor_diagonal_codec_dom
              (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t)))
           (tr_tensor_diagonal_codec_src
              (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t)))
           k (tr_tensor_diagonal_separator_test M t Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_graded_recognize b 8
                  (tr_tensor_diagonal_separator_fast_alphabet M t)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_graded_recognize b 1 (tr_tensor_diagonal_codec_fin M)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_graded_budget_fuel b 8` THEN
    ASM_SMT_TAC[tr_tensor_diagonal_graded_recognize; LE_TRANS;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO];
    MP_TAC(ISPECL [`tr_tensor_diagonal_separator_fast_alphabet M t`;
                   `tr_tensor_diagonal_graded_budget_w b`; `k:num`]
      TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [tr_tensor_diagonal_separator_fast_alphabet] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF] THEN
    DISCH_THEN(MP_TAC o SPEC `t:num` o CONJUNCT1) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_separator_fast_alphabet;
      TR_TENSOR_DIAGONAL_SEPARATOR_MESO_KEY_EQ];
    MP_TAC(ISPECL
     [`tr_tensor_diagonal_codec_dom
         (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t))`;
      `tr_tensor_diagonal_graded_mk_source b
         (tr_tensor_diagonal_codec_src
            (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t)))`;
      `M:num`; `t:num`; `Q:num`; TR_TENSOR_DIAGONAL_SEPARATOR_MESO_ENV_ID]
      TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TEST) THEN
    ASM_REWRITE_TAC[ETA_AX; tr_tensor_diagonal_graded_query; tr_tensor_diagonal_graded_source;
      tr_tensor_diagonal_graded_source_b; tr_tensor_diagonal_graded_source_inputs] THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MONO]] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_graded_access;
      tr_tensor_diagonal_graded_source_b; tr_tensor_diagonal_graded_source_inputs;
      tr_tensor_diagonal_separator_fast_port] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_separator_fast_input M t) <=
                  tr_tensor_diagonal_graded_budget_fuel b 9` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`b:tr_tensor_diagonal_graded_budget`; `1`; `8`;
                     `tr_tensor_diagonal_codec_fin M`;
                     `tr_tensor_diagonal_separator_fast_alphabet M t`]
        TR_TENSOR_DIAGONAL_GRADED_RECOGNIZE_PROD) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FIN; TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS;
        tr_tensor_diagonal_graded_recognize; tr_tensor_diagonal_codec_fast;
        tr_tensor_diagonal_separator_fast_input];
      ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_fin 4) <=
                  tr_tensor_diagonal_graded_budget_fuel b 9` ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_codec_port; TR_TENSOR_DIAGONAL_CODEC_LEN_PORT;
       TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_codec_env (tr_tensor_diagonal_separator_fast_input M t)`;
                   `tr_tensor_diagonal_graded_budget_w b`;
                   `tr_tensor_diagonal_graded_budget_fuel b 9`]
      TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ENV_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
      tr_tensor_diagonal_codec_port; TR_TENSOR_DIAGONAL_MESO_ENV_DOM; tr_tensor_diagonal_env;
      tr_tensor_diagonal_dart; tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      tr_tensor_diagonal_port; IN_ELIM_THM; IN_CROSS_FST_SND; IN_CARTESIAN_PRODUCT]]);;

(* ------------------------------------------------------------------------- *)
(* The mesoscopic budget.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_fast_base = new_definition
 `tr_tensor_diagonal_separator_fast_base = 10 EXP 24`;;

let tr_tensor_diagonal_separator_fast_budget = new_definition
 `tr_tensor_diagonal_separator_fast_budget s =
    tr_tensor_diagonal_graded_mk_budget (tr_tensor_diagonal_scale_meso_width s)
      (\n. tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_separator_fast_base * 32 EXP n))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> tr_tensor_diagonal_graded_budget (tr_tensor_diagonal_separator_fast_budget s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_graded_budget; tr_tensor_diagonal_separator_fast_budget;
              tr_tensor_diagonal_graded_budget_fuel] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THENL
   [TRANS_TAC LE_TRANS
     `tr_tensor_diagonal_scale_B s tr_tensor_diagonal_separator_fast_base` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_separator_fast_base] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
      ASM_SMT_TAC[LE_MULT_LCANCEL; EXP_EQ_0]];
    REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_SCALE_B_MUL; EXP_ADD; EXP_1; MULT_ASSOC; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_FUEL_LOW = prove
 (`!s. tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_separator_fast_budget s) 0 =
       tr_tensor_diagonal_scale_B s tr_tensor_diagonal_separator_fast_base`,
  REWRITE_TAC[tr_tensor_diagonal_separator_fast_budget; tr_tensor_diagonal_graded_budget_fuel;
              EXP; MULT_CLAUSES]);;

let tr_tensor_diagonal_separator_fast_q = new_definition
 `tr_tensor_diagonal_separator_fast_q s = tr_tensor_diagonal_scale_B s (10 EXP 902)`;;

let tr_tensor_diagonal_separator_fast_depth = new_definition
 `tr_tensor_diagonal_separator_fast_depth s = 10 EXP 905 * tr_tensor_diagonal_scale_T s`;;

(* ------------------------------------------------------------------------- *)
(* The mesoscopic scheme.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_BIJ_INJ = prove
 (`!(f:A->B) s t. BIJ f s t ==> !x y. x IN s /\ y IN s /\ f x = f y ==> x = y`,
  REWRITE_TAC[BIJ; INJ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SCHEME_OF = prove
 (`!s (S:(A)tr_tensor_diagonal_sep_scheme) (c:diagonal_codec).
     tr_tensor_diagonal_sep_scheme (tr_tensor_diagonal_scale_meso_names s)
       (tr_tensor_diagonal_scale_meso_shrink s) (tr_tensor_diagonal_scale_meso_size s) S /\
     tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_codec_dom c = tr_tensor_diagonal_sep_scheme_alphabet S /\
     tr_tensor_diagonal_codec_fast c (tr_tensor_diagonal_scale_meso_width s)
       (tr_tensor_diagonal_scale_meso_budget s) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
       (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_codec_dom c)
       (tr_tensor_diagonal_codec_src c) (tr_tensor_diagonal_scale_meso_budget s)
       (tr_tensor_diagonal_sep_scheme_key S) /\
     tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s)
       (tr_tensor_diagonal_codec_dom
          (tr_tensor_diagonal_codec_env
             (tr_tensor_diagonal_codec_prod
                (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s)) c)))
       (tr_tensor_diagonal_codec_src
          (tr_tensor_diagonal_codec_env
             (tr_tensor_diagonal_codec_prod
                (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s)) c)))
       (tr_tensor_diagonal_scale_meso_budget s) (tr_tensor_diagonal_sep_scheme_test S)
     ==> ?P:(num)tr_tensor_diagonal_meso_scheme. tr_tensor_diagonal_meso_scheme s P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`;
    `(@e:B->num. BIJ e (tr_tensor_diagonal_codec_idx (c:diagonal_codec))
                   {i | i < CARD (tr_tensor_diagonal_codec_idx c)})`]
    TR_TENSOR_DIAGONAL_CODEC_REBIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_BIJ_NUMSEG; tr_tensor_diagonal_codec;
     TR_TENSOR_DIAGONAL_SEPARATOR_MESO_BIJ_INJ];
    ALL_TAC] THEN
  ABBREV_TAC `c' = tr_tensor_diagonal_codec_rebit (c:diagonal_codec)
                     (@e:B->num. BIJ e (tr_tensor_diagonal_codec_idx c)
                                   {i | i < CARD (tr_tensor_diagonal_codec_idx c)})` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
    `tr_tensor_diagonal_mk_meso_scheme (S:(A)tr_tensor_diagonal_sep_scheme)
       (c':(A->bool)#(num->bool)#(A->num->bool))`]
    TR_TENSOR_DIAGONAL_MESO_SCHEME_TO_NUM) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_meso_scheme; tr_tensor_diagonal_meso_scheme_to_sep_scheme;
    tr_tensor_diagonal_meso_scheme_codec] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_codec_dom
      (tr_tensor_diagonal_codec_env
         (tr_tensor_diagonal_codec_prod
            (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
            (c':(A->bool)#(num->bool)#(A->num->bool)))) =
    tr_tensor_diagonal_codec_dom
      (tr_tensor_diagonal_codec_env
         (tr_tensor_diagonal_codec_prod
            (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s))
            (c:diagonal_codec))) /\
    tr_tensor_diagonal_codec_src
      (tr_tensor_diagonal_codec_env
         (tr_tensor_diagonal_codec_prod
            (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s)) c')) =
    tr_tensor_diagonal_codec_src
      (tr_tensor_diagonal_codec_env
         (tr_tensor_diagonal_codec_prod
            (tr_tensor_diagonal_codec_fin (tr_tensor_diagonal_scale_meso_names s)) c))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_MESO_ENV_DOM; tr_tensor_diagonal_codec_prod;
        TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_MESO_ENV_SRC_EQ THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MESO = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> ?P:(num)tr_tensor_diagonal_meso_scheme. tr_tensor_diagonal_meso_scheme s P`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr_tensor_diagonal_separator_fast_budget s`;
                `tr_tensor_diagonal_scale_meso_names s`;
                `tr_tensor_diagonal_separator_fast_q s`;
                `4096 * tr_tensor_diagonal_separator_fast_depth s`;
                `tr_tensor_diagonal_scale_meso_budget s`]
    TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHEAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET;
      TR_TENSOR_DIAGONAL_SEPARATOR_FAST_FUEL_LOW; tr_tensor_diagonal_separator_fast_budget;
      tr_tensor_diagonal_graded_budget_fuel; tr_tensor_diagonal_separator_fast_base;
      tr_tensor_diagonal_scale_meso_names; tr_tensor_diagonal_separator_fast_q;
      tr_tensor_diagonal_separator_fast_depth; tr_tensor_diagonal_scale_meso_budget] THEN
    REPEAT CONJ_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_fast_budget; tr_tensor_diagonal_graded_budget_w;
              tr_tensor_diagonal_separator_fast_input] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
     `tr_tensor_diagonal_separator_scheme (tr_tensor_diagonal_scale_meso_names s)
        (tr_tensor_diagonal_separator_fast_q s) (tr_tensor_diagonal_separator_fast_depth s)`;
     `tr_tensor_diagonal_separator_fast_alphabet (tr_tensor_diagonal_scale_meso_names s)
        (4096 * tr_tensor_diagonal_separator_fast_depth s)`]
    TR_TENSOR_DIAGONAL_SEPARATOR_MESO_SCHEME_OF) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SCHEME THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_meso_shrink; tr_tensor_diagonal_scale_meso_size;
                tr_tensor_diagonal_separator_fast_q; tr_tensor_diagonal_separator_fast_depth] THEN
    REPEAT CONJ_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS; tr_tensor_diagonal_separator_scheme;
                tr_tensor_diagonal_sep_scheme_alphabet];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tr_tensor_diagonal_separator_scheme; tr_tensor_diagonal_sep_scheme_key];
    ASM_REWRITE_TAC[tr_tensor_diagonal_separator_scheme; tr_tensor_diagonal_sep_scheme_test]]);;
