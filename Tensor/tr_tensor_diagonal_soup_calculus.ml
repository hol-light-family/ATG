(* ------------------------------------------------------------------------- *)
(* More emission calculus: pulls and composition, case splits, negation,     *)
(* evaluating an emission at an addressable destination, testing that a      *)
(* whole sparse image is zero, and case splits on tagged codecs (options,    *)
(* sums).                                                                    *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml and             *)
(* Tensor/tr_tensor_diagonal_soup_fast.ml):                                  *)
(* - TR_TENSOR_DIAGONAL_CODEC_EMITS_BY_CASES: the branches are emissions on  *)
(*   the carrier restricted by P and by its negation.                        *)
(* - Codecs over labels use their domains as carriers                        *)
(*   (tr_tensor_diagonal_codec_dom, with the signals                         *)
(*   tr_tensor_diagonal_codec_src; so for the option and sum codecs). Case   *)
(*   splits on options and sums are written with                             *)
(*   tr_tensor_diagonal_option_elim (with NONE and SOME for the map of an    *)
(*   option) and tr_tensor_diagonal_sum_elim.                                *)
(* - TR_TENSOR_DIAGONAL_SCALC_PAD_LE, _GET_PRESENT and _IS_SOME_TEST are     *)
(*   proof devices.                                                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_soup_fast.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER = prove
 (`!(c:diagonal_codec) w (U:X->bool) V S k x.
     tr_tensor_diagonal_codec_easy c w U S k x /\ V SUBSET U ==> tr_tensor_diagonal_codec_easy c w V S k x`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_CARRIER]);;

let TR_TENSOR_DIAGONAL_SCALC_DIGITS_CARRIER = prove
 (`!w (U:X->bool) V S k z.
     tr_tensor_diagonal_digits w U S k z /\ V SUBSET U ==> tr_tensor_diagonal_digits w V S k z`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN MESON_TAC[TR_TENSOR_DIAGONAL_BIT_CARRIER]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_PULL = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) (V:Y->bool) S k q
    (f:Y->X).
     tr_tensor_diagonal_codec_emits c w U S k q /\ (!t. t IN V ==> f t IN U)
     ==> tr_tensor_diagonal_codec_emits c w V (tr_tensor_diagonal_signals_pull S f) k (\t. q (f t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `\i:num t:Y. (dst:num->X->C) i ((f:Y->X) t)`;
                        `\i:num t:Y. (amount:num->X->int) i ((f:Y->X) t)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) IN Ix`)) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PULL THEN EXISTS_TAC `U:X->bool` THEN
      ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_PULL THEN EXISTS_TAC `U:X->bool` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_COMP = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) (d:(T->bool)#(D->bool)#(T->D->bool))
    w (U:X->bool) S k l q f.
     tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_emits c w (tr_tensor_diagonal_codec_dom d) (tr_tensor_diagonal_codec_src d) k q /\
     tr_tensor_diagonal_codec_easy d w U S l f /\ (!s. s IN U ==> f s IN tr_tensor_diagonal_codec_dom d)
     ==> tr_tensor_diagonal_codec_emits c w U S (tr_tensor_diagonal_codec_len d * l + k) (\s. q (f s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_AFTER THEN
  EXISTS_TAC `tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src (d:(T->bool)#(D->bool)#(T->D->bool))) (f:X->T)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_PULL THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_dom (d:(T->bool)#(D->bool)#(T->D->bool))` THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PULL_SRC; TR_TENSOR_DIAGONAL_CODEC_EASY_MAKE]]);;

let TR_TENSOR_DIAGONAL_SCALC_PAD_LE = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q n.
     tr_tensor_diagonal_codec_emits c w U S k q /\ ~(tr_tensor_diagonal_codec_dom c = {}) /\ k <= n
     ==> ?dst amount. tr_tensor_diagonal_codec_emissions c w U S k q {i:num | i < n} dst amount`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `d0:num->X->C`
    (X_CHOOSE_THEN `a0:num->X->int` STRIP_ASSUME_TAC))) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:C`) ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SFAST_EMISSIONS_NUM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`dst:num->X->C`; `amount:num->X->int`] THEN
  ABBREV_TAC `m = CARD(Ix:num->bool)` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `\i:num. if i < m then (dst:num->X->C) i else (\s:X. a)` THEN
  EXISTS_TAC `\i:num. if i < m then (amount:num->X->int) i else (\s:X. &0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; TR_TENSOR_DIAGONAL_DIGITS_CONST];
    ASM_SMT_TAC[INT_POW_LE];
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `b:C` THEN CONV_TAC SYM_CONV THEN
    W(fun (asl,w) -> TRANS_TAC EQ_TRANS
       (mk_comb(mk_comb(`isum:(num->bool)->(num->int)->int`, `{i:num | i < m}`), rand(lhs w)))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_SUPERSET THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_POST_AT_ZERO];
      MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[IN_ELIM_THM]]]);;

let TR_TENSOR_DIAGONAL_SCALC_EMITS_EMPTY_DOM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s.
     tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_codec_dom c = {} /\ s IN U
     ==> q s = (\b. &0)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SFAST_EMITS_OFF_DOM]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_BY_CASES = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k l m P q.
     tr_tensor_diagonal_bit w U S k P /\
     tr_tensor_diagonal_codec_emits c w {s | s IN U /\ P s} S l q /\
     tr_tensor_diagonal_codec_emits c w {s | s IN U /\ ~P s} S m q
     ==> tr_tensor_diagonal_codec_emits c w U S (k + l + m + 1) q`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_tensor_diagonal_codec_dom (c:(C->bool)#(B->bool)#(C->B->bool)) = {}` THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC `\s:X b:C. &0:int` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(P:X->bool) s` THENL
     [MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `{s:X | s IN U /\ P s}`;
                     `S:(X->bool)->bool`; `l:num`; `q:X->C->int`; `s:X`]
        TR_TENSOR_DIAGONAL_SCALC_EMITS_EMPTY_DOM);
      MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `{s:X | s IN U /\ ~P s}`;
                     `S:(X->bool)->bool`; `m:num`; `q:X->C->int`; `s:X`]
        TR_TENSOR_DIAGONAL_SCALC_EMITS_EMPTY_DOM)] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `{s:X | s IN U /\ P s}`;
                 `S:(X->bool)->bool`; `l:num`; `q:X->C->int`; `l + m:num`] TR_TENSOR_DIAGONAL_SCALC_PAD_LE) THEN
  MP_TAC(ISPECL [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `{s:X | s IN U /\ ~P s}`;
                 `S:(X->bool)->bool`; `m:num`; `q:X->C->int`; `l + m:num`] TR_TENSOR_DIAGONAL_SCALC_PAD_LE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `l <= l + m:num /\ m <= l + m`; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d2:num->X->C`; `a2:num->X->int`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`d1:num->X->C`; `a1:num->X->int`] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_EMITS THEN
  MAP_EVERY EXISTS_TAC [`{i:num | i < l + m}`;
                        `\i:num s:X. if (P:X->bool) s then (d1:num->X->C) i s else (d2:num->X->C) i s`;
                        `\i:num s:X. if (P:X->bool) s then (a1:num->X->int) i s else (a2:num->X->int) i s`] THEN
  REWRITE_TAC[CARD_NUMSEG_LT; ARITH_RULE `l + m <= k + l + m + 1`] THEN
  UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w {s:X | s IN U /\ P s} S l q
                 {i:num | i < l + m} d1 a1` THEN
  UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w {s:X | s IN U /\ ~P s} S m q
                 {i:num | i < l + m} d2 a2` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions; IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e2") (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "q2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "q1"))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_BY_CASES; TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR;
      TR_TENSOR_DIAGONAL_DIGITS_BY_CASES; TR_TENSOR_DIAGONAL_DIGITS_CONGR];
    ASM_SMT_TAC[INT_LE_TRANS; INT_POW_MONO];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_SCALC_EMITS_CARRIER = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) V S k q.
     tr_tensor_diagonal_codec_emits c w U S k q /\ V SUBSET U ==> tr_tensor_diagonal_codec_emits c w V S k q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER; TR_TENSOR_DIAGONAL_SCALC_DIGITS_CARRIER]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_ITE = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k l m P q q'.
     tr_tensor_diagonal_bit w U S k P /\ tr_tensor_diagonal_codec_emits c w U S l q /\
     tr_tensor_diagonal_codec_emits c w U S m q'
     ==> tr_tensor_diagonal_codec_emits c w U S (k + l + m + 1) (\s. if P s then q s else q' s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_BY_CASES THEN
  EXISTS_TAC `P:X->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THENL
   [EXISTS_TAC `q:X->C->int`; EXISTS_TAC `q':X->C->int`] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_EMITS_CARRIER]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_NEG = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec_emits c w U S k q
     ==> tr_tensor_diagonal_codec_emits c w U S ((k + 2) * (k + 3)) (\s b. --(q s b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_emits] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `k <= (k + 2) * (k + 3)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(k + 2) * (k + 3) = k * k + 5 * k + 6`] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `dst:num->X->C`; `\i:num s:X. --((amount:num->X->int) i s)`] THEN
  CONJ_TAC THENL [TRANS_TAC LE_TRANS `k:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q
                 (Ix:num->bool) (dst:num->X->C) (amount:num->X->int)` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_emissions] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) IN Ix`)) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO; TR_TENSOR_DIAGONAL_DIGITS_NEG; ETA_AX];
    ASM_SMT_TAC[INT_POW_MONO];
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM; GSYM ISUM_NEG] THEN
    X_GEN_TAC `b:C` THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[tr_tensor_diagonal_post_at] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INT_NEG_0]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND_TWO = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q s a.
     tr_tensor_diagonal_codec_emits c w U S k q /\ s IN U ==> abs (q s a) <= &2 pow (k + k)`,
  ASM_SMT_TAC[INT_LE_TRANS; TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND; INT_OF_NUM_POW; INT_OF_NUM_LE;
    EXP_ADD; LE_MULT2; LT_POW2_REFL]);;

let tr_tensor_diagonal_codec_emits_eval_cost = new_definition
 `tr_tensor_diagonal_codec_emits_eval_cost n k l =
    k * ((k + k + 2) * (n * (l + k + 2) + k + 3))`;;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_EVAL = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k l q d.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_emits c w U S k q /\ tr_tensor_diagonal_codec_easy c w U S l d /\
     (!s. s IN U ==> d s IN tr_tensor_diagonal_codec_dom c)
     ==> tr_tensor_diagonal_digits w U S (tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len c) k l)
           (\s. q s (d s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> is_exists(concl th)) o REWRITE_RULE[tr_tensor_diagonal_codec_emits]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FINITE (Ix:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN
  EXISTS_TAC `\s:X. isum Ix (\i:num. if (d:X->C) s = (dst:num->X->C) i s then (amount:num->X->int) i s else &0)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `s:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY THEN
    MAP_EVERY EXISTS_TAC [`c:(C->bool)#(B->bool)#(C->B->bool)`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`;
                          `k:num`] THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC `CARD (Ix:num->bool) * (((k + k) + 2) *
     ((tr_tensor_diagonal_codec_len (c:(C->bool)#(B->bool)#(C->B->bool)) * (l + k + 2) + k + 0 + 1) + 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_SUM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN
      UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q
                     (Ix:num->bool) (dst:num->X->C) (amount:num->X->int)` THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_codec_emissions; TR_TENSOR_DIAGONAL_CODEC_EASY_EQ; ETA_AX;
        TR_TENSOR_DIAGONAL_DIGITS_CONST];
      X_GEN_TAC `s:X` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY;
        TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND_TWO]];
    ASM_SMT_TAC[tr_tensor_diagonal_codec_emits_eval_cost; LE_MULT2]]);;

let tr_tensor_diagonal_codec_emits_zero_cost = new_definition
 `tr_tensor_diagonal_codec_emits_zero_cost n k =
    k * ((k + k + 2) * (tr_tensor_diagonal_codec_emits_eval_cost n k k + 2) + 1)`;;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_TEST_ZERO = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_emits c w U S k q
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_emits_zero_cost (tr_tensor_diagonal_codec_len c) k)
           (\s. q s = (\b. &0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> is_exists(concl th)) o REWRITE_RULE[tr_tensor_diagonal_codec_emits]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ix:num->bool` (X_CHOOSE_THEN `dst:num->X->C`
    (X_CHOOSE_THEN `amount:num->X->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FINITE (Ix:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions]; ALL_TAC] THEN
  ABBREV_TAC `ev = tr_tensor_diagonal_codec_emits_eval_cost (tr_tensor_diagonal_codec_len (c:(C->bool)#(B->bool)#(C->B->bool))) k k` THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:X. !i:num. i IN Ix ==> (\i s. (q:X->C->int) s ((dst:num->X->C) i s) = &0) i s` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_HIT]] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `CARD (Ix:num->bool) * ((((k + k) + 2) * (ev + 0 + 2)) + 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_ALL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_EQ THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST; INT_ABS_NUM; INT_POW_LE; INT_POS] THEN
    UNDISCH_TAC `tr_tensor_diagonal_codec_emissions (c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q
                   (Ix:num->bool) (dst:num->X->C) (amount:num->X->int)` THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_emissions] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(i:num) IN Ix`) o CONJUNCT1 o CONJUNCT2) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_EVAL THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `s:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_BOUND_TWO]];
    ASM_SMT_TAC[tr_tensor_diagonal_codec_emits_zero_cost; LE_MULT2]]);;

(* ------------------------------------------------------------------------- *)
(* Case splits on tagged codecs.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SCALC_OPTION_GET = prove
 (`!a:A. tr_tensor_diagonal_option_get (SOME a) = a`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_OPTION_GET);;

let TR_TENSOR_DIAGONAL_SCALC_OPTION_DOM = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option c) = NONE INSERT IMAGE SOME (tr_tensor_diagonal_codec_dom c)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_SCALC_IS_SOME_TEST = prove
 (`!(ca:diagonal_codec) w.
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca))
       (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option ca)) 0 (\x. ~(x = NONE))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_IS_SOME; TR_TENSOR_DIAGONAL_CODEC_EASY_ID]);;

let TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT = prove
 (`!(ca:diagonal_codec) w.
     tr_tensor_diagonal_codec_easy ca w
       {x | x IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca) /\ ~(x = NONE)}
       (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option ca)) 0
       (\x. tr_tensor_diagonal_option_get x) /\
     (!x. x IN {x | x IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca) /\ ~(x = NONE)}
          ==> tr_tensor_diagonal_option_get x IN tr_tensor_diagonal_codec_dom ca /\
              x = SOME (tr_tensor_diagonal_option_get x))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_GET THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER; TR_TENSOR_DIAGONAL_CODEC_EASY_ID];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_OPTION_DOM; IN_IMAGE;
      TR_TENSOR_DIAGONAL_SCALC_OPTION_GET]]);;

let TR_TENSOR_DIAGONAL_DIGITS_OPTION_ELIM = prove
 (`!(ca:diagonal_codec) w k f d.
     tr_tensor_diagonal_codec ca /\ tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom ca) (tr_tensor_diagonal_codec_src ca) k f
     ==> tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option ca)) (k + 1)
           (\x. tr_tensor_diagonal_option_elim d f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k + 1 = 0 + k + 0 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_BY_CASES THEN
  EXISTS_TAC `\x:A option. ~(x = NONE)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALC_IS_SOME_TEST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN
    EXISTS_TAC `\x. (f:A->int) (tr_tensor_diagonal_option_get x)` THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `k = tr_tensor_diagonal_codec_len (ca:diagonal_codec) * 0 + k` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_COMP THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT;
        tr_tensor_diagonal_option_elim]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST;
      tr_tensor_diagonal_option_elim]]);;

let TR_TENSOR_DIAGONAL_CODEC_EMITS_OPTION_ELIM = prove
 (`!(ca:diagonal_codec) (c:(C->bool)#(D->bool)#(C->D->bool))
    w k f.
     tr_tensor_diagonal_codec ca /\ tr_tensor_diagonal_codec_emits c w (tr_tensor_diagonal_codec_dom ca) (tr_tensor_diagonal_codec_src ca) k f
     ==> tr_tensor_diagonal_codec_emits c w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option ca)) (k + 1)
           (\x. tr_tensor_diagonal_option_elim (\b. &0) f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k + 1 = 0 + k + 0 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_BY_CASES THEN
  EXISTS_TAC `\x:A option. ~(x = NONE)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALC_IS_SOME_TEST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
    EXISTS_TAC `\x. (f:A->C->int) (tr_tensor_diagonal_option_get x)` THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `k = tr_tensor_diagonal_codec_len (ca:diagonal_codec) * 0 + k` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_COMP THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT; tr_tensor_diagonal_option_elim]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN EXISTS_TAC `\x:A option b:C. &0:int` THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ZERO; IN_ELIM_THM; tr_tensor_diagonal_option_elim]]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_OPTION_MAP = prove
 (`!(ca:diagonal_codec) (cb:(C->bool)#(D->bool)#(C->D->bool))
    w k f.
     tr_tensor_diagonal_codec ca /\ tr_tensor_diagonal_codec_easy cb w (tr_tensor_diagonal_codec_dom ca) (tr_tensor_diagonal_codec_src ca) k f
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option cb) w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option ca))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option ca)) (k + 1)
           (\x. tr_tensor_diagonal_option_elim NONE (\y. SOME (f y)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k + 1 = 0 + k + 0 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_BY_CASES THEN
  EXISTS_TAC `\x:A option. ~(x = NONE)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALC_IS_SOME_TEST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
    EXISTS_TAC `\x. SOME ((f:A->C) (tr_tensor_diagonal_option_get x))` THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `k = tr_tensor_diagonal_codec_len (ca:diagonal_codec) * 0 + k` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`ca:diagonal_codec`; `tr_tensor_diagonal_codec_option (cb:(C->bool)#(D->bool)#(C->D->bool))`;
                     `w:num`;
                     `{x | x IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (ca:diagonal_codec)) /\ ~(x = NONE)}`;
                     `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option (ca:diagonal_codec))`;
                     `k:num`; `0`; `\y:A. SOME ((f:A->C) y)`; `\x:A option. tr_tensor_diagonal_option_get x`]
        TR_TENSOR_DIAGONAL_CODEC_EASY_COMP) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_SOME];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_GET_PRESENT;
        tr_tensor_diagonal_option_elim]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN EXISTS_TAC `\x:A option. (NONE:C option)` THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; IN_ELIM_THM; tr_tensor_diagonal_option_elim]]);;

let TR_TENSOR_DIAGONAL_BIT_SUM_ELIM = prove
 (`!(ca:diagonal_codec) (cb:(C->bool)#(D->bool)#(C->D->bool))
    w k l f g.
     tr_tensor_diagonal_codec ca /\ tr_tensor_diagonal_codec cb /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom ca) (tr_tensor_diagonal_codec_src ca) k f /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom cb) (tr_tensor_diagonal_codec_src cb) l g
     ==> tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_sum ca cb))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_sum ca cb)) (k + l + 1) (tr_tensor_diagonal_sum_elim f g)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Dm = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_sum (ca:diagonal_codec) (cb:(C->bool)#(D->bool)#(C->D->bool)))` THEN
  ABBREV_TAC `Sg = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_sum (ca:diagonal_codec) (cb:(C->bool)#(D->bool)#(C->D->bool)))` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum (ca:diagonal_codec) (cb:(C->bool)#(D->bool)#(C->D->bool)))
                  w Dm Sg 0 (\x. x)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Dm"; "Sg"] THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN Dm ==> ((?a:A. x = INL a) ==> OUTL x IN tr_tensor_diagonal_codec_dom (ca:diagonal_codec)) /\
                                (~(?a:A. x = INL a) ==> (?b:C. x = INR b) /\ OUTR x IN tr_tensor_diagonal_codec_dom (cb:(C->bool)#(D->bool)#(C->D->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Dm" THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_SFAST_CODEC_SUM_PARTS; FORALL_IN_UNION;
      FORALL_IN_IMAGE; OUTL; OUTR; sum_INJECTIVE; sum_DISTINCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `k + l + 1 = 0 + k + l + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_BY_CASES THEN
  EXISTS_TAC `\x:A+C. ?a:A. x = INL a` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_IS_LEFT];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\x:A+C. (f:A->bool) (OUTL x)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `k = tr_tensor_diagonal_codec_len (ca:diagonal_codec) * 0 + k` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COMP THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      MP_TAC(ISPECL [`ca:diagonal_codec`; `cb:(C->bool)#(D->bool)#(C->D->bool)`; `w:num`;
                     `{x:A+C | x IN Dm /\ ?a:A. x = INL a}`; `Sg:(A+C->bool)->bool`; `0`; `\x:A+C. x`]
        TR_TENSOR_DIAGONAL_CODEC_EASY_GET_LEFT) THEN
      SIMP_TAC[IN_ELIM_THM; ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_sum_elim; OUTL]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\x:A+C. (g:C->bool) (OUTR x)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `l = tr_tensor_diagonal_codec_len (cb:(C->bool)#(D->bool)#(C->D->bool)) * 0 + l` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COMP THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      MP_TAC(ISPECL [`ca:diagonal_codec`; `cb:(C->bool)#(D->bool)#(C->D->bool)`; `w:num`;
                     `{x:A+C | x IN Dm /\ ~(?a:A. x = INL a)}`; `Sg:(A+C->bool)->bool`; `0`; `\x:A+C. x`]
        TR_TENSOR_DIAGONAL_CODEC_EASY_GET_RIGHT) THEN
      REWRITE_TAC[IN_ELIM_THM; ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALC_EASY_CARRIER];
      ASM_SMT_TAC[tr_tensor_diagonal_sum_elim; OUTR]]]);;
