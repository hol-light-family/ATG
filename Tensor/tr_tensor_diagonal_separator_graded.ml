(* ------------------------------------------------------------------------- *)
(* DSL bookkeeping with coarse grades: a budget is a width and a sequence of *)
(* fuels growing by at least a 32nd power per grade; recognizable codecs,    *)
(* accessible labels, queries and amounts at a grade, with the rules that    *)
(* infer the grade of a compound expression. The arithmetic rules on amounts *)
(* (the numeric rules) stand in                                              *)
(* Tensor/tr_tensor_diagonal_separator_numeric.ml (last item below).         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml):               *)
(* - A budget is a record (w, fuel) with validity                            *)
(*   tr_tensor_diagonal_graded_budget b (every fuel is at least 4096, and    *)
(*   the next fuel is at least its 32nd power). A source is a record         *)
(*   (b, inputs) over the situation type A, with validity                    *)
(*   tr_tensor_diagonal_graded_source S (its budget is valid); theorems that *)
(*   use the growth of the fuels assume it.                                  *)
(* - The situation carrier is explicit: tr_tensor_diagonal_graded_access,    *)
(*   tr_tensor_diagonal_graded_query and tr_tensor_diagonal_graded_amount    *)
(*   take the carrier U first, then S                                        *)
(*   (tr_tensor_diagonal_graded_access U S n c x). Signals are compared on   *)
(*   U; TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR asks for equivalence on U      *)
(*   only.                                                                   *)
(* - tr_tensor_diagonal_graded_access includes the typing of the label (x s  *)
(*   IN the codec domain for s IN U). Theorems that use injectivity or the   *)
(*   length of a product or array assume tr_tensor_diagonal_codec c.         *)
(* - The digits of an amount are those of its integer cast.                  *)
(* - The index sets (TR_TENSOR_DIAGONAL_GRADED_QUERY_ALL, _QUERY_EX,         *)
(*   _RECOGNIZE_ARRAY, _ACCESS_GET) are finite sets Ix, with CARD Ix for     *)
(*   their size.                                                             *)
(* - No predicate names the numeric rules (seven rules, for all situation    *)
(*   types): they are the conjuncts of the statement of                      *)
(*   TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP in                      *)
(*   Tensor/tr_tensor_diagonal_separator_numeric.ml, a theorem polymorphic   *)
(*   in the situation type. The theorems that rest on them                   *)
(*   (TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL,                                  *)
(*   TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE, _ADD, _LT, _LE, _EQ) cite that  *)
(*   theorem and are proved in that file (which loads this one).             *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 52 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Budgets and sources.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_graded_budget_INDUCT,tr_tensor_diagonal_graded_budget_RECURSION = define_type
 "tr_tensor_diagonal_graded_budget = tr_tensor_diagonal_graded_mk_budget num (num->num)";;

let tr_tensor_diagonal_graded_budget_w = define
 `tr_tensor_diagonal_graded_budget_w (tr_tensor_diagonal_graded_mk_budget w f) = w`;;

let tr_tensor_diagonal_graded_budget_fuel = define
 `tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_mk_budget w f) = f`;;

let tr_tensor_diagonal_graded_budget = new_definition
 `tr_tensor_diagonal_graded_budget b <=>
    (!n. 4096 <= tr_tensor_diagonal_graded_budget_fuel b n) /\
    (!n. tr_tensor_diagonal_graded_budget_fuel b n EXP 32 <= tr_tensor_diagonal_graded_budget_fuel b (n + 1))`;;

let tr_tensor_diagonal_graded_source_INDUCT,tr_tensor_diagonal_graded_source_RECURSION = define_type
 "tr_tensor_diagonal_graded_source =
    tr_tensor_diagonal_graded_mk_source tr_tensor_diagonal_graded_budget ((A->bool)->bool)";;

let tr_tensor_diagonal_graded_source_b = define
 `tr_tensor_diagonal_graded_source_b (tr_tensor_diagonal_graded_mk_source b (i:(A->bool)->bool)) = b`;;

let tr_tensor_diagonal_graded_source_inputs = define
 `tr_tensor_diagonal_graded_source_inputs (tr_tensor_diagonal_graded_mk_source b (i:(A->bool)->bool)) = i`;;

let tr_tensor_diagonal_graded_source = new_definition
 `tr_tensor_diagonal_graded_source (S:(A)tr_tensor_diagonal_graded_source) <=>
    tr_tensor_diagonal_graded_budget (tr_tensor_diagonal_graded_source_b S)`;;

(* ------------------------------------------------------------------------- *)
(* Graded judgements.                                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_graded_recognize = new_definition
 `tr_tensor_diagonal_graded_recognize b n (c:diagonal_codec) <=>
    tr_tensor_diagonal_codec_fast c (tr_tensor_diagonal_graded_budget_w b) (tr_tensor_diagonal_graded_budget_fuel b n)`;;

let tr_tensor_diagonal_graded_access = new_definition
 `tr_tensor_diagonal_graded_access (U:X->bool) (S:(X)tr_tensor_diagonal_graded_source) n
                (c:diagonal_codec) (x:X->A) <=>
    (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c) /\
    tr_tensor_diagonal_codec_len c <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n /\
    tr_tensor_diagonal_codec_easy c (tr_tensor_diagonal_graded_budget_w (tr_tensor_diagonal_graded_source_b S)) U
      (tr_tensor_diagonal_graded_source_inputs S)
      (tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n) x`;;

let tr_tensor_diagonal_graded_query = new_definition
 `tr_tensor_diagonal_graded_query (U:X->bool) (S:(X)tr_tensor_diagonal_graded_source) n (P:X->bool) <=>
    tr_tensor_diagonal_bit (tr_tensor_diagonal_graded_budget_w (tr_tensor_diagonal_graded_source_b S)) U
      (tr_tensor_diagonal_graded_source_inputs S)
      (tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n) P`;;

let tr_tensor_diagonal_graded_amount = new_definition
 `tr_tensor_diagonal_graded_amount (U:X->bool) (S:(X)tr_tensor_diagonal_graded_source) n (x:X->num) <=>
    (!s. s IN U ==> x s <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n) /\
    tr_tensor_diagonal_digits (tr_tensor_diagonal_graded_budget_w (tr_tensor_diagonal_graded_source_b S)) U
      (tr_tensor_diagonal_graded_source_inputs S)
      (tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) n) (\s. &(x s))`;;

(* ------------------------------------------------------------------------- *)
(* Growth of the fuels.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_POW_PRIME = prove
 (`!b n k.
     tr_tensor_diagonal_graded_budget b /\ k <= 32
     ==> tr_tensor_diagonal_graded_budget_fuel b n EXP k <= tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
    REWRITE_TAC[tr_tensor_diagonal_graded_budget] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_graded_budget_fuel b n EXP 32` THEN
  ASM_SMT_TAC[LE_EXP]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP = prove
 (`!b n.
     tr_tensor_diagonal_graded_budget b
     ==> 4096 * tr_tensor_diagonal_graded_budget_fuel b n <= tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
    REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `tr_tensor_diagonal_graded_budget_fuel b n EXP 2` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_POW_PRIME; ARITH; EXP_2] THEN
  ASM_MESON_TAC[LE_MULT2; LE_REFL; tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO = prove
 (`!b m n.
     tr_tensor_diagonal_graded_budget b /\ m <= n
     ==> tr_tensor_diagonal_graded_budget_fuel b m <= tr_tensor_diagonal_graded_budget_fuel b n`,
    REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS])) THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_BASE = prove
 (`!b n.
     tr_tensor_diagonal_graded_budget b
     ==> tr_tensor_diagonal_graded_budget_fuel b 0 <= tr_tensor_diagonal_graded_budget_fuel b n`,
    MESON_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO; LE_0]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_LEFT = prove
 (`!b n m.
     tr_tensor_diagonal_graded_budget b
     ==> tr_tensor_diagonal_graded_budget_fuel b n <= tr_tensor_diagonal_graded_budget_fuel b (MAX n m)`,
    MESON_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO; ARITH_RULE `n <= MAX n m`]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_RIGHT = prove
 (`!b n m.
     tr_tensor_diagonal_graded_budget b
     ==> tr_tensor_diagonal_graded_budget_fuel b m <= tr_tensor_diagonal_graded_budget_fuel b (MAX n m)`,
    MESON_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO; ARITH_RULE `m <= MAX n m`]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO = prove
 (`!b n m.
     tr_tensor_diagonal_graded_budget b
     ==> tr_tensor_diagonal_graded_budget_fuel b n + tr_tensor_diagonal_graded_budget_fuel b m + 1 <=
         tr_tensor_diagonal_graded_budget_fuel b (MAX n m + 1)`,
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP; TR_TENSOR_DIAGONAL_GRADED_BUDGET_LEFT;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_RIGHT; tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_THREE = prove
 (`!b n m l.
     tr_tensor_diagonal_graded_budget b
     ==> tr_tensor_diagonal_graded_budget_fuel b n + tr_tensor_diagonal_graded_budget_fuel b m +
         tr_tensor_diagonal_graded_budget_fuel b l + 1 <=
         tr_tensor_diagonal_graded_budget_fuel b (MAX n (MAX m l) + 1)`,
    REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:tr_tensor_diagonal_graded_budget`; `MAX n (MAX m l)`] TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP) THEN
  MP_TAC(SPECL [`b:tr_tensor_diagonal_graded_budget`; `n:num`; `MAX n (MAX m l)`] TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO) THEN
  MP_TAC(SPECL [`b:tr_tensor_diagonal_graded_budget`; `m:num`; `MAX n (MAX m l)`] TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO) THEN
  MP_TAC(SPECL [`b:tr_tensor_diagonal_graded_budget`; `l:num`; `MAX n (MAX m l)`] TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_SQUARE = prove
 (`!b n.
     tr_tensor_diagonal_graded_budget b
     ==> 4096 * tr_tensor_diagonal_graded_budget_fuel b n <= tr_tensor_diagonal_graded_budget_fuel b n EXP 2`,
    ASM_SIMP_TAC[tr_tensor_diagonal_graded_budget; EXP_2; LE_MULT2; LE_REFL]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEAT_COST = prove
 (`!b n k l.
     tr_tensor_diagonal_graded_budget b /\ k <= tr_tensor_diagonal_graded_budget_fuel b n /\
     l <= tr_tensor_diagonal_graded_budget_fuel b n EXP 2
     ==> k * l <= tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `tr_tensor_diagonal_graded_budget_fuel b n EXP 3` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 = 1 + 2`; EXP_ADD; EXP_1] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_POW_PRIME; ARITH]]);;

let TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEATS = prove
 (`!b n k.
     tr_tensor_diagonal_graded_budget b /\ k <= tr_tensor_diagonal_graded_budget_fuel b 0
     ==> k * (tr_tensor_diagonal_graded_budget_fuel b n + 1) <= tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEAT_COST THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_BASE; TR_TENSOR_DIAGONAL_GRADED_BUDGET_SQUARE;
    tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SUCC = prove
 (`!b n. tr_tensor_diagonal_graded_budget b
         ==> tr_tensor_diagonal_graded_budget_fuel b n + 1 <= tr_tensor_diagonal_graded_budget_fuel b (n + 1)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_JUMP; tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_EXP_MONO = prove
 (`!b m n. tr_tensor_diagonal_graded_budget b /\ m <= n
           ==> 2 EXP tr_tensor_diagonal_graded_budget_fuel b m <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b n`,
  ASM_SIMP_TAC[LE_EXP; ARITH_EQ; TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_DOM_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c d) =
     tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d`,
  REWRITE_TAC[tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_dom]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_CODEC_FINITE = prove
 (`!c:diagonal_codec. tr_tensor_diagonal_codec c ==> FINITE (tr_tensor_diagonal_codec_idx c)`,
  SIMP_TAC[tr_tensor_diagonal_codec]);;


(* ------------------------------------------------------------------------- *)
(* Recognizable codecs.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRADED_RECOGNIZE_PROD = prove
 (`!b n m (c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_graded_budget b /\ tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\
     tr_tensor_diagonal_graded_recognize b n c /\ tr_tensor_diagonal_graded_recognize b m d
     ==> tr_tensor_diagonal_graded_recognize b (MAX n m + 1) (tr_tensor_diagonal_codec_prod c d)`,
    ASM_MESON_TAC[tr_tensor_diagonal_graded_recognize; TR_TENSOR_DIAGONAL_CODEC_FAST_MONO;
      TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO]);;

let TR_TENSOR_DIAGONAL_GRADED_RECOGNIZE_ARRAY = prove
 (`!b n (c:diagonal_codec) (Ix:K->bool).
     tr_tensor_diagonal_graded_budget b /\ tr_tensor_diagonal_codec c /\ FINITE Ix /\
     tr_tensor_diagonal_graded_recognize b n c /\ CARD Ix <= tr_tensor_diagonal_graded_budget_fuel b 0
     ==> tr_tensor_diagonal_graded_recognize b (n + 1) (tr_tensor_diagonal_codec_pi Ix (\i. c))`,
    REWRITE_TAC[tr_tensor_diagonal_graded_recognize] THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_MONO; TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEATS;
      TR_TENSOR_DIAGONAL_CODEC_FAST_PI]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC =
  REWRITE_TAC[tr_tensor_diagonal_graded_query; tr_tensor_diagonal_graded_source;
              tr_tensor_diagonal_graded_access; tr_tensor_diagonal_graded_amount] THEN
  REPEAT STRIP_TAC;;

let TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC =
  REWRITE_TAC[tr_tensor_diagonal_graded_query; tr_tensor_diagonal_graded_source;
              tr_tensor_diagonal_graded_access; tr_tensor_diagonal_graded_amount] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC);;


(* ------------------------------------------------------------------------- *)
(* Queries.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRADED_QUERY_CONST = prove
 (`!(U:X->bool) S p. tr_tensor_diagonal_graded_query U S 0 (\s. p)`,
    REWRITE_TAC[tr_tensor_diagonal_graded_query; TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_MONO = prove
 (`!(U:X->bool) S n m P.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\ n <= m
     ==> tr_tensor_diagonal_graded_query U S m P`,
    ASM_MESON_TAC[tr_tensor_diagonal_graded_query; tr_tensor_diagonal_graded_source;
      TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR = prove
 (`!(U:X->bool) S n P Q.
     tr_tensor_diagonal_graded_query U S n P /\ (!s. s IN U ==> (P s <=> Q s))
     ==> tr_tensor_diagonal_graded_query U S n Q`,
    ASM_SMT_TAC[tr_tensor_diagonal_graded_query; TR_TENSOR_DIAGONAL_BIT_CONGR]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_NOT = prove
 (`!(U:X->bool) S n P.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P
     ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. ~P s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_NOT; TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SUCC]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_AND = prove
 (`!(U:X->bool) S n m P Q.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\
     tr_tensor_diagonal_graded_query U S m Q
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. P s /\ Q s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_BIT_AND;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_OR = prove
 (`!(U:X->bool) S n m P Q.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\
     tr_tensor_diagonal_graded_query U S m Q
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. P s \/ Q s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_BIT_OR;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_IMP = prove
 (`!(U:X->bool) S n m P Q.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\
     tr_tensor_diagonal_graded_query U S m Q
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. P s ==> Q s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_TEST_IMP;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_ALL = prove
 (`!(U:X->bool) S n (R:K->X->bool) Ix.
     tr_tensor_diagonal_graded_source S /\ FINITE Ix /\
     CARD Ix <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 /\
     (!i. i IN Ix ==> tr_tensor_diagonal_graded_query U S n (R i))
     ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. !i. i IN Ix ==> R i s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_TEST_ALL;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEATS]);;

let TR_TENSOR_DIAGONAL_GRADED_QUERY_EX = prove
 (`!(U:X->bool) S n (R:K->X->bool) Ix.
     tr_tensor_diagonal_graded_source S /\ FINITE Ix /\
     CARD Ix <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 /\
     (!i. i IN Ix ==> tr_tensor_diagonal_graded_query U S n (R i))
     ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. ?i. i IN Ix /\ R i s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_SRC_TAC THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BIT_MONO; TR_TENSOR_DIAGONAL_TEST_EX;
      TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEATS]);;

(* ------------------------------------------------------------------------- *)
(* Accessible labels.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_MONO = prove
 (`!(U:X->bool) S n m (c:diagonal_codec) x.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_access U S n c x /\ n <= m
     ==> tr_tensor_diagonal_graded_access U S m c x`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO; TR_TENSOR_DIAGONAL_CODEC_EASY_MONO]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_PROD = prove
 (`!(U:X->bool) S n m (c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)) x z.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\
     tr_tensor_diagonal_graded_access U S n c x /\ tr_tensor_diagonal_graded_access U S m d z
     ==> tr_tensor_diagonal_graded_access U S (MAX n m + 1) (tr_tensor_diagonal_codec_prod c d) (\s. x s,z s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_DOM_PROD; IN_CROSS; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD;
               TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_CODEC_FINITE] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)`; `n:num`; `m:num`]
    TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_TWO) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_FST = prove
 (`!(U:X->bool) S n (c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)) z.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\
     tr_tensor_diagonal_graded_access U S n (tr_tensor_diagonal_codec_prod c d) z
     ==> tr_tensor_diagonal_graded_access U S n c (\s. FST (z s))`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_DOM_PROD; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
    IN_CROSS; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD;
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_CODEC_FINITE]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_SND = prove
 (`!(U:X->bool) S n (c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)) z.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\
     tr_tensor_diagonal_graded_access U S n (tr_tensor_diagonal_codec_prod c d) z
     ==> tr_tensor_diagonal_graded_access U S n d (\s. SND (z s))`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_DOM_PROD; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
    IN_CROSS; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD;
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_CODEC_FINITE]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_GET = prove
 (`!(U:X->bool) S n (c:diagonal_codec) (Ix:K->bool) z i.
     FINITE Ix /\ tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_graded_access U S n (tr_tensor_diagonal_codec_pi Ix (\j. c)) z /\ i IN Ix
     ==> tr_tensor_diagonal_graded_access U S n c (\s. z s i)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]) THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_dom; IN_CARTESIAN_PRODUCT];
    TRANS_TAC LE_TRANS `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_pi (Ix:K->bool) (\j.
      (c:diagonal_codec)))` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_PI; TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_CODEC_FINITE; NSUM_CONST] THEN
    SUBGOAL_THEN `~(CARD (Ix:K->bool) = 0)` MP_TAC THENL [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`CARD (Ix:K->bool)`,`k:num`) THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `1 * a <= k * a ==> a <= k * a`) THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_EQ = prove
 (`!(U:X->bool) S n m (c:diagonal_codec) x y.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_graded_access U S n c x /\ tr_tensor_diagonal_graded_access U S m c y
     ==> tr_tensor_diagonal_graded_query U S (MAX n m + 1) (\s. x s = y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_codec_len (c:diagonal_codec) *
              (tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) n +
               tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) m + 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEAT_COST THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_LEFT;
    TR_TENSOR_DIAGONAL_GRADED_BUDGET_RIGHT; TR_TENSOR_DIAGONAL_GRADED_BUDGET_SQUARE;
    tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_EQ_CONST = prove
 (`!(U:X->bool) S n (c:diagonal_codec) x a.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_graded_access U S n c x /\ a IN tr_tensor_diagonal_codec_dom c
     ==> tr_tensor_diagonal_graded_query U S (n + 1) (\s. x s = a)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_codec_len (c:diagonal_codec) *
              (tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) n + 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_BUDGET_REPEAT_COST THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_BUDGET_SQUARE;
    tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_ACCESS_ITE = prove
 (`!(U:X->bool) S n m l P (c:diagonal_codec) x y.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\
     tr_tensor_diagonal_graded_access U S m c x /\ tr_tensor_diagonal_graded_access U S l c y
     ==> tr_tensor_diagonal_graded_access U S (MAX n (MAX m l) + 1) c (\s. if P s then x s else y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)`; `n:num`; `m:num`; `l:num`]
    TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_THREE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_ARITH_TAC;
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO; TR_TENSOR_DIAGONAL_CODEC_EASY_ITE]]);;

(* ------------------------------------------------------------------------- *)
(* Amounts.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_CONST = prove
 (`!(U:X->bool) S k.
     k <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_amount U S 0 (\s. k)`,
    SIMP_TAC[tr_tensor_diagonal_graded_amount; TR_TENSOR_DIAGONAL_DIGITS_CONST]);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_TINY = prove
 (`!(U:X->bool) S k.
     tr_tensor_diagonal_graded_source S /\ k <= 4096
     ==> tr_tensor_diagonal_graded_amount U S 0 (\s. k)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_AMOUNT_CONST THEN
  ASM_SMT_TAC[LT_POW2_REFL; tr_tensor_diagonal_graded_source;
    tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_MONO = prove
 (`!(U:X->bool) S n m x.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_amount U S n x /\ n <= m
     ==> tr_tensor_diagonal_graded_amount U S m x`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LE_TRANS; TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_EXP_MONO];
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_DIGITS_MONO; TR_TENSOR_DIAGONAL_GRADED_BUDGET_MONO]]);;

let TR_TENSOR_DIAGONAL_GRADED_AMOUNT_ITE = prove
 (`!(U:X->bool) S n m l P x y.
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_graded_query U S n P /\
     tr_tensor_diagonal_graded_amount U S m x /\ tr_tensor_diagonal_graded_amount U S l y
     ==> tr_tensor_diagonal_graded_amount U S (MAX n (MAX m l) + 1) (\s. if P s then x s else y s)`,
    TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_INTRO_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)`; `n:num`; `m:num`; `l:num`]
    TR_TENSOR_DIAGONAL_GRADED_BUDGET_ADD_THREE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LE_TRANS; TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_EXP_MONO];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) n +
                tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) m +
                tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) l + 1` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN
    EXISTS_TAC `\s:X. if (P:X->bool) s then &((x:X->num) s):int else &((y:X->num) s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]]]);;
