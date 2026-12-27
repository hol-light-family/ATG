(* ------------------------------------------------------------------------- *)
(* Boolean calculus of derivations: parallel derivations, gates, quantifiers *)
(* over finite sets, reindexing (TR_TENSOR_DIAGONAL_BIT_PULL, _COMP, _EXTEND *)
(* and their relatives), decisions and case splits, and the calculus of      *)
(* structured codecs (tr_tensor_diagonal_codec_restrict, _codec_subtype,     *)
(* _codec_prod, _codec_pi, _codec_option, _codec_sum).                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml):               *)
(* - Every derivation has an explicit situation carrier U. The case splits   *)
(*   (TR_TENSOR_DIAGONAL_BIT_BY_CASES and its forms for digits and codecs)   *)
(*   are stated with carrier restrictions: the branch for P is a derivation  *)
(*   on the elements of U satisfying P, from the same signals S.             *)
(* - The theorems on tests (TR_TENSOR_DIAGONAL_TEST_IMP, _TEST_ALL,          *)
(*   _TEST_EX, _TEST_REWIRE) are stated with tr_tensor_diagonal_bit (a test  *)
(*   is the bit of a predicate); _TEST_ALL and _TEST_EX are the quantifiers  *)
(*   over finite sets.                                                       *)
(* - Hypotheses x s IN tr_tensor_diagonal_codec_dom c (for s IN U) stand     *)
(*   where injectivity or decoding is used.                                  *)
(* - Derivations over the labels of a codec c use the codec domain as        *)
(*   carrier: the signals tr_tensor_diagonal_codec_src c with carrier        *)
(*   tr_tensor_diagonal_codec_dom c.                                         *)
(* - Raw bit strings (the signals tr_tensor_diagonal_coords Ix) have carrier *)
(*   UNIV of B->bool; the word composition lemmas                            *)
(*   (TR_TENSOR_DIAGONAL_BIT_COMP_WORD, TR_TENSOR_DIAGONAL_TEST_REWIRE)      *)
(*   allow any carrier W with u s IN W.                                      *)
(* - A gate over a finite index set Ix reads RESTRICTION Ix of its inputs.   *)
(* - A codec is transported along a bijection by                             *)
(*   tr_tensor_diagonal_codec_restrict (TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV  *)
(*   asks only that f maps Y onto the domain of c).                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 87 of the 105 theorems of this file are kept. *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Parallel derivations and gates.                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_LOGIC_MAKES_LOCAL = prove
 (`!w (U:A->bool) S k D.
     tr_tensor_diagonal_makes w U S k D
     ==> !x y. x IN U /\ y IN U /\ (!s. s IN S ==> s x = s y)
               ==> !d. d IN D ==> d x = d y`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT] THEN DISCH_THEN MATCH_MP_TAC THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LOCAL = prove
 (`!w (U:A->bool) S k b x y.
     tr_tensor_diagonal_bit w U S k b /\ x IN U /\ y IN U /\
     (!s. s IN S ==> s x = s y)
     ==> b x = b y`,
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_DSL_LOGIC_MAKES_LOCAL; IN_SING]);;

let TR_TENSOR_DIAGONAL_MAKES_I_UNION = prove
 (`!w (U:A->bool) S k (D:K->(A->bool)->bool) Ix.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_makes w U S k (D i))
     ==> tr_tensor_diagonal_makes w U S (CARD Ix * k) (UNIONS (IMAGE D Ix))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES; UNIONS_0; TR_TENSOR_DIAGONAL_MAKES_RULES];
    MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[CARD_CLAUSES; IMAGE_CLAUSES; UNIONS_INSERT;
      MULT_CLAUSES; TR_TENSOR_DIAGONAL_MAKES_UNION]]);;

let TR_TENSOR_DIAGONAL_MAKES_RANGE = prove
 (`!w (U:A->bool) S k (a:K->A->bool) Ix.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S k (a i))
     ==> tr_tensor_diagonal_makes w U S (CARD Ix * k) (IMAGE a Ix)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `S:(A->bool)->bool`; `k:num`;
                 `\i:K. {(a:K->A->bool) i}`; `Ix:K->bool`]
         TR_TENSOR_DIAGONAL_MAKES_I_UNION) THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_bit] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_SING] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_MAKE = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x
     ==> tr_tensor_diagonal_makes w U S (tr_tensor_diagonal_codec_len c * k)
           (tr_tensor_diagonal_codec_of_fn c x)`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec; tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_len;
    tr_tensor_diagonal_codec_of_fn; TR_TENSOR_DIAGONAL_MAKES_RANGE]);;

let TR_TENSOR_DIAGONAL_MAKES_GATE_FIN = prove
 (`!w (U:A->bool) S k D n a f.
     tr_tensor_diagonal_makes w U S k D /\ n <= MAX 4 w /\ (!i. i < n ==> a i IN D)
     ==> tr_tensor_diagonal_bit w U S (k + 1)
           (\s. f (\i. if i < n then a i s else F))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bit] THEN
  TRANS_TAC TR_TENSOR_DIAGONAL_MAKES_TRANS `D:(A->bool)->bool` THEN ASM_REWRITE_TAC[ONE] THEN
  MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `a:num->A->bool`; `f:(num->bool)->bool`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC] THEN
  MATCH_MP_TAC(CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
  REWRITE_TAC[IN_SING] THEN X_GEN_TAC `d:A->bool` THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\s:A. (f:(num->bool)->bool) (\i. if i < n then a i s else F)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_AVAILABLE_INSERT; IN_INSERT]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE = prove
 (`!w (U:A->bool) S k D n a f k' g.
     tr_tensor_diagonal_makes w U S k D /\ n <= MAX 4 w /\
     (!i. i < n ==> a i IN D) /\ k + 1 <= k' /\
     (!s. s IN U ==> f (\i. if i < n then a i s else F) = g s)
     ==> tr_tensor_diagonal_bit w U S k' g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. (f:(num->bool)->bool) (\i. if i < n then a i s else F)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `k + 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_MAKES_GATE_FIN]);;

let TR_TENSOR_DIAGONAL_BIT_GATE = prove
 (`!w (U:A->bool) S k (a:K->A->bool) Ix f.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S k (a i)) /\
     CARD Ix <= MAX 4 w
     ==> tr_tensor_diagonal_bit w U S (CARD Ix * k + 1)
           (\s. f (RESTRICTION Ix (\i. a i s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:K->bool`; `CARD(Ix:K->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->K` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "uniq"))) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(Ix:K->bool) * k`; `IMAGE (a:K->A->bool) Ix`; `CARD(Ix:K->bool)`;
    `\m:num. (a:K->A->bool) ((g:num->K) m)`;
    `\v:num->bool. (f:(K->bool)->bool)
        (RESTRICTION Ix (\i:K. v (@m:num. m < CARD(Ix:K->bool) /\ (g:num->K) m = i)))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAKES_RANGE; LE_REFL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RESTRICTION_EXTENSION]]);;

let TR_TENSOR_DIAGONAL_BIT_MAP = prove
 (`!w (U:A->bool) S k a f.
     tr_tensor_diagonal_bit w U S k a
     ==> tr_tensor_diagonal_bit w U S (k + 1) (\s. f (a s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE THEN
  MAP_EVERY EXISTS_TAC
   [`k:num`; `{a:A->bool}`; `1`; `\i:num. (a:A->bool)`;
    `\v:num->bool. (f:bool->bool) (v 0)`] THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_bit; IN_SING; LE_REFL; ARITH] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BIT_MAP2 = prove
 (`!w (U:A->bool) S k l a b f.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S (k + l + 1) (\s. f (a s) (b s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE THEN
  MAP_EVERY EXISTS_TAC
   [`k + l:num`; `{a:A->bool} UNION {b}`; `2`;
    `\i:num. if i = 0 then (a:A->bool) else b`;
    `\v:num->bool. (f:bool->bool->bool) (v 0) (v 1)`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_UNION]);;

let TR_TENSOR_DIAGONAL_BIT_MAP3 = prove
 (`!w (U:A->bool) S k l m a b c f.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b /\
     tr_tensor_diagonal_bit w U S m c
     ==> tr_tensor_diagonal_bit w U S (k + l + m + 1) (\s. f (a s) (b s) (c s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_GATE THEN
  MAP_EVERY EXISTS_TAC
   [`k + l + m:num`; `{a:A->bool} UNION {b} UNION {c}`; `3`;
    `\i:num. if i = 0 then (a:A->bool) else if i = 1 then b else c`;
    `\v:num->bool. (f:bool->bool->bool->bool) (v 0) (v 1) (v 2)`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_bit; TR_TENSOR_DIAGONAL_MAKES_UNION]);;

let TR_TENSOR_DIAGONAL_BIT_NOT = prove
 (`!w (U:A->bool) S k a.
     tr_tensor_diagonal_bit w U S k a
     ==> tr_tensor_diagonal_bit w U S (k + 1) (\s. ~a s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP]);;

let TR_TENSOR_DIAGONAL_BIT_AND = prove
 (`!w (U:A->bool) S k l a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S (k + l + 1) (\s. a s /\ b s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP2]);;

let TR_TENSOR_DIAGONAL_BIT_OR = prove
 (`!w (U:A->bool) S k l a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S (k + l + 1) (\s. a s \/ b s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP2]);;

let TR_TENSOR_DIAGONAL_BIT_EQ = prove
 (`!w (U:A->bool) S k l a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S (k + l + 1) (\s. a s <=> b s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP2]);;

let TR_TENSOR_DIAGONAL_TEST_IMP = prove
 (`!w (U:A->bool) S k l a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S (k + l + 1) (\s. a s ==> b s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP2]);;

let TR_TENSOR_DIAGONAL_TEST_ALL = prove
 (`!w (U:A->bool) S k (R:K->A->bool) Ix.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S k (R i))
     ==> tr_tensor_diagonal_bit w U S (CARD Ix * (k + 1))
           (\s. !i. i IN Ix ==> R i s)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NOT_IN_EMPTY; TR_TENSOR_DIAGONAL_BIT_CONST];
    MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; ARITH_RULE `SUC n * (k + 1) = k + n * (k + 1) + 1`;
      TR_TENSOR_DIAGONAL_BIT_AND; ETA_AX]]);;

let TR_TENSOR_DIAGONAL_TEST_EX = prove
 (`!w (U:A->bool) S k (R:K->A->bool) Ix.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S k (R i))
     ==> tr_tensor_diagonal_bit w U S (CARD Ix * (k + 1))
           (\s. ?i. i IN Ix /\ R i s)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:A`] FINITE_INDUCT_STRONG) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NOT_IN_EMPTY; TR_TENSOR_DIAGONAL_BIT_CONST];
    MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_CLAUSES; ARITH_RULE `SUC n * (k + 1) = k + n * (k + 1) + 1`;
      TR_TENSOR_DIAGONAL_BIT_OR; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Change of indexing set.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_signals_pull = new_definition
 `tr_tensor_diagonal_signals_pull (S:(A->bool)->bool) (f:B->A) = IMAGE (\b. b o f) S`;;

let TR_TENSOR_DIAGONAL_CODEC_PULL_SRC = prove
 (`!(c:diagonal_codec) (f:X->A).
     tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_codec_src c) f = tr_tensor_diagonal_codec_of_fn c f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_signals_pull; tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn; GSYM IMAGE_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]);;

let TR_TENSOR_DIAGONAL_MAKES_PULL = prove
 (`!w (U:A->bool) (V:B->bool) S k D (f:B->A).
     tr_tensor_diagonal_makes w U S k D /\ (!t. t IN V ==> f t IN U)
     ==> tr_tensor_diagonal_makes w V (tr_tensor_diagonal_signals_pull S f) k (tr_tensor_diagonal_signals_pull D f)`,
  ASM_SMT_TAC[tr_tensor_diagonal_signals_pull; TR_TENSOR_DIAGONAL_DSL_MAKES_PULL]);;

let TR_TENSOR_DIAGONAL_BIT_PULL = prove
 (`!w (U:A->bool) (V:B->bool) S k b (f:B->A).
     tr_tensor_diagonal_bit w U S k b /\ (!t. t IN V ==> f t IN U)
     ==> tr_tensor_diagonal_bit w V (tr_tensor_diagonal_signals_pull S f) k (\t. b (f t))`,
  REWRITE_TAC[tr_tensor_diagonal_bit] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `V:B->bool`; `S:(A->bool)->bool`; `k:num`;
                 `{b:A->bool}`; `f:B->A`] TR_TENSOR_DIAGONAL_MAKES_PULL) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_signals_pull; IMAGE_CLAUSES; o_DEF]);;

let TR_TENSOR_DIAGONAL_DIGITS_PULL = prove
 (`!w (U:A->bool) (V:B->bool) S k z (f:B->A).
     tr_tensor_diagonal_digits w U S k z /\ (!t. t IN V ==> f t IN U)
     ==> tr_tensor_diagonal_digits w V (tr_tensor_diagonal_signals_pull S f) k (\t. z (f t))`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:A->bool`; `V:B->bool`; `S:(A->bool)->bool`; `k:num`;
                 `\s:A. tr_tensor_diagonal_int_testbit ((z:A->int) s) i`; `f:B->A`] TR_TENSOR_DIAGONAL_BIT_PULL) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_PULL = prove
 (`!(c:(C->bool)#(D->bool)#(C->D->bool)) w (U:A->bool) (V:B->bool) S k x
    (f:B->A).
     tr_tensor_diagonal_codec_easy c w U S k x /\ (!t. t IN V ==> f t IN U)
     ==> tr_tensor_diagonal_codec_easy c w V (tr_tensor_diagonal_signals_pull S f) k (\t. x (f t))`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_PULL]);;

(* Composition through a codec c (labels of type T, carrier dom c).          *)

let TR_TENSOR_DIAGONAL_BIT_COMP = prove
 (`!(c:(T->bool)#(B->bool)#(T->B->bool)) w (U:X->bool) S k l b y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k b /\
     tr_tensor_diagonal_codec_easy c w U S l y /\ (!s. s IN U ==> y s IN tr_tensor_diagonal_codec_dom c)
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_len c * l + k) (\s. b (y s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AFTER THEN
  EXISTS_TAC `tr_tensor_diagonal_codec_of_fn (c:(T->bool)#(B->bool)#(T->B->bool)) (y:X->T)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_CODEC_PULL_SRC] THEN
    MP_TAC(ISPECL [`w:num`; `tr_tensor_diagonal_codec_dom (c:(T->bool)#(B->bool)#(T->B->bool))`;
                   `U:X->bool`; `tr_tensor_diagonal_codec_src (c:(T->bool)#(B->bool)#(T->B->bool))`;
                   `k:num`; `b:T->bool`; `y:X->T`] TR_TENSOR_DIAGONAL_BIT_PULL) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MAKE THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_DIGITS_COMP = prove
 (`!(c:(T->bool)#(B->bool)#(T->B->bool)) w (U:X->bool) S k l z y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_digits w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k z /\
     tr_tensor_diagonal_codec_easy c w U S l y /\ (!s. s IN U ==> y s IN tr_tensor_diagonal_codec_dom c)
     ==> tr_tensor_diagonal_digits w U S (tr_tensor_diagonal_codec_len c * l + k) (\s. z (y s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`c:(T->bool)#(B->bool)#(T->B->bool)`; `w:num`; `U:X->bool`;
                 `S:(X->bool)->bool`; `k:num`; `l:num`;
                 `\a:T. tr_tensor_diagonal_int_testbit ((z:T->int) a) i`; `y:X->T`] TR_TENSOR_DIAGONAL_BIT_COMP) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_digits]) THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_COMP = prove
 (`!(c:(T->bool)#(B->bool)#(T->B->bool)) (d:(A->bool)#(C->bool)#(A->C->bool))
    w (U:X->bool) S k l x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy d w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k x /\
     tr_tensor_diagonal_codec_easy c w U S l y /\ (!s. s IN U ==> y s IN tr_tensor_diagonal_codec_dom c)
     ==> tr_tensor_diagonal_codec_easy d w U S (tr_tensor_diagonal_codec_len c * l + k) (\s. x (y s))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [tr_tensor_diagonal_codec_easy] THEN
  X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:(T->bool)#(B->bool)#(T->B->bool)`; `w:num`; `U:X->bool`;
                 `S:(X->bool)->bool`; `k:num`; `l:num`;
                 `\a:T. tr_tensor_diagonal_codec_val (d:(A->bool)#(C->bool)#(A->C->bool)) ((x:T->A) a) i`;
                 `y:X->T`] TR_TENSOR_DIAGONAL_BIT_COMP) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy]);;

(* Composition with raw words u s : B->bool on a finite set Ix of bits.      *)

let TR_TENSOR_DIAGONAL_BIT_COMP_WORD = prove
 (`!w (W:(B->bool)->bool) Ix k b (U:X->bool) S l u.
     FINITE Ix /\ tr_tensor_diagonal_bit w W (tr_tensor_diagonal_coords Ix) k b /\
     (!s. s IN U ==> u s IN W) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S l (\s. u s i))
     ==> tr_tensor_diagonal_bit w U S (CARD Ix * l + k) (\s. b (u s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AFTER THEN
  EXISTS_TAC `IMAGE (\i:B s:X. (u:X->B->bool) s i) Ix` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `IMAGE (\i:B s:X. (u:X->B->bool) s i) Ix =
                  tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_coords Ix) u` SUBST1_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_signals_pull; tr_tensor_diagonal_coords; GSYM IMAGE_o] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM];
      MP_TAC(ISPECL [`w:num`; `W:(B->bool)->bool`; `U:X->bool`;
                     `tr_tensor_diagonal_coords (Ix:B->bool)`; `k:num`; `b:(B->bool)->bool`;
                     `u:X->B->bool`] TR_TENSOR_DIAGONAL_BIT_PULL) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_RANGE THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_TEST_REWIRE = prove
 (`!w (W:(B->bool)->bool) Ix k b (U:X->bool) S u.
     FINITE Ix /\ tr_tensor_diagonal_bit w W (tr_tensor_diagonal_coords Ix) k b /\
     (!s. s IN U ==> u s IN W) /\
     (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S 0 (\s. u s i))
     ==> tr_tensor_diagonal_bit w U S k (\s. b (u s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `W:(B->bool)->bool`; `Ix:B->bool`; `k:num`;
                 `b:(B->bool)->bool`; `U:X->bool`; `S:(X->bool)->bool`; `0`;
                 `u:X->B->bool`] TR_TENSOR_DIAGONAL_BIT_COMP_WORD) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]);;

(* Derivations on an image extend to the whole type (no promise needed).     *)

let TR_TENSOR_DIAGONAL_DSL_LOGIC_MAKES_EXTEND = prove
 (`!w (V:B->bool) S k D.
     tr_tensor_diagonal_makes w V S k D
     ==> !(U:A->bool) (f:B->A) Sg.
           (!s. s IN S ==> ?t. t IN Sg /\ !x. x IN V ==> s x = t (f x))
           ==> ?E. tr_tensor_diagonal_makes w U Sg k E /\
                   !d. d IN D ==> ?e. e IN E /\ !x. x IN V ==> d x = e (f x)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAKES_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "stop") THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "sg") THEN
    EXISTS_TAC `tr_tensor_diagonal_available (Sg:(A->bool)->bool)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_RULES];
      X_GEN_TAC `d:B->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "stop" (MP_TAC o SPEC `d:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:B->bool` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC) o
        REWRITE_RULE[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]) THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]]];
    MAP_EVERY X_GEN_TAC [`S:(B->bool)->bool`; `k:num`; `D:(B->bool)->bool`;
                         `n:num`; `a:num->B->bool`; `g:(num->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "av") (LABEL_TAC "ih"))) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "sg") THEN
    SUBGOAL_THEN
     `?b:num->A->bool. !i. i < n ==> b i IN tr_tensor_diagonal_available Sg /\
                                    !x:B. x IN V ==> (a:num->B->bool) i x = b i ((f:B->A) x)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "av" (MP_TAC o C MATCH_MP (ASSUME `i < n`)) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:bool` ASSUME_TAC) o
        REWRITE_RULE[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CASES]) THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_INC];
        EXISTS_TAC `\x:A. (b:bool)` THEN
        ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_AVAILABLE_CONST]];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL [`U:A->bool`; `f:B->A`;
      `(\y:A. (g:(num->bool)->bool) (\i. if i < n then (b:num->A->bool) i y else F)) INSERT
       (Sg:(A->bool)->bool)`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN CONJ_TAC THENL
       [EXISTS_TAC `\y:A. (g:(num->bool)->bool)
                       (\i. if i < n then (b:num->A->bool) i y else F)` THEN
        ASM_SMT_TAC[FUN_EQ_THM];
        ASM_SMT_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `E:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_MAKES_RULES)) THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `b:num->A->bool`; `g:(num->bool)->bool`] THEN
      ASM_SIMP_TAC[]]]);;

let TR_TENSOR_DIAGONAL_MAKES_EXTEND = prove
 (`!w (V:B->bool) (U:A->bool) S k D (f:B->A) Sg.
     tr_tensor_diagonal_makes w V S k D /\
     (!s. s IN S ==> ?t. t IN Sg /\ !x. x IN V ==> s x = t (f x))
     ==> ?E. tr_tensor_diagonal_makes w U Sg k E /\
             !d. d IN D ==> ?e. e IN E /\ !x. x IN V ==> d x = e (f x)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_MAKES_EXTEND]);;

let TR_TENSOR_DIAGONAL_BIT_EXTEND = prove
 (`!w (V:B->bool) (U:A->bool) S k b (f:B->A).
     tr_tensor_diagonal_bit w V (tr_tensor_diagonal_signals_pull S f) k b
     ==> ?a. tr_tensor_diagonal_bit w U S k a /\ !t. t IN V ==> a (f t) = b t`,
  REWRITE_TAC[tr_tensor_diagonal_bit] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `V:B->bool`; `U:A->bool`;
                 `tr_tensor_diagonal_signals_pull (S:(A->bool)->bool) (f:B->A)`; `k:num`;
                 `{b:B->bool}`; `f:B->A`; `S:(A->bool)->bool`] TR_TENSOR_DIAGONAL_MAKES_EXTEND) THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN ANTS_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_signals_pull; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[o_THM];
    DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:A->bool` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_SUB]]);;

let TR_TENSOR_DIAGONAL_COORDS_PULL_VAL = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_signals_pull (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) (tr_tensor_diagonal_codec_val c) =
     tr_tensor_diagonal_codec_src c`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_signals_pull; tr_tensor_diagonal_coords; tr_tensor_diagonal_codec_src; tr_tensor_diagonal_codec_of_fn;
              GSYM IMAGE_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM]);;

let TR_TENSOR_DIAGONAL_BIT_EXTEND_SRC = prove
 (`!(c:diagonal_codec) w k b.
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) k b
     ==> ?a. tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) k a /\
             !x. x IN tr_tensor_diagonal_codec_dom c ==> a (tr_tensor_diagonal_codec_val c x) = b x`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_EXTEND; ETA_AX; TR_TENSOR_DIAGONAL_COORDS_PULL_VAL]);;

(* ------------------------------------------------------------------------- *)
(* Decisions and case splits.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BIT_ITE = prove
 (`!w (U:A->bool) S k l m P a b.
     tr_tensor_diagonal_bit w U S k P /\ tr_tensor_diagonal_bit w U S l a /\ tr_tensor_diagonal_bit w U S m b
     ==> tr_tensor_diagonal_bit w U S (k + l + m + 1) (\s. if P s then a s else b s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MAP3]);;

let TR_TENSOR_DIAGONAL_DIGITS_ITE = prove
 (`!w (U:A->bool) S k l m P x y.
     tr_tensor_diagonal_bit w U S k P /\ tr_tensor_diagonal_digits w U S l x /\ tr_tensor_diagonal_digits w U S m y
     ==> tr_tensor_diagonal_digits w U S (k + l + m + 1) (\s. if P s then x s else y s)`,
  REWRITE_TAC[tr_tensor_diagonal_digits] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN ASM_SIMP_TAC[COND_RATOR; TR_TENSOR_DIAGONAL_BIT_ITE]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_ITE = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k l m P x y.
     tr_tensor_diagonal_bit w U S k P /\ tr_tensor_diagonal_codec_easy c w U S l x /\ tr_tensor_diagonal_codec_easy c w U S m y
     ==> tr_tensor_diagonal_codec_easy c w U S (k + l + m + 1) (\s. if P s then x s else y s)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN ASM_SIMP_TAC[COND_RATOR; TR_TENSOR_DIAGONAL_BIT_ITE]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LIFT = prove
 (`!w (V:A->bool) U S k a.
     tr_tensor_diagonal_bit w V S k a ==> ?e. tr_tensor_diagonal_bit w U S k e /\ !x. x IN V ==> e x = a x`,
  REWRITE_TAC[tr_tensor_diagonal_bit] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `V:A->bool`; `U:A->bool`; `S:(A->bool)->bool`; `k:num`;
                 `{a:A->bool}`; `\x:A. x`; `S:(A->bool)->bool`] TR_TENSOR_DIAGONAL_MAKES_EXTEND) THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `E:(A->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:A->bool` THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAKES_SUB]]);;

let TR_TENSOR_DIAGONAL_BIT_BY_CASES = prove
 (`!w (U:A->bool) S k l m P a.
     tr_tensor_diagonal_bit w U S k P /\
     tr_tensor_diagonal_bit w {s | s IN U /\ P s} S l a /\
     tr_tensor_diagonal_bit w {s | s IN U /\ ~P s} S m a
     ==> tr_tensor_diagonal_bit w U S (k + l + m + 1) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `{s | s IN U /\ (P:A->bool) s}`; `U:A->bool`;
                 `S:(A->bool)->bool`; `l:num`; `a:A->bool`] TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`w:num`; `{s | s IN U /\ ~(P:A->bool) s}`; `U:A->bool`;
                 `S:(A->bool)->bool`; `m:num`; `a:A->bool`] TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:A. if P s then e1 s else (e2:A->bool) s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_ITE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_DIGITS_BY_CASES = prove
 (`!w (U:A->bool) S k l m P x.
     tr_tensor_diagonal_bit w U S k P /\
     tr_tensor_diagonal_digits w {s | s IN U /\ P s} S l x /\
     tr_tensor_diagonal_digits w {s | s IN U /\ ~P s} S m x
     ==> tr_tensor_diagonal_digits w U S (k + l + m + 1) x`,
  ASM_SMT_TAC[tr_tensor_diagonal_digits; TR_TENSOR_DIAGONAL_BIT_BY_CASES]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_BY_CASES = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k l m P x.
     tr_tensor_diagonal_bit w U S k P /\
     tr_tensor_diagonal_codec_easy c w {s | s IN U /\ P s} S l x /\
     tr_tensor_diagonal_codec_easy c w {s | s IN U /\ ~P s} S m x
     ==> tr_tensor_diagonal_codec_easy c w U S (k + l + m + 1) x`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_BIT_BY_CASES]);;

(* ------------------------------------------------------------------------- *)
(* Structured labels: equality tests and gates through a short codec.        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_DSL_LOGIC_DECODE = prove
 (`!(c:diagonal_codec) x u.
     tr_tensor_diagonal_codec c /\ x IN tr_tensor_diagonal_codec_dom c /\
     (!i. i IN tr_tensor_diagonal_codec_idx c ==> u i = tr_tensor_diagonal_codec_val c x i)
     ==> (@a. a IN tr_tensor_diagonal_codec_dom c /\
              !i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_val c a i = u i) = x`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_EQ = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k l x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\ tr_tensor_diagonal_codec_easy c w U S l y /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c /\ y s IN tr_tensor_diagonal_codec_dom c)
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_len c * (k + l + 2)) (\s. x s = y s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:X. !i:B. i IN tr_tensor_diagonal_codec_idx c
                          ==> (tr_tensor_diagonal_codec_val (c:diagonal_codec)
                                 ((x:X->A) s) i <=>
                               tr_tensor_diagonal_codec_val c ((y:X->A) s) i)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `k + l + 2 = (k + l + 1) + 1` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_len] THEN
    MATCH_MP_TAC(INST_TYPE [`:X`,`:A`; `:B`,`:K`] TR_TENSOR_DIAGONAL_TEST_ALL) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_easy]) THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[tr_tensor_diagonal_codec]]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x a.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c) /\ a IN tr_tensor_diagonal_codec_dom c
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_len c * (k + 2)) (\s. x s = a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `U:X->bool`;
                 `S:(X->bool)->bool`; `k:num`; `0`; `x:X->A`; `\s:X. (a:A)`]
         TR_TENSOR_DIAGONAL_CODEC_EASY_EQ) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; ADD_CLAUSES]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GATE = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x f.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c) /\ tr_tensor_diagonal_codec_len c <= MAX 4 w
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_len c * k + 1) (\s. f (x s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_codec_len c * k + 1)
      (\s:X. (f:A->bool)
         (@a. a IN tr_tensor_diagonal_codec_dom c /\
              !i. i IN tr_tensor_diagonal_codec_idx c
                  ==> tr_tensor_diagonal_codec_val c a i =
                      RESTRICTION (tr_tensor_diagonal_codec_idx c)
                        (\i. tr_tensor_diagonal_codec_val (c:diagonal_codec)
                               ((x:X->A) s) i) i))`
  MP_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_codec_len] THEN
    MP_TAC(ISPECL [`w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`;
                   `\i:B s:X. tr_tensor_diagonal_codec_val (c:diagonal_codec) ((x:X->A) s) i`;
                   `tr_tensor_diagonal_codec_idx (c:diagonal_codec)`;
                   `\u:B->bool. (f:A->bool)
                      (@a. a IN tr_tensor_diagonal_codec_dom c /\
                           !i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_val c a i = u i)`]
           TR_TENSOR_DIAGONAL_BIT_GATE) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_len;
      tr_tensor_diagonal_codec];
    DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_DECODE THEN ASM_SIMP_TAC[RESTRICTION]]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_DIGITS = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x (f:A->int).
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c) /\ tr_tensor_diagonal_codec_len c <= MAX 4 w
     ==> tr_tensor_diagonal_digits w U S (tr_tensor_diagonal_codec_len c * k + 1) (\s. f (x s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`; `x:X->A`;
                 `\a:A. tr_tensor_diagonal_int_testbit ((f:A->int) a) i`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_EASY = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k x (f:A->C).
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_easy c w U S k x /\
     (!s. s IN U ==> x s IN tr_tensor_diagonal_codec_dom c) /\ tr_tensor_diagonal_codec_len c <= MAX 4 w
     ==> tr_tensor_diagonal_codec_easy d w U S (tr_tensor_diagonal_codec_len c * k + 1) (\s. f (x s))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [tr_tensor_diagonal_codec_easy] THEN
  X_GEN_TAC `j:D` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`; `x:X->A`;
                 `\a:A. tr_tensor_diagonal_codec_val (d:(C->bool)#(D->bool)#(C->D->bool))
                          ((f:A->C) a) j`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE) THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_SHORT = prove
 (`!(c:diagonal_codec) w.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_len c <= MAX 4 w
     ==> tr_tensor_diagonal_codec_fast c w (tr_tensor_diagonal_codec_len c + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_fast; ARITH_RULE `n <= n + 1`] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) (tr_tensor_diagonal_codec_len c + 1)
      (\u. RESTRICTION (tr_tensor_diagonal_codec_idx c) (\i. u i) IN
           tr_tensor_diagonal_codec_range (c:diagonal_codec))` MP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_len (c:diagonal_codec) * 0 + 1` THEN
    CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_len] THEN
    MP_TAC(ISPECL [`w:num`; `(:B->bool)`;
                   `tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`;
                   `0`; `\i:B u:B->bool. u i`; `tr_tensor_diagonal_codec_idx (c:diagonal_codec)`;
                   `\v:B->bool. v IN tr_tensor_diagonal_codec_range (c:diagonal_codec)`]
           TR_TENSOR_DIAGONAL_BIT_GATE) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec;
      TR_TENSOR_DIAGONAL_BIT_COORD];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BIT_CONGR; TR_TENSOR_DIAGONAL_DSL_RANGE_LOCAL; RESTRICTION]]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_COORDS_LOCAL = prove
 (`!w (W:(B->bool)->bool) Ix k b u v.
     tr_tensor_diagonal_bit w W (tr_tensor_diagonal_coords Ix) k b /\ u IN W /\ v IN W /\
     (!i. i IN Ix ==> u i = v i)
     ==> b u = b v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSL_LOGIC_BIT_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `W:(B->bool)->bool`; `tr_tensor_diagonal_coords (Ix:B->bool)`;
                        `k:num`] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_coords; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_EXISTS = prove
 (`!(c:diagonal_codec) w k l R.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) l R
     ==> tr_tensor_diagonal_bit w (:B->bool) (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) (k + l + 1)
           (\u. ?a. a IN tr_tensor_diagonal_codec_dom c /\
                    (!i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_codec_val c a i = u i) /\
                    R a)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BIT_EXTEND_SRC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:B->bool. u IN tr_tensor_diagonal_codec_range (c:diagonal_codec) /\ a u` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_COORDS_LOCAL]);;

(* ------------------------------------------------------------------------- *)
(* Words and bits.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_LEN_WORD = prove
 (`!Ix:B->bool. tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_word Ix) = CARD Ix`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_WORD = prove
 (`!(Ix:B->bool) w. FINITE Ix ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_word Ix) w (CARD Ix)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_WORD; LE_REFL] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_range; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\u:B->bool. T` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST; IN_UNIV] THEN ASM_SMT_TAC[IN;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_BOOL = prove
 (`tr_tensor_diagonal_codec_len tr_tensor_diagonal_codec_bool = 1`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; CARD_SING]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_BOOL_IFF = prove
 (`!w (U:X->bool) S k a.
     tr_tensor_diagonal_codec_easy tr_tensor_diagonal_codec_bool w U S k a <=> tr_tensor_diagonal_bit w U S k a`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_SING;
              FORALL_UNWIND_THM2; ETA_AX]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL = prove
 (`!w. tr_tensor_diagonal_codec_fast tr_tensor_diagonal_codec_bool w 1`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_BOOL;
    LE_REFL; tr_tensor_diagonal_codec_bool; tr_tensor_diagonal_codec_range;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; IN_UNIV; IN_SING; FORALL_UNWIND_THM2] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\u:1->bool. T` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST; IN_UNIV] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Repacking: restrict (also along a bijection), subtype.                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_LEN_RESTRICT = prove
 (`!(c:diagonal_codec) (f:C->A) Y.
     tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_restrict c f Y) = tr_tensor_diagonal_codec_len c`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_LEN_SUBTYPE = prove
 (`!(c:diagonal_codec) p.
     tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_subtype c p) = tr_tensor_diagonal_codec_len c`,
  REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_subtype; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_RESTRICT_IFF = prove
 (`!(c:diagonal_codec) (f:C->A) Y w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_restrict c f Y) w U S k z <=>
     tr_tensor_diagonal_codec_easy c w U S k (\s. f (z s))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_SUBTYPE_IFF = prove
 (`!(c:diagonal_codec) p w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_subtype c p) w U S k z <=>
     tr_tensor_diagonal_codec_easy c w U S k z`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_subtype; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_RESTRICT = prove
 (`!(c:diagonal_codec) (f:C->A) Y w k l.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     (!y. y IN Y ==> f y IN tr_tensor_diagonal_codec_dom c) /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) l (\x. ?y. y IN Y /\ f y = x)
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_restrict c f Y) w (k + l + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_RESTRICT] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_fast]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `k:num`; `l:num`;
                 `\x:A. ?y:C. y IN Y /\ (f:C->A) y = x`]
         TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_EXISTS) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `u:B->bool` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_EQUIV = prove
 (`!(c:diagonal_codec) (f:C->A) Y w k.
     tr_tensor_diagonal_codec_fast c w k /\
     (!y. y IN Y ==> f y IN tr_tensor_diagonal_codec_dom c) /\
     (!x. x IN tr_tensor_diagonal_codec_dom c ==> ?y. y IN Y /\ f y = x)
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_restrict c f Y) w k`,
  REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_RESTRICT] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:B->bool. u IN tr_tensor_diagonal_codec_range (c:diagonal_codec)` THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `u:B->bool` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_SUBTYPE = prove
 (`!(c:diagonal_codec) p w k l.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k /\
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom c) (tr_tensor_diagonal_codec_src c) l p
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_subtype c p) w (k + l + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_SUBTYPE] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_fast]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `w:num`; `k:num`; `l:num`;
                 `p:A->bool`] TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_EXISTS) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_subtype; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `u:B->bool` THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_LEN_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     FINITE (tr_tensor_diagonal_codec_idx c) /\ FINITE (tr_tensor_diagonal_codec_idx d)
     ==> tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_prod c d) = tr_tensor_diagonal_codec_len c + tr_tensor_diagonal_codec_len d`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_prod;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    CARD_UNION; FINITE_IMAGE; IN_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c d) w U S k z <=>
     tr_tensor_diagonal_codec_easy c w U S k (\s. FST (z s)) /\
     tr_tensor_diagonal_codec_easy d w U S k (\s. SND (z s))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k x z.
     tr_tensor_diagonal_codec_easy c w U S k x /\ tr_tensor_diagonal_codec_easy d w U S k z
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_prod c d) w U S k (\s. x s,z s)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; ETA_AX]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)) u.
     u IN tr_tensor_diagonal_codec_range (tr_tensor_diagonal_codec_prod c d) <=>
     (\j. u (INL j)) IN tr_tensor_diagonal_codec_range c /\ (\j. u (INR j)) IN tr_tensor_diagonal_codec_range d`,
  REWRITE_TAC[tr_tensor_diagonal_codec_range; tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM;
              EXISTS_PAIR_THM; IN_CROSS; FORALL_IN_UNION; FORALL_IN_IMAGE;
              tr_tensor_diagonal_sum_elim] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_TEST_REWIRE_RANGE = prove
 (`!(c:diagonal_codec) w k (U:X->bool) S u.
     FINITE (tr_tensor_diagonal_codec_idx c) /\
     tr_tensor_diagonal_bit w (:B->bool)
       (tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx c)) k
       (\v. v IN tr_tensor_diagonal_codec_range c) /\
     (!i. i IN tr_tensor_diagonal_codec_idx c ==> tr_tensor_diagonal_bit w U S 0 (\s. u s i))
     ==> tr_tensor_diagonal_bit w U S k (\s. u s IN tr_tensor_diagonal_codec_range c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `(:B->bool)`; `tr_tensor_diagonal_codec_idx (c:diagonal_codec)`; `k:num`;
                 `\v:B->bool. v IN tr_tensor_diagonal_codec_range (c:diagonal_codec)`;
                 `U:X->bool`; `S:(X->bool)->bool`; `u:X->B->bool`]
         TR_TENSOR_DIAGONAL_TEST_REWIRE) THEN
  ASM_REWRITE_TAC[IN_UNIV]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_PROD = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w k l.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_fast c w k /\ tr_tensor_diagonal_codec_fast d w l
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_prod c d) w (k + l + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) /\
                FINITE (tr_tensor_diagonal_codec_idx (d:(C->bool)#(D->bool)#(C->D->bool)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_fast]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:(B+D)->bool.
                (\j. u (INL j)) IN tr_tensor_diagonal_codec_range (c:diagonal_codec) /\
                (\j. u (INR j)) IN tr_tensor_diagonal_codec_range (d:(C->bool)#(D->bool)#(C->D->bool))` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_PROD] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_REWIRE_RANGE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FUN_IN_IMAGE];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_REWIRE_RANGE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:D` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_prod; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Arrays.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_LEN_PI = prove
 (`!(Ix:K->bool) (e:K->diagonal_codec).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (tr_tensor_diagonal_codec_idx (e i)))
     ==> tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_pi Ix e) = nsum Ix (\i. tr_tensor_diagonal_codec_len (e i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
  MATCH_MP_TAC CARD_PRODUCT_DEPENDENT_NSUM THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF = prove
 (`!(Ix:K->bool) (e:K->diagonal_codec) w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_pi Ix e) w U S k z <=>
     !i. i IN Ix ==> tr_tensor_diagonal_codec_easy (e i) w U S k (\s. z s i)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_pi;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_GSPEC; RIGHT_IMP_FORALL_THM; IMP_CONJ]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_PI = prove
 (`!(Ix:K->bool) (e:K->diagonal_codec) u.
     u IN tr_tensor_diagonal_codec_range (tr_tensor_diagonal_codec_pi Ix e) <=>
     !i. i IN Ix ==> (\j. u (i,j)) IN tr_tensor_diagonal_codec_range (e i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; tr_tensor_diagonal_codec_pi;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:K->A`) THEN
    EXISTS_TAC `RESTRICTION Ix (a:K->A)` THEN
    ASM_SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_PI = prove
 (`!(Ix:K->bool) (e:K->diagonal_codec) w k.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_codec (e i) /\ tr_tensor_diagonal_codec_fast (e i) w k)
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_pi Ix e) w (CARD Ix * (k + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==> FINITE (tr_tensor_diagonal_codec_idx ((e:K->diagonal_codec) i))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_fast]) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_PI; NSUM_BOUND];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:(K#B)->bool. !i. i IN Ix ==>
      (\j. u (i,j)) IN tr_tensor_diagonal_codec_range ((e:K->diagonal_codec) i)` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_PI; TR_TENSOR_DIAGONAL_TEST_ALL;
    TR_TENSOR_DIAGONAL_TEST_REWIRE_RANGE; TR_TENSOR_DIAGONAL_BIT_COORD; tr_tensor_diagonal_codec_pi;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_PAIR_THM]);;

(* ------------------------------------------------------------------------- *)
(* Options.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_LEN_OPTION = prove
 (`!c:diagonal_codec.
     FINITE (tr_tensor_diagonal_codec_idx c)
     ==> tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option c) = 1 + tr_tensor_diagonal_codec_len c`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_len; tr_tensor_diagonal_codec_option;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    CARD_CLAUSES; FINITE_IMAGE; IN_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_SOME = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x.
     tr_tensor_diagonal_codec_easy c w U S k x
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option c) w U S k (\s. SOME (x s))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_INSERT;
              FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_option_elim; option_DISTINCT;
              TR_TENSOR_DIAGONAL_BIT_CONST]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_IS_SOME = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option c) w U S k z
     ==> tr_tensor_diagonal_bit w U S k (\s. ~(z s = NONE))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_option;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_INSERT; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_OF_SOME = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k x.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option c) w U S k (\s. SOME (x s))
     ==> tr_tensor_diagonal_codec_easy c w U S k x`,
  SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_option;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
    tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_OPTION_GET = prove
 (`!a:A. tr_tensor_diagonal_option_get (SOME a) = a`,
  ASM_SMT_TAC[tr_tensor_diagonal_option_get]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GET = prove
 (`!(c:diagonal_codec) w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option c) w U S k z /\
     (!s. s IN U ==> ~(z s = NONE))
     ==> tr_tensor_diagonal_codec_easy c w U S k (\s. tr_tensor_diagonal_option_get (z s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_INSERT;
              FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim] THEN
  STRIP_TAC THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:X. tr_tensor_diagonal_option_elim (\j:B. F)
                (tr_tensor_diagonal_codec_val (c:diagonal_codec))
                ((z:X->A option) s) j` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:A. (z:X->A option) s = SOME a` (X_CHOOSE_THEN `a:A` SUBST1_TAC)
  THENL [ASM_SMT_TAC[cases "option"]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_option_elim; TR_TENSOR_DIAGONAL_DSL_LOGIC_OPTION_GET]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_OPTION = prove
 (`!(c:diagonal_codec) u.
     u IN tr_tensor_diagonal_codec_range (tr_tensor_diagonal_codec_option c) <=>
     if u (INL one) then (\j. u (INR j)) IN tr_tensor_diagonal_codec_range c
     else !j. j IN tr_tensor_diagonal_codec_idx c ==> ~u (INR j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_range; tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
  REWRITE_TAC[EXISTS_IN_INSERT; EXISTS_IN_IMAGE; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_OPTION = prove
 (`!(c:diagonal_codec) w k.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_option c) w (3 * k + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (c:diagonal_codec))`
  ASSUME_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_codec]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_fast]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_CODEC_LEN_OPTION] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\u:(1+B)->bool.
     if u (INL one)
     then (\j. u (INR j)) IN tr_tensor_diagonal_codec_range (c:diagonal_codec)
     else !j. j IN tr_tensor_diagonal_codec_idx c ==> ~u (INR j)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_RANGE_OPTION] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `0 + k + CARD (tr_tensor_diagonal_codec_idx (c:diagonal_codec)) * (1 + 1) + 1` THEN
  CONJ_TAC THENL
   [ALL_TAC; RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec_len]) THEN ASM_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_ITE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_INSERT];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_REWIRE_RANGE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FUN_IN_IMAGE];
    MATCH_MP_TAC(INST_TYPE [`:(1+B)->bool`,`:A`; `:B`,`:K`] TR_TENSOR_DIAGONAL_TEST_ALL) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:num`; `(:(1+B)->bool)`;
                   `tr_tensor_diagonal_coords (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_option
                      (c:diagonal_codec)))`; `0`;
                   `\u:(1+B)->bool. u (INR j)`] TR_TENSOR_DIAGONAL_BIT_NOT) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COORD THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Tagged sums.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_CODEC_EASY_GET_LEFT_Q = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k z
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option c) w U S k
           (\s. tr_tensor_diagonal_sum_elim SOME (\y:C. NONE) (z s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_sum; TR_TENSOR_DIAGONAL_CODEC_EASY_RESTRICT_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN
  STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
  EXISTS_TAC `\s:X. FST (tr_tensor_diagonal_sum_elim (\x:A. SOME x,(NONE:C option))
                          (\y:C. (NONE:A option),SOME y) ((z:X->A+C) s))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
  SPEC_TAC(`(z:X->A+C) s`,`v:A+C`) THEN MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GET_RIGHT_Q = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k z
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option d) w U S k
           (\s. tr_tensor_diagonal_sum_elim (\x:A. NONE) SOME (z s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_sum; TR_TENSOR_DIAGONAL_CODEC_EASY_RESTRICT_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN
  STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
  EXISTS_TAC `\s:X. SND (tr_tensor_diagonal_sum_elim (\x:A. SOME x,(NONE:C option))
                          (\y:C. (NONE:A option),SOME y) ((z:X->A+C) s))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
  SPEC_TAC(`(z:X->A+C) s`,`v:A+C`) THEN MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_IS_LEFT = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k z
     ==> tr_tensor_diagonal_bit w U S k (\s. ?a. z s = INL a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EASY_GET_LEFT_Q) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EASY_IS_SOME) THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:X` THEN DISCH_TAC THEN
  SPEC_TAC(`(z:X->A+C) s`,`v:A+C`) THEN ASM_SMT_TAC[sum_INDUCT; tr_tensor_diagonal_sum_elim]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GET_LEFT = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k z /\
     (!s. s IN U ==> ?a. z s = INL a)
     ==> tr_tensor_diagonal_codec_easy c w U S k (\s. OUTL (z s))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_GET_LEFT_Q; TR_TENSOR_DIAGONAL_CODEC_EASY_GET;
    tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR;
    TR_TENSOR_DIAGONAL_DSL_LOGIC_OPTION_GET; OUTL]);;

let TR_TENSOR_DIAGONAL_CODEC_EASY_GET_RIGHT = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_sum c d) w U S k z /\
     (!s. s IN U ==> ?b. z s = INR b)
     ==> tr_tensor_diagonal_codec_easy d w U S k (\s. OUTR (z s))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_GET_RIGHT_Q; TR_TENSOR_DIAGONAL_CODEC_EASY_GET;
    tr_tensor_diagonal_sum_elim;
    TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR; TR_TENSOR_DIAGONAL_DSL_LOGIC_OPTION_GET; OUTR]);;

let TR_TENSOR_DIAGONAL_DSL_LOGIC_SUM_TAG = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)) w.
     tr_tensor_diagonal_bit w (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option c) (tr_tensor_diagonal_codec_option d)))
       (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option c) (tr_tensor_diagonal_codec_option d))) 1
       (\x. ?y. y IN IMAGE INL (tr_tensor_diagonal_codec_dom c) UNION IMAGE INR (tr_tensor_diagonal_codec_dom d) /\
                tr_tensor_diagonal_sum_elim (\x:A. SOME x,(NONE:C option))
                            (\y:C. (NONE:A option),SOME y) y = x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC
   `\x. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option c) (tr_tensor_diagonal_codec_option d)) x
          (INL (INL one)) <=>
        ~(tr_tensor_diagonal_codec_val (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option
                          (c:diagonal_codec))
                          (tr_tensor_diagonal_codec_option (d:(C->bool)#(D->bool)#(C->D->bool)))) x
            (INR (INL one)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(REWRITE_RULE[ADD_CLAUSES]
     (INST [`0`,`k:num`; `0`,`l:num`; `\p q:bool. p <=> ~q`,`f:bool->bool->bool`]
           (SPEC_ALL TR_TENSOR_DIAGONAL_BIT_MAP2)))) THEN
    CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_SRC THEN
    ASM_SMT_TAC[tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_option;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      IN_IMAGE];
    REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_option;
                TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; tr_tensor_diagonal_sum_elim] THEN
    MAP_EVERY X_GEN_TAC [`x1:A option`; `x2:C option`] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; EXISTS_IN_UNION; EXISTS_IN_IMAGE; tr_tensor_diagonal_sum_elim;
                PAIR_EQ] THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_CODEC_FAST_SUM = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool))
    w k l.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec d /\ tr_tensor_diagonal_codec_fast c w k /\ tr_tensor_diagonal_codec_fast d w l
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_sum c d) w (3 * (k + l) + 5)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_codec_sum] THEN
  SUBGOAL_THEN `3 * (k + l) + 5 = ((3 * k + 1) + (3 * l + 1) + 1) + 1 + 1`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_RESTRICT THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_OPTION];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_CODEC_FAST_OPTION];
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_codec_prod;
                tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; IN_INSERT; IN_IMAGE] THEN
    MESON_TAC[];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_LOGIC_SUM_TAG]]);;
