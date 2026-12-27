(* ------------------------------------------------------------------------- *)
(* The separator scheme: a label records the block keys of 4096 b merging    *)
(* rounds and the round certificates of                                      *)
(* Tensor/tr_tensor_diagonal_separator_round.ml; the local test checks the   *)
(* start (own name), each round certificate and the merge of each round.     *)
(* Valid labellings exist uniquely and their last keys satisfy               *)
(* tr_tensor_diagonal_cut (TR_TENSOR_DIAGONAL_SEPARATOR_CERTIFICATE); this   *)
(* gives a separator scheme (TR_TENSOR_DIAGONAL_SEPARATOR_SCHEME) with an    *)
(* alphabet of size at most (M+2) EXP e, hence the existence of separator    *)
(* schemes (TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP).                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_spec.ml and  *)
(* Tensor/tr_tensor_diagonal_separator_round.ml):                            *)
(* - Write RL for the HOL type of round labels,                              *)
(*     (num#num#num#(num->num))#(((num+num+num)option)option->               *)
(*       (num#num)#num#num).                                                 *)
(*   The labels are the set tr_tensor_diagonal_separator_label M t of pairs  *)
(*   (k,c) of type (num->num)#(num->RL): k EXTENSIONAL on the numbers below  *)
(*   t+1 with values below M, c EXTENSIONAL on the numbers below t with      *)
(*   values in tr_tensor_diagonal_separator_round_label M.                   *)
(* - tr_tensor_diagonal_separator_test and                                   *)
(*   tr_tensor_diagonal_separator_valid take M and t explicitly,             *)
(*   tr_tensor_diagonal_separator_key takes t. The round i < t is tested at  *)
(*   the key at i and gives the key at i + 1; the last key is the one at t.  *)
(* - tr_tensor_diagonal_separator_valid takes the vertex set V; the          *)
(*   labelling s is a function A->(num->num)#(num->RL) whose typing on V is  *)
(*   a hypothesis where it matters. Existential uniqueness of s is           *)
(*   tr_tensor_diagonal_unique_labelling V                                   *)
(*   (tr_tensor_diagonal_separator_label M t).                               *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_CERTIFICATE has the typing as hypotheses:  *)
(*   FINITE V, tr_tensor_diagonal_map V G, n v < M on V, injectivity of n    *)
(*   on V.                                                                   *)
(* - The scheme is the data tr_tensor_diagonal_separator_scheme M Q b (a     *)
(*   record of type ((num->num)#(num->RL))tr_tensor_diagonal_sep_scheme);    *)
(*   that it is a separator scheme is the theorem                            *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_SCHEME (under 2 a <= Q, 4 Q <= 2 EXP b     *)
(*   and a lower bound on K). Schemes with alphabets of numbers are reached  *)
(*   through TR_TENSOR_DIAGONAL_SEP_SCHEME_TO_NUM.                           *)
(* - TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP states the existence of  *)
(*   separator schemes itself (for every a some K > 0 and e, and for every   *)
(*   M a valid separator scheme with an alphabet of at most (M + 2) EXP e    *)
(*   numbers): no proposition names it.                                      *)
(* - TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LABEL_CARD: the label set is  *)
(*   FINITE, and the bound is on its CARD.                                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_round.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Labels, the local test, valid labellings.                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_label = new_definition
 `tr_tensor_diagonal_separator_label M t =
    cartesian_product {i:num | i < t + 1} (\i. {j:num | j < M}) CROSS
    cartesian_product {i:num | i < t} (\i. tr_tensor_diagonal_separator_round_label M)`;;

let tr_tensor_diagonal_separator_test = new_definition
 `tr_tensor_diagonal_separator_test M t Q
      (e:(num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)))#
         (num->(num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)))#num)) <=>
    FST (SND (FST e)) 0 = FST (FST e) /\
    !i. i < t
        ==> tr_tensor_diagonal_separator_round_test M Q
              (tr_tensor_diagonal_env_map
                 (\r:num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)).
                     FST r,FST (SND r) i,SND (SND r) i) e) /\
            FST (SND (FST e)) (i + 1) =
            tr_tensor_diagonal_separator_round_merge (SND (SND (FST e)) i)`;;

let tr_tensor_diagonal_separator_key = new_definition
 `tr_tensor_diagonal_separator_key t
      (r:(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) =
    FST r t`;;

let tr_tensor_diagonal_separator_valid = new_definition
 `tr_tensor_diagonal_separator_valid M t (V:A->bool) (G:A#num->A#num) (n:A->num) Q
      (s:A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) <=>
    !v. v IN V
        ==> tr_tensor_diagonal_separator_test M t Q (tr_tensor_diagonal_map_env G (\u. n u,s u) v)`;;

(* ------------------------------------------------------------------------- *)
(* The certificate: unique valid labellings, and their keys cut.             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_CUT_CONG = prove
 (`!(V:A->bool) G (name:A->I) key key' a K.
     tr_tensor_diagonal_map V G /\ (!v. v IN V ==> key v = key' v)
     ==> (tr_tensor_diagonal_cut V G name key a K <=> tr_tensor_diagonal_cut V G name key' a K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_cut] THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `key:A->I`; `key':A->I`] TR_TENSOR_DIAGONAL_SEPARATOR_PROG_PART_CONG) THEN
  MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `key:A->I`; `key':A->I`] TR_TENSOR_DIAGONAL_SEPARATOR_PROG_CROSS_CONG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b <=> b') /\ (c <=> c') ==> (a /\ b /\ c /\ d <=> a /\ b' /\ c' /\ d)`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LED_LT = prove
 (`!(V:A->bool) G (n:A->num) p M.
     tr_tensor_diagonal_separator_led V G n p /\ (!v. v IN V ==> n v < M)
     ==> !v. v IN V ==> p v < M`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_LED_TYPING);;

let TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LABEL_CARD = prove
 (`!M t. FINITE (tr_tensor_diagonal_separator_label M t) /\
         CARD (tr_tensor_diagonal_separator_label M t) <=
         (M + 2) EXP ((t + 1) + tr_tensor_diagonal_separator_round_expn * t)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_CARD) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_label; FINITE_CROSS; CARD_CROSS;
    FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_DIAGONAL_MAP_CARD_CP; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT; NPRODUCT_CONST] THEN
  ASM_SMT_TAC[EXP_ADD; LE_MULT2; EXP_MONO_LE_IMP; EXP_MULT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_CERTIFICATE = prove
 (`!M (V:A->bool) G (n:A->num) Q b a K.
     FINITE V /\ tr_tensor_diagonal_map V G /\ (!v. v IN V ==> n v < M) /\
     (!u v. u IN V /\ v IN V /\ n u = n v ==> u = v) /\
     2 * a <= Q /\ 4 * Q <= 2 EXP b /\ 1025 EXP (4096 * b) * (Q * 4 + 1) <= K
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_separator_label M (4096 * b))
           (\s. tr_tensor_diagonal_separator_valid M (4096 * b) V G n Q s) /\
         (!s. (!v. v IN V ==> s v IN tr_tensor_diagonal_separator_label M (4096 * b)) /\
              tr_tensor_diagonal_separator_valid M (4096 * b) V G n Q s
              ==> tr_tensor_diagonal_cut V G n
                    (\v. tr_tensor_diagonal_separator_key (4096 * b) (s v)) a K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = \q:A->num. @c.
                     (!v. v IN V ==> c v IN tr_tensor_diagonal_separator_round_label M) /\
                     tr_tensor_diagonal_separator_round_valid M V G n q Q c` THEN
  SUBGOAL_THEN `!q. tr_tensor_diagonal_separator_led (V:A->bool) G n q
                    ==> (!v. v IN V ==> C q v IN tr_tensor_diagonal_separator_round_label M) /\
                        tr_tensor_diagonal_separator_round_valid M V G n q Q (C q)`
  (LABEL_TAC "ch") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "C" THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`M:num`; `V:A->bool`; `G:A#num->A#num`; `n:A->num`; `q:A->num`; `Q:num`]
      TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VALID) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_unique_labelling];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:A->num`;
                 `\(q:A->num) (i:num). \v:A. tr_tensor_diagonal_separator_round_merge
                                               (C q v)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:num->A->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. ?f. tr_tensor_diagonal_separator_led V G (n:A->num) ((p:num->A->num) i)
                        ==> tr_tensor_diagonal_separator_step V G {j:num | j < M} (p i) Q f /\
                            !v. v IN V ==> p (SUC i) v = f (p i v)`
  (LABEL_TAC "S1") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STEP]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. tr_tensor_diagonal_separator_led V G (n:A->num) ((p:num->A->num) i)` (LABEL_TAC "L") THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_LED_BASE THEN ASM_REWRITE_TAC[];
      USE_THEN "S1" (X_CHOOSE_THEN `f:num->num` MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `{j:num | j < M}`; `n:A->num`; `(p:num->A->num) i`;
                     `Q:num`; `f:num->num`] TR_TENSOR_DIAGONAL_SEPARATOR_STEP_LED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LED_LT];
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_PROG_LED_CONG THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i v. v IN V ==> (p:num->A->num) i v < M` (LABEL_TAC "ptyp") THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LED_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i v. v IN V ==> C ((p:num->A->num) i) v IN
    tr_tensor_diagonal_separator_round_label M) /\
                (!i. tr_tensor_diagonal_separator_round_valid M V G n (p i) Q (C (p i)))`
    (CONJUNCTS_THEN2 (LABEL_TAC "Ctyp") (LABEL_TAC "Cval")) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s i. (!v. v IN V ==> s v IN tr_tensor_diagonal_separator_label M (4096 * b)) /\
      tr_tensor_diagonal_separator_valid M (4096 * b) V G n Q s /\ i < 4096 * b /\
      (!v. v IN V ==> FST (s v) i = (p:num->A->num) i v)
      ==> !v. v IN V ==> SND (s v) i = C (p i) v`
  (LABEL_TAC "sndc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `V:A->bool`; `G:A#num->A#num`; `n:A->num`; `(p:num->A->num) i`; `Q:num`]
      TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_VALID) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uq")))) THEN
    SUBGOAL_THEN `!v. v IN V ==> (C:(A->num)->A->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)) ((p:num->A->num) i) v = c0 v` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN V ==> SND ((s:A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) v) i = c0 v` ASSUME_TAC THENL
     [USE_THEN "uq" (MP_TAC o SPEC `\v:A. SND ((s:A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) v) (i:num)`) THEN REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_separator_label; IN_CROSS_FST_SND; IN_CARTESIAN_PRODUCT];
        REWRITE_TAC[tr_tensor_diagonal_separator_round_valid] THEN
        ASM_SMT_TAC[tr_tensor_diagonal_separator_valid; tr_tensor_diagonal_separator_test;
          TR_TENSOR_DIAGONAL_MAP_ENV_MAP; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR]];
      ALL_TAC] THEN
    REMOVE_THEN "uq" (K ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (!v. v IN V ==> s v IN tr_tensor_diagonal_separator_label M (4096 * b)) /\
      tr_tensor_diagonal_separator_valid M (4096 * b) V G n Q s
      ==> !i. i <= 4096 * b ==> !v. v IN V ==> FST (s v) i = (p:num->A->num) i v`
  (LABEL_TAC "fstc") THENL
   [GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[tr_tensor_diagonal_separator_valid;
     tr_tensor_diagonal_separator_test; TR_TENSOR_DIAGONAL_MAP_ENV_SELF];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_unique_labelling] THEN
    EXISTS_TAC `\v:A. (RESTRICTION {i:num | i < 4096 * b + 1} (\i. (p:num->A->num) i v),
                       RESTRICTION {i:num | i < 4096 * b} (\i. (C:(A->num)->A->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)) (p i) v))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `!v:A. v IN V ==> (RESTRICTION {i:num | i < 4096 * b + 1} (\i. (p:num->A->num) i v),
                       RESTRICTION {i:num | i < 4096 * b} (\i. C (p i) v)) IN
                       tr_tensor_diagonal_separator_label M (4096 * b)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_separator_label; IN_CROSS; RESTRICTION_IN_CARTESIAN_PRODUCT;
        IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_separator_valid; tr_tensor_diagonal_separator_test] THEN
      X_GEN_TAC `v:A` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_ENV_SELF; TR_TENSOR_DIAGONAL_MAP_ENV_MAP; RESTRICTION;
        IN_ELIM_THM; ARITH_RULE `0 < t + 1`] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_separator_round_valid];
      X_GEN_TAC `s':A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty") ASSUME_TAC) THEN
      SUBGOAL_THEN `!i v. i <= 4096 * b /\ v IN V ==> FST ((s':A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) v) i = (p:num->A->num) i v` (LABEL_TAC "f1") THENL
       [USE_THEN "fstc" (MP_TAC o SPEC `s':A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]; ALL_TAC] THEN
      SUBGOAL_THEN `!i v. i < 4096 * b /\ v IN V ==> SND ((s':A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))) v) i = C ((p:num->A->num) i) v`
        (LABEL_TAC "s1") THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `v:A` THEN DISCH_TAC THEN
      REMOVE_THEN "ty" (MP_TAC o SPEC `v:A`) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_separator_label; IN_CROSS_FST_SND] THEN STRIP_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`{i:num | i < 4096 * b + 1}`; `\i:num. {j:num | j < M}`] CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
        ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION];
        MATCH_MP_TAC(ISPECL [`{i:num | i < 4096 * b}`; `\i:num. tr_tensor_diagonal_separator_round_label M`]
          CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
        ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION]]];
    X_GEN_TAC `s:A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))` THEN STRIP_TAC THEN
    USE_THEN "fstc" (MP_TAC o SPEC `s:A->(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `4096 * b`) THEN REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `G:A#num->A#num`; `n:A->num`;
                   `\v:A. tr_tensor_diagonal_separator_key (4096 * b) (s v)`;
                   `(p:num->A->num) (4096 * b)`; `a:num`; `K:num`] TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_CUT_CONG) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_separator_key] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_ITERATES THEN
    MAP_EVERY EXISTS_TAC [`{j:num | j < M}`; `Q:num`] THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The scheme and its alphabet size.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_scheme = new_definition
 `tr_tensor_diagonal_separator_scheme M Q b =
    tr_tensor_diagonal_mk_sep_scheme (tr_tensor_diagonal_separator_label M (4096 * b))
      (tr_tensor_diagonal_separator_test M (4096 * b) Q)
      (tr_tensor_diagonal_separator_key (4096 * b))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_SCHEME = prove
 (`!M Q b a K.
     2 * a <= Q /\ 4 * Q <= 2 EXP b /\ 1025 EXP (4096 * b) * (Q * 4 + 1) <= K
     ==> tr_tensor_diagonal_sep_scheme M a K (tr_tensor_diagonal_separator_scheme M Q b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_sep_scheme; tr_tensor_diagonal_separator_scheme;
              tr_tensor_diagonal_sep_scheme_alphabet; tr_tensor_diagonal_sep_scheme_test;
              tr_tensor_diagonal_sep_scheme_key] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LABEL_CARD];
    ASM_SMT_TAC[tr_tensor_diagonal_separator_label; tr_tensor_diagonal_separator_key;
      IN_CROSS_FST_SND; IN_CARTESIAN_PRODUCT];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `V:num->bool`; `G:num#num->num#num`; `n:num->num`; `Q:num`; `b:num`; `a:num`; `K:num`]
      TR_TENSOR_DIAGONAL_SEPARATOR_CERTIFICATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[tr_tensor_diagonal_separator_valid];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `V:num->bool`; `G:num#num->num#num`; `n:num->num`; `Q:num`; `b:num`; `a:num`; `K:num`]
      TR_TENSOR_DIAGONAL_SEPARATOR_CERTIFICATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[tr_tensor_diagonal_separator_valid]]);;

(* ------------------------------------------------------------------------- *)
(* The existence of separator schemes.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HAS_SEPARATOR_ASSEMBLY_STEP = prove
 (`!a. ?K e. 0 < K /\
             !M. ?S:(num)tr_tensor_diagonal_sep_scheme.
                   tr_tensor_diagonal_sep_scheme M a K S /\
                   CARD (tr_tensor_diagonal_sep_scheme_alphabet S) <=
                   (M + 2) EXP e`,
  X_GEN_TAC `a:num` THEN
  EXISTS_TAC `1025 EXP (4096 * (4 * (2 * a))) * ((2 * a) * 4 + 1)` THEN
  EXISTS_TAC `(4096 * (4 * (2 * a)) + 1) + tr_tensor_diagonal_separator_round_expn * (4096 * (4 * (2 * a)))` THEN
  CONJ_TAC THENL [REWRITE_TAC[LT_MULT; EXP_LT_0] THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `M:num` THEN
  MP_TAC(ISPECL [`M:num`; `2 * a`; `4 * (2 * a)`; `a:num`;
                 `1025 EXP (4096 * (4 * (2 * a))) * ((2 * a) * 4 + 1)`] TR_TENSOR_DIAGONAL_SEPARATOR_SCHEME) THEN
  ASM_SMT_TAC[LT_POW2_REFL; TR_TENSOR_DIAGONAL_SEP_SCHEME_TO_NUM;
    tr_tensor_diagonal_separator_scheme; tr_tensor_diagonal_sep_scheme_alphabet;
    TR_TENSOR_DIAGONAL_SEPARATOR_CONSTRUCTION_LABEL_CARD]);;
