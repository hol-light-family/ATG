(* ------------------------------------------------------------------------- *)
(* Phase B, the compressed stage: each packet index n of a starter gives a   *)
(* slab on its terminal word whose value at the bits of a job is the factor  *)
(* of the job (a sum over guesses of a key, packets and a vector of rows,    *)
(* checked locally and compiled on a grid:                                   *)
(* TR_TENSOR_DIAGONAL_RECUT_STARTER_SLABS); compressing the slab library     *)
(* gives a stage (kits and a cost gate) whose bundle values approximate the  *)
(* starter value (TR_TENSOR_DIAGONAL_RECUT_STAGE_OBTAIN_STAGE,               *)
(* _STAGE_BUNDLE_NEAR, _STAGE_VALUE_NEAR); the bundle values expose the      *)
(* grammar executions (TR_TENSOR_DIAGONAL_RECUT_STAGE_BUNDLE_EQ).            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_b_profile.ml,    *)
(* Tensor/tr_tensor_diagonal_grammar_spec.ml and                             *)
(* Tensor/tr_tensor_diagonal_grammar_knit.ml):                               *)
(* - The fields and the guesses for n are the sets                           *)
(*   tr_tensor_diagonal_recut_starter_field s A n (key set CROSS the packet  *)
(*   families on the numbers below n + 1) and                                *)
(*   tr_tensor_diagonal_recut_starter_guess s A n (field CROSS               *)
(*   tr_tensor_diagonal_recut_starter_vec s A). The codec of guesses takes   *)
(*   s, A and n; its validity and domain are                                 *)
(*   TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_DOM.                             *)
(* - The job of a guess is tr_tensor_diagonal_recut_starter_guess_job        *)
(*   (tr_tensor_diagonal_recut_starter_job is the set of jobs). It does not  *)
(*   depend on the starter.                                                  *)
(* - Packet indices are the numbers below                                    *)
(*   tr_tensor_diagonal_recut_packet_limit s; families over them are         *)
(*   functions on num. Equality of terminal words is pointwise on the        *)
(*   terminals.                                                              *)
(* - A stage is a define_type record (slab family, cost gate, kit family:    *)
(*   tr_tensor_diagonal_recut_stage_S, _stage_gate, _stage_kit; S keeps its  *)
(*   capital letter). Validity tr_tensor_diagonal_recut_stage s A E          *)
(*   collects the slab validity (tr_tensor_diagonal_slab at                  *)
(*   tr_tensor_diagonal_recut_terminals s n), the values of the slabs at     *)
(*   the bits of the jobs (the factors) and the compression predicate        *)
(*   tr_tensor_diagonal_grammar_compression of                               *)
(*   Tensor/tr_tensor_diagonal_grammar_spec.ml at the index set of packet    *)
(*   indices.                                                                *)
(* - tr_tensor_diagonal_recut_stage_bundle, _stage_value, _stage_state take  *)
(*   s and A (bits of jobs); _stage_cost, _stage_accept, _stage_exponent     *)
(*   and _stage_term only depend on the stage                                *)
(*   (tr_tensor_diagonal_recut_starter_temperature does not depend on the    *)
(*   starter). Profiles are finite sets of jobs (the typing is p IN          *)
(*   tr_tensor_diagonal_recut_starter_profile s A); choices are              *)
(*   tr_tensor_diagonal_jobs_choices; the sums over the accepted choices     *)
(*   are sums over subsets.                                                  *)
(* - Inputs x range over all functions (num->bool)->bool: all values only    *)
(*   depend on x on the pids.                                                *)
(* - TR_TENSOR_DIAGONAL_RECUT_STAGE_OBTAIN_STAGE is stated for starters of   *)
(*   any fixed row, coordinate and key types (the threshold comes from       *)
(*   tr_tensor_diagonal_has_compression and does not depend on them).        *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 59 of the 64 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_grid.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_spec.ml";;
needs "Tensor/tr_tensor_diagonal_phase_b_profile.ml";;
needs "Tensor/tr_tensor_diagonal_soup_calculus.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slab inputs.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_field = new_definition
 `tr_tensor_diagonal_recut_starter_field s (A:recut_starter) n =
    tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) CROSS
    cartesian_product {j:num | j < n + 1} (\j. tr_tensor_diagonal_recut_starter_packet s A)`;;

let tr_tensor_diagonal_recut_starter_guess = new_definition
 `tr_tensor_diagonal_recut_starter_guess s (A:recut_starter) n =
    tr_tensor_diagonal_recut_starter_field s A n CROSS tr_tensor_diagonal_recut_starter_vec s A`;;

let tr_tensor_diagonal_recut_starter_codec = new_definition
 `tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n =
    tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
         (tr_tensor_diagonal_codec_pi {j:num | j < n + 1} (\j. tr_tensor_diagonal_recut_starter_packet_codec s A)))
      (tr_tensor_diagonal_codec_pi {i:num | i < tr_tensor_diagonal_recut_block s}
         (\i. tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))`;;

(* Validity and domain of the codec of guesses. *)

let TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_scale s /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_key_codec A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_key_codec A) =
         tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_row_codec A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_row_codec A) =
         tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A) /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_packet_codec s A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_packet_codec s A) =
         tr_tensor_diagonal_recut_starter_packet s A /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_public_codec A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_public_codec A) =
         tr_tensor_diagonal_recut_starter_public A /\
         tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_key_codec A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_recut_fuel s) /\
         tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_row_codec A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_recut_fuel s) /\
         tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_packet_codec s A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_scale_B s (10 EXP 225)) /\
         tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_public_codec A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_scale_B s (10 EXP 210))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_PACKET_FAST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_FAST) THEN
  UNDISCH_TAC `tr_tensor_diagonal_recut_starter s (A:recut_starter)` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_DOM = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_codec s A n) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n) =
         tr_tensor_diagonal_recut_starter_guess s A n`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_codec] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT;
      TR_TENSOR_DIAGONAL_CODEC_OPTION];
    ASM_REWRITE_TAC[tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_pi;
      tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      tr_tensor_diagonal_recut_starter_guess; tr_tensor_diagonal_recut_starter_field;
      tr_tensor_diagonal_recut_starter_vec]]);;

let tr_tensor_diagonal_recut_starter_guess_job = new_definition
 `tr_tensor_diagonal_recut_starter_guess_job (n:num)
    (g:(K#(num->(C+bool option)#int))#(num->R option)) = (FST (FST g), n, SND (FST g))`;;

let tr_tensor_diagonal_recut_starter_lab = new_definition
 `tr_tensor_diagonal_recut_starter_lab s (A:recut_starter) n
    (g:(K#(num->(C+bool option)#int))#(num->R option)) =
    tr_tensor_diagonal_recut_starter_bits s A (tr_tensor_diagonal_recut_starter_guess_job n g)`;;

let tr_tensor_diagonal_recut_starter_wt = new_definition
 `tr_tensor_diagonal_recut_starter_wt s (A:recut_starter) n
    (g:(K#(num->(C+bool option)#int))#(num->R option)) =
    if tr_tensor_diagonal_recut_starter_pass s A (tr_tensor_diagonal_recut_starter_guess_job n g) (SND g)
    then tr_tensor_diagonal_soup_weights (tr_tensor_diagonal_recut_starter_soup A)
           (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} (SND g))
    else &0`;;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_FAST = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_codec s A n)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_scale_B s (10 EXP 1100))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS)
    ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `(tr_tensor_diagonal_recut_fuel s +
               CARD {j:num | j < n + 1} * (tr_tensor_diagonal_scale_B s (10 EXP 225) + 1) + 1) +
              CARD {i:num | i < tr_tensor_diagonal_recut_block s} * ((3 * tr_tensor_diagonal_recut_fuel s + 1) + 1) + 1` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_CODEC_PROD;
      TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_CODEC_OPTION;
      TR_TENSOR_DIAGONAL_CODEC_FAST_PI; TR_TENSOR_DIAGONAL_CODEC_FAST_OPTION];
    REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_recut_fuel; tr_tensor_diagonal_recut_block] THEN
    SUBGOAL_THEN `n + 1 <= tr_tensor_diagonal_scale_B s (10 EXP 960)` ASSUME_TAC THENL
     [UNDISCH_TAC `n < tr_tensor_diagonal_recut_packet_limit s` THEN
      REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN ARITH_TAC;
      ALL_TAC] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `n + 1 <= tr_tensor_diagonal_scale_B s (10 EXP 960)`] []]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_KEY = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_key_codec A) (tr_tensor_diagonal_recut_width s)
       (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
       (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
       (\g. FST (FST g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter_codec] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
         (tr_tensor_diagonal_codec_pi {j:num | j < n + 1} (\j. tr_tensor_diagonal_recut_starter_packet_codec s A)))
      (tr_tensor_diagonal_codec_pi {i:num | i < tr_tensor_diagonal_recut_block s}
         (\i. tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))`;
                 `tr_tensor_diagonal_recut_width s`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_PACKET = prove
 (`!s (A:recut_starter) n i.
     i < n + 1
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_packet_codec s A)
           (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
           (\g. SND (FST g) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter_codec] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
         (tr_tensor_diagonal_codec_pi {j:num | j < n + 1} (\j. tr_tensor_diagonal_recut_starter_packet_codec s A)))
      (tr_tensor_diagonal_codec_pi {i:num | i < tr_tensor_diagonal_recut_block s}
         (\i. tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))`;
                 `tr_tensor_diagonal_recut_width s`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW = prove
 (`!s (A:recut_starter) n i.
     i < tr_tensor_diagonal_recut_block s
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A))
           (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
           (\g. SND g i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter_codec] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
         (tr_tensor_diagonal_codec_pi {j:num | j < n + 1} (\j. tr_tensor_diagonal_recut_starter_packet_codec s A)))
      (tr_tensor_diagonal_codec_pi {i:num | i < tr_tensor_diagonal_recut_block s}
         (\i. tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))`;
                 `tr_tensor_diagonal_recut_width s`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_LAB_EASY = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word (tr_tensor_diagonal_recut_Terminals s n))
           (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
           (tr_tensor_diagonal_recut_starter_lab s A n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              tr_tensor_diagonal_recut_Terminals; IN_ELIM_THM] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_lab; tr_tensor_diagonal_recut_starter_bits;
              tr_tensor_diagonal_recut_starter_guess_job; tr_tensor_diagonal_recut_capsule_key;
              tr_tensor_diagonal_recut_capsule_packets] THEN
  SUBGOAL_THEN `~(tr_tensor_diagonal_recut_tape s = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_recut_terminals];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STARTER_WORD_EASY THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_KEY];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_PACKET THEN
    ASM_SMT_TAC[RDIV_LT_EQ; tr_tensor_diagonal_recut_terminals];
    ASM_REWRITE_TAC[MOD_LT_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Canonical formatting.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING = prove
 (`!s (A:recut_starter) n g.
     tr_tensor_diagonal_recut_starter s A /\
     g IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n)
     ==> FST (FST g) IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\
         (!i. i < n + 1 ==> SND (FST g) i IN tr_tensor_diagonal_recut_starter_packet s A) /\
         (!i. i < tr_tensor_diagonal_recut_block s
              ==> SND g i IN NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2(SPEC `n:num` (MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_DOM th))]) THEN
  SPEC_TAC(`g:(K#(num->(C+bool option)#int))#(num->R option)`,`g:(K#(num->(C+bool option)#int))#(num->R option)`) THEN
  SIMP_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_recut_starter_guess;
    tr_tensor_diagonal_recut_starter_field; tr_tensor_diagonal_recut_starter_vec; IN_CROSS;
    cartesian_product; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL = prove
 (`!w (U:X->bool) S k k' R (Ix:I->bool) M.
     FINITE Ix /\ CARD Ix <= M /\ M * (k + 1) <= k' /\
     (!i. i IN Ix ==> tr_tensor_diagonal_bit w U S k (R i))
     ==> tr_tensor_diagonal_bit w U S k' (\s. !i. i IN Ix ==> R i s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `CARD (Ix:I->bool) * (k + 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_ALL THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `M * (k + 1)` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL]]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_IMP = prove
 (`!w (U:X->bool) S k a b.
     tr_tensor_diagonal_bit w U S k b ==> tr_tensor_diagonal_bit w U S (k + 2) (\s. a ==> b s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:X. ~a \/ b s` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `k + 2 = (0 + 1) + k + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_OR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_NOT THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST];
    MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_AND = prove
 (`!w (U:X->bool) S k l m a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b /\ k + l + 1 <= m
     ==> tr_tensor_diagonal_bit w U S m (\s. a s /\ b s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `k + l + 1` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_AND]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_SORTED = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 980))
           (\g. tr_tensor_diagonal_recut_starter_sorted A (tr_tensor_diagonal_recut_starter_guess_job n g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  SUBGOAL_THEN `CARD {i:num | i < n + 1} <= tr_tensor_diagonal_scale_B s (10 EXP 960)` ASSUME_TAC THENL
   [REWRITE_TAC[CARD_NUMSEG_LT] THEN UNDISCH_TAC `n < tr_tensor_diagonal_recut_packet_limit s` THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
                <= tr_tensor_diagonal_scale_B s (10 EXP 210)` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_codec_fast]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n + 1
        ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
              (tr_tensor_diagonal_recut_width s)
              (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
              (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
              (\g. FST (SND (FST g) i)) /\
            tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_recut_amount_fuel s))
              (tr_tensor_diagonal_recut_width s)
              (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
              (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n)) 0
              (\g. SND (SND (FST g) i))` (LABEL_TAC "pk") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_PACKET) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_packet_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g i. g IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n) /\
          i < n + 1
          ==> SND (SND (FST g) i) IN tr_tensor_diagonal_signed (tr_tensor_diagonal_recut_amount_fuel s)` (LABEL_TAC "ty") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_packet] THEN
    SPEC_TAC(`SND (FST (g:(K#(num->(C+bool option)#int))#(num->R option))) i`,`q:(C+bool option)#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option).
                (!i. i IN {i:num | i < n + 1} ==> ~(SND (SND (FST g) i) = &0)) /\
                (!i. i IN {i:num | i < n + 1} ==> !j. j IN {j:num | j < n + 1} ==>
                     (i < j ==> tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
                                  (FST (SND (FST g) i)) <
                                tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec A)
                                  (FST (SND (FST g) j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_AND THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 970)` THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 975)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
      EXISTS_TAC `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_recut_amount_fuel s)) *
                  (0 + 2) + 1` THEN
      EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 960)` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_SIGNED;
                    tr_tensor_diagonal_recut_amount_fuel] THEN
        DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
        (X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_NOT THEN
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST) THEN
        (REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_SIGNED] THEN
  USE_THEN "pk" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:(K#(num->(C+bool option)#int))#(num->R option)` THEN DISCH_TAC THEN
    USE_THEN "ty" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_signed; IN_ELIM_THM; INT_ABS_0] THEN MATCH_MP_TAC INT_POW_LE THEN INT_ARITH_TAC])];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 962)` THEN EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 960)` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
   [DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    X_GEN_TAC `i:num` THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
    EXISTS_TAC `(tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter)) + 3) * (0 + 0 + 3) + 2` THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 960)` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
                 <= tr_tensor_diagonal_scale_B s (10 EXP 210)`] [];
      X_GEN_TAC `j:num` THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_IMP THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LT THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "pk" (fun th -> ASM_SIMP_TAC[])]];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    X_GEN_TAC `g:(K#(num->(C+bool option)#int))#(num->R option)` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_sorted; tr_tensor_diagonal_recut_sparse_sorted;
              tr_tensor_diagonal_recut_starter_guess_job; tr_tensor_diagonal_recut_capsule_length;
              tr_tensor_diagonal_recut_capsule_packets; tr_tensor_diagonal_recut_capsule_index; IN_ELIM_THM] THEN
  MESON_TAC[LT_TRANS]]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_LEN_OPT_ROW = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A))
         <= tr_tensor_diagonal_scale_B s (10 EXP 200) + 1 /\
         tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec A))
         <= tr_tensor_diagonal_scale_B s (10 EXP 200) + 1`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS; tr_tensor_diagonal_codec_fast;
    tr_tensor_diagonal_recut_fuel;
    tr_tensor_diagonal_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_OPTION]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_ORDERED = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 980))
           (\g. tr_tensor_diagonal_recut_starter_ordered s A (SND g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_LEN_OPT_ROW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  SUBGOAL_THEN `CARD {i:num | i < tr_tensor_diagonal_recut_block s} <= tr_tensor_diagonal_scale_B s (10 EXP 950)`
    ASSUME_TAC THENL
   [REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_recut_block; LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option).
     !i. i IN {i:num | i < tr_tensor_diagonal_recut_block s} ==>
         !j. j IN {j:num | j < tr_tensor_diagonal_recut_block s} ==>
             (i <= j ==>
              tr_tensor_diagonal_codec_enc_nat
                (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))
                (SND g i) <=
              tr_tensor_diagonal_codec_enc_nat
                (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)) (SND g j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 952)` THEN EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 950)` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
      X_GEN_TAC `i:num` THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
      EXISTS_TAC `((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                    (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))) + 3) *
                   (0 + 0 + 3) + 1) + 2` THEN
      EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 950)` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
       [DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
          [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                     (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))
                   <= tr_tensor_diagonal_scale_B s (10 EXP 200) + 1`] [];
        ASM_SIMP_TAC[IN_ELIM_THM; TR_TENSOR_DIAGONAL_RECUT_SLABS_IMP;
          TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LE; TR_TENSOR_DIAGONAL_CODEC_OPTION;
          TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW]]];
    X_GEN_TAC `g:(K#(num->(C+bool option)#int))#(num->R option)` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_ordered; IN_ELIM_THM] THEN MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_IMP2 = prove
 (`!w (U:X->bool) S k l a b.
     tr_tensor_diagonal_bit w U S k a /\ tr_tensor_diagonal_bit w U S l b
     ==> tr_tensor_diagonal_bit w U S ((k + 1) + l + 1) (\s. a s ==> b s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\s:X. ~a s \/ b s` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_OR THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_NOT];
    MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_MEM_CONTENTS = prove
 (`!n (v:num->A option) r.
     r IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_contents {i | i < n} v) <=>
     ?i. i < n /\ v i = SOME r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_recut_contents; IN_ELIM_THM] THEN
  SUBGOAL_THEN `FINITE {i | i < n /\ (v:num->A option) i = SOME r}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_0; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_FACTS_TAC =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_recut_starter" with Failure _ -> false)
    then STRIP_ASSUME_TAC(REWRITE_RULE[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data;
                                       tr_tensor_diagonal_soup] th)
    else NO_TAC);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_PURE = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 980))
           (\g. tr_tensor_diagonal_recut_starter_pure s A (FST (FST g)) (SND g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_LEN_OPT_ROW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  TR_TENSOR_DIAGONAL_RECUT_SLABS_FACTS_TAC THEN
  SUBGOAL_THEN `CARD {i:num | i < tr_tensor_diagonal_recut_block s} <= tr_tensor_diagonal_scale_B s (10 EXP 950)`
    ASSUME_TAC THENL
   [REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_recut_block; LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter)))
                  (tr_tensor_diagonal_recut_width s)
                  (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))
                  (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))
                  (tr_tensor_diagonal_recut_fuel s + 1)
                  (\x. tr_tensor_diagonal_option_elim NONE
                         (\y. SOME (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A) y)) x)`
    (LABEL_TAC "om") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_OPTION_MAP THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g i. g IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n) /\
          i < tr_tensor_diagonal_recut_block s
          ==> SND g i IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)) /\
              tr_tensor_diagonal_option_elim NONE (\y. SOME (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A) y))
                (SND g i) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec A)) /\
              SOME (FST (FST g)) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec A))`
    (LABEL_TAC "ty") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_codec_option; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_INSERT;
      IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_option_elim; option_DISTINCT; option_INJ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option).
     !i. i IN {i:num | i < tr_tensor_diagonal_recut_block s} ==>
         (~(SND g i = NONE) ==>
          tr_tensor_diagonal_option_elim NONE
            (\y. SOME (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) y))
            (SND g i) = SOME (FST (FST g)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_ALL THEN
    EXISTS_TAC `(0 + 1) +
                tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))) *
                ((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)) * 0 +
                  tr_tensor_diagonal_recut_fuel s + 1) + 0 + 2) + 1` THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 950)` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                   (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))
                 <= tr_tensor_diagonal_scale_B s (10 EXP 200) + 1`;
         ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                   (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter)))
                 <= tr_tensor_diagonal_scale_B s (10 EXP 200) + 1`] [];
      X_GEN_TAC `i:num` THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_IMP2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPEC `tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)`
                       TR_TENSOR_DIAGONAL_CODEC_EASY_IS_SOME) THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))`;
                         `tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))`;
                         `tr_tensor_diagonal_recut_width s`;
                         `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                         `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                         `tr_tensor_diagonal_recut_fuel s + 1`; `0`;
                         `\x. tr_tensor_diagonal_option_elim NONE
                                (\y. SOME (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) y)) x`;
                         `\g:(K#(num->(C+bool option)#int))#(num->R option). SND g i`]
                        TR_TENSOR_DIAGONAL_CODEC_EASY_COMP) THEN
          BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW];
          MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_SOME THEN
          REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_KEY]]]];
    X_GEN_TAC `g:(K#(num->(C+bool option)#int))#(num->R option)` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_pure; TR_TENSOR_DIAGONAL_RECUT_SLABS_MEM_CONTENTS; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `r:R` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[option_DISTINCT; tr_tensor_diagonal_option_elim; option_INJ];
      DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `SND (g:(K#(num->(C+bool option)#int))#(num->R option)) i` (cases "option")) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_option_elim]]]);;

(* ------------------------------------------------------------------------- *)
(* Summary check.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_RECUT_SLABS_CARD_OPT_BOOL = prove
 (`CARD (NONE INSERT IMAGE SOME (:bool)) <= 3`,
  ASM_SMT_TAC[CARD_CLAUSES; FINITE_IMAGE; FINITE_BOOL; CARD_IMAGE_LE; CARD_BOOL]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_ROW = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_row_codec A))
           (tr_tensor_diagonal_scale_B s (10 EXP 260)) (tr_tensor_diagonal_recut_starter_public_row A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  TR_TENSOR_DIAGONAL_RECUT_SLABS_FACTS_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_codec_option tr_tensor_diagonal_codec_bool)
                  (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)))
                  (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_row_codec A))
                  (tr_tensor_diagonal_scale_B s (10 EXP 250))
                  (\r. tr_tensor_diagonal_recut_extra (&1) (tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r)
                         (--(tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r)))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_DENSE THEN
    REWRITE_TAC[tr_tensor_diagonal_codec_option; tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_BOOL];
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_UNIV; FORALL_BOOL_THM; tr_tensor_diagonal_recut_extra] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_recut_fuel s` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[ETA_AX];
          REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
        EXISTS_TAC `(tr_tensor_diagonal_recut_fuel s + 2) * (tr_tensor_diagonal_recut_fuel s + 3)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_NEG THEN ASM_REWRITE_TAC[ETA_AX];
          REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]];
      MAP_EVERY X_GEN_TAC [`r:R`; `b:bool option`] THEN DISCH_TAC THEN
      MP_TAC(ISPEC `b:bool option` (cases "option")) THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_recut_extra; INT_ABS_NUM;
                      INT_LE_POW2] THEN
      TRANS_TAC INT_LE_TRANS `(&2:int) pow (tr_tensor_diagonal_recut_fuel s)` THEN CONJ_TAC THENL
       [COND_CASES_TAC THEN ASM_SIMP_TAC[INT_ABS_NEG];
        MATCH_MP_TAC INT_POW_MONO THEN REWRITE_TAC[INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
      REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV] THEN MESON_TAC[cases "option"];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [TR_TENSOR_DIAGONAL_RECUT_SLABS_CARD_OPT_BOOL] []];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
  EXISTS_TAC `\r. tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) r)
                   ((\r. tr_tensor_diagonal_recut_extra (&1) (tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r)
                         (--(tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r))) r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_recut_fuel s + tr_tensor_diagonal_scale_B s (10 EXP 250)` THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_codec] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM_ELIM THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[tr_tensor_diagonal_recut_fuel] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_row]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_GUESSED = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec A)
           (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 980))
           (\g. tr_tensor_diagonal_recut_starter_public_sum A
                  (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} (SND g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_LEN_OPT_ROW) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option) b.
                isum {i:num | i < tr_tensor_diagonal_recut_block s}
                  (\i. (\i g. tr_tensor_diagonal_option_elim (\b. &0) (tr_tensor_diagonal_recut_starter_public_row (A:recut_starter))
                               (SND g i)) i g b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN
    EXISTS_TAC `CARD {i:num | i < tr_tensor_diagonal_recut_block s} *
                (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                   (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))) * 0 +
                 tr_tensor_diagonal_scale_B s (10 EXP 260) + 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter)`;
                     `tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))`;
                     `tr_tensor_diagonal_recut_width s`;
                     `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                     `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                     `tr_tensor_diagonal_scale_B s (10 EXP 260) + 1`; `0`;
                     `\x. tr_tensor_diagonal_option_elim (\b. &0) (tr_tensor_diagonal_recut_starter_public_row (A:recut_starter)) x`;
                     `\g:(K#(num->(C+bool option)#int))#(num->R option). SND g i`]
                    TR_TENSOR_DIAGONAL_CODEC_EMITS_COMP) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW;
        TR_TENSOR_DIAGONAL_CODEC_EMITS_OPTION_ELIM; TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_ROW;
        TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING; tr_tensor_diagonal_codec_option;
        TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
      REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_recut_block; MULT_CLAUSES; ADD_CLAUSES] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    MAP_EVERY X_GEN_TAC [`g:(K#(num->(C+bool option)#int))#(num->R option)`; `b:C+bool option`] THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_sum] THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_TOTAL_CONTENTS; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPEC `SND (g:(K#(num->(C+bool option)#int))#(num->R option)) i` (cases "option")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_option_elim]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_POSTING = prove
 (`!s (A:recut_starter) w (U:X->bool) S p.
     tr_tensor_diagonal_recut_starter s A /\
     (!x. x IN U ==> p x IN tr_tensor_diagonal_recut_starter_packet s A) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_packet_codec s A) w U S
       (tr_tensor_diagonal_recut_amount_fuel s) p
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec A) w U S
           (tr_tensor_diagonal_recut_amount_fuel s)
           (\x. tr_tensor_diagonal_post_at (FST (p x)) (SND (p x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pty") MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_packet_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:X. x IN U ==> FST ((p:X->(C+bool option)#int) x) IN tr_tensor_diagonal_recut_starter_public (A:recut_starter) /\
                              SND (p x) IN tr_tensor_diagonal_signed (tr_tensor_diagonal_recut_amount_fuel s)`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_packet; IN_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SINGLE THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_VAL];
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN ASM_SIMP_TAC[tr_tensor_diagonal_signed; IN_ELIM_THM];
    ASM_SMT_TAC[tr_tensor_diagonal_recut_amount_fuel; tr_tensor_diagonal_scale_B; EXP_EQ_0]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_SUMMARY = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec A)
           (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 980))
           (\g. tr_tensor_diagonal_recut_starter_summary (tr_tensor_diagonal_recut_starter_guess_job n g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD {i:num | i < n + 1} <= tr_tensor_diagonal_scale_B s (10 EXP 960)` ASSUME_TAC THENL
   [REWRITE_TAC[CARD_NUMSEG_LT] THEN UNDISCH_TAC `n < tr_tensor_diagonal_recut_packet_limit s` THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option) b.
                isum {i:num | i < n + 1}
                  (\i. (\i g. tr_tensor_diagonal_post_at (FST (SND (FST g) i)) (SND (SND (FST g) i))) i g b)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN
    EXISTS_TAC `CARD {i:num | i < n + 1} * tr_tensor_diagonal_recut_amount_fuel s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_SUM THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STARTER_POSTING THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
        THENL
       [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_PACKET; LE_0]];
      REWRITE_TAC[tr_tensor_diagonal_recut_amount_fuel] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `CARD {i:num | i < n + 1} <= tr_tensor_diagonal_scale_B s (10 EXP 960)`] []];
    ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_summary; tr_tensor_diagonal_recut_sparse_summary;
      tr_tensor_diagonal_recut_starter_guess_job; tr_tensor_diagonal_recut_capsule_length;
      tr_tensor_diagonal_recut_capsule_packets; tr_tensor_diagonal_recut_capsule_index]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_PASS = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 1000))
           (\g. tr_tensor_diagonal_recut_starter_pass s A (tr_tensor_diagonal_recut_starter_guess_job n g) (SND g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
                <= tr_tensor_diagonal_scale_B s (10 EXP 210)` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_codec_fast]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_codec_emits (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
      (tr_tensor_diagonal_recut_width s)
      (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
      (tr_tensor_diagonal_scale_B s (10 EXP 990))
      (\g b. tr_tensor_diagonal_recut_starter_public_sum A
               (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} (SND g)) b +
             --(tr_tensor_diagonal_recut_starter_summary (tr_tensor_diagonal_recut_starter_guess_job n g) b))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 980) +
                (tr_tensor_diagonal_scale_B s (10 EXP 980) + 2) * (tr_tensor_diagonal_scale_B s (10 EXP 980) + 3)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EMITS_ADD; ETA_AX;
        TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_GUESSED; TR_TENSOR_DIAGONAL_CODEC_EMITS_NEG;
        TR_TENSOR_DIAGONAL_RECUT_STARTER_EMISSIONS_SUMMARY];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option).
                tr_tensor_diagonal_recut_starter_sorted (A:recut_starter) (tr_tensor_diagonal_recut_starter_guess_job n g) /\
                (tr_tensor_diagonal_recut_starter_ordered s A (SND g) /\
                 (tr_tensor_diagonal_recut_starter_pure s A (FST (FST g)) (SND g) /\
                  (\b. tr_tensor_diagonal_recut_starter_public_sum A
                         (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} (SND g)) b +
                       --(tr_tensor_diagonal_recut_starter_summary (tr_tensor_diagonal_recut_starter_guess_job n g) b)) = (\b. &0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_AND THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 980)` THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 998)` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_SORTED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_AND THEN
      EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 980)` THEN
      EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 995)` THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_ORDERED] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_AND THEN
        EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 980)` THEN
        EXISTS_TAC `tr_tensor_diagonal_codec_emits_zero_cost
                      (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter)))
                      (tr_tensor_diagonal_scale_B s (10 EXP 990))` THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_PURE] THEN CONJ_TAC THENL
         [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EMITS_TEST_ZERO THEN ASM_REWRITE_TAC[];
          DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
            [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))
                     <= tr_tensor_diagonal_scale_B s (10 EXP 210)`;
             tr_tensor_diagonal_codec_emits_zero_cost; tr_tensor_diagonal_codec_emits_eval_cost] []];
        DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    X_GEN_TAC `g:(K#(num->(C+bool option)#int))#(num->R option)` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_pass; tr_tensor_diagonal_recut_starter_guess_job;
      tr_tensor_diagonal_recut_capsule_key; FUN_EQ_THM;
      INT_ARITH `(a:int) + --b = &0 <=> a = b`]]);;

(* ------------------------------------------------------------------------- *)
(* Grid compilation.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_RECUT_SLABS_WEIGHTS_EQ = prove
 (`!s (A:recut_starter) (v:num->R option).
     tr_tensor_diagonal_soup_weights (tr_tensor_diagonal_recut_starter_soup A)
       (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} v) =
     iproduct {i:num | i < tr_tensor_diagonal_recut_block s}
       (\i. tr_tensor_diagonal_option_elim (&1) (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_starter_soup A)) (v i))`,
  SIMP_TAC[tr_tensor_diagonal_soup_weights; TR_TENSOR_DIAGONAL_RECUT_PROD_CONTENTS; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_WT_EASY = prove
 (`!s (A:recut_starter) n.
     tr_tensor_diagonal_recut_starter s A /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_digits (tr_tensor_diagonal_recut_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s A n))
           (tr_tensor_diagonal_scale_B s (10 EXP 1100))
           (tr_tensor_diagonal_recut_starter_wt s A n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  TR_TENSOR_DIAGONAL_RECUT_SLABS_FACTS_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_digits (tr_tensor_diagonal_recut_width s)
      (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))))
      (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)))
      (tr_tensor_diagonal_recut_fuel s + 1)
      (\x. tr_tensor_diagonal_option_elim (&1) (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_starter_soup A)) x)`
    (LABEL_TAC "oe") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_OPTION_ELIM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_CONGR THEN
  EXISTS_TAC `\g:(K#(num->(C+bool option)#int))#(num->R option).
                if tr_tensor_diagonal_recut_starter_pass s (A:recut_starter)
                     (tr_tensor_diagonal_recut_starter_guess_job n g) (SND g)
                then iproduct {i:num | i < tr_tensor_diagonal_recut_block s}
                       (\i. (\i g. tr_tensor_diagonal_option_elim (&1)
                                    (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_starter_soup A)) (SND g i)) i g)
                else &0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 1000) +
                CARD {i:num | i < tr_tensor_diagonal_recut_block s} * 2 *
                ((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_option
                    (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))) * 0 +
                  tr_tensor_diagonal_recut_fuel s + 1) + 6) + 0 + 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEST_PASS; TR_TENSOR_DIAGONAL_DIGITS_CONST] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_PROD_SIGN THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter))`;
                       `tr_tensor_diagonal_recut_width s`;
                       `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                       `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n)`;
                       `tr_tensor_diagonal_recut_fuel s + 1`; `0`;
                       `\x. tr_tensor_diagonal_option_elim (&1) (tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))) x`;
                       `\g:(K#(num->(C+bool option)#int))#(num->R option). SND g i`]
                      TR_TENSOR_DIAGONAL_DIGITS_COMP) THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_RECUT_STARTER_GUESS_ROW;
          TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING; tr_tensor_diagonal_codec_option;
          TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
        MAP_EVERY X_GEN_TAC [`i:num`; `g:(K#(num->(C+bool option)#int))#(num->R option)`] THEN STRIP_TAC THEN
        MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[tr_tensor_diagonal_option_elim; INT_ABS_NUM; INT_LE_REFL]];
      REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_recut_block; tr_tensor_diagonal_recut_fuel; MULT_CLAUSES; ADD_CLAUSES] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_wt; TR_TENSOR_DIAGONAL_RECUT_SLABS_WEIGHTS_EQ]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_WT_BOUND = prove
 (`!s (A:recut_starter) n g.
     tr_tensor_diagonal_recut_starter s A /\ g IN tr_tensor_diagonal_recut_starter_guess s A n
     ==> abs (tr_tensor_diagonal_recut_starter_wt s A n g) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_RECUT_SLABS_FACTS_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_wt; TR_TENSOR_DIAGONAL_RECUT_SLABS_WEIGHTS_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_ABS_NUM; INT_POS] THEN
  MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `(&1:int) pow CARD {i:num | i < tr_tensor_diagonal_recut_block s}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPRODUCT_ABS_BOUND THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_GUESS_TYPING;
      TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_DOM; IN_IMAGE;
      tr_tensor_diagonal_option_elim];
    REWRITE_TAC[INT_POW_ONE; INT_LE_REFL]]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_COMPILED_SUM = prove
 (`!s (A:recut_starter) j.
     tr_tensor_diagonal_recut_starter s A /\ j IN tr_tensor_diagonal_recut_starter_job s A
     ==> isum (tr_tensor_diagonal_recut_starter_guess s A (tr_tensor_diagonal_recut_capsule_index j))
           (\g. if (!t. t < tr_tensor_diagonal_recut_terminals s (tr_tensor_diagonal_recut_capsule_index j)
                        ==> (tr_tensor_diagonal_recut_starter_lab s A (tr_tensor_diagonal_recut_capsule_index j) g t <=>
                             tr_tensor_diagonal_recut_starter_bits s A j t))
                then tr_tensor_diagonal_recut_starter_wt s A (tr_tensor_diagonal_recut_capsule_index j) g
                else &0) =
         tr_tensor_diagonal_recut_starter_factor s A j`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
                       `k0:K`; `m:num`; `f0:num->(C+bool option)#int`] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_capsule_index] THEN STRIP_TAC THEN
  UNDISCH_TAC `(k0:K,m,(f0:num->(C+bool option)#int)) IN tr_tensor_diagonal_recut_starter_job s (A:recut_starter)` THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_job; tr_tensor_diagonal_recut_capsule; IN_ELIM_THM; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:K` (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `f1:num->(C+bool option)#int`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)))))) THEN
  ABBREV_TAC `F0 = \g:(K#(num->(C+bool option)#int))#(num->R option).
                     if (!t. t < tr_tensor_diagonal_recut_terminals s m
                             ==> (tr_tensor_diagonal_recut_starter_lab s (A:recut_starter) m g t <=>
                                  tr_tensor_diagonal_recut_starter_bits s A (k0,m,f0) t))
                     then tr_tensor_diagonal_recut_starter_wt s A m g else &0` THEN
  TRANS_TAC EQ_TRANS `isum (IMAGE (\v:num->R option. ((k0:K,(f0:num->(C+bool option)#int)),v))
    (tr_tensor_diagonal_recut_starter_vec s (A:recut_starter))) F0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; tr_tensor_diagonal_recut_starter_guess;
        tr_tensor_diagonal_recut_starter_field; IN_CROSS];
      REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; tr_tensor_diagonal_recut_starter_guess; tr_tensor_diagonal_recut_starter_field;
                  IN_CROSS; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`k:K`; `f:num->(C+bool option)#int`; `v:num->R option`] THEN STRIP_TAC THEN
      EXPAND_TAC "F0" THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `v:num->R option` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`; `m:num`;
                     `k:K`; `k0:K`; `f:num->(C+bool option)#int`; `f0:num->(C+bool option)#int`]
                    TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_INJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; IN_ELIM_THM]) THEN ASM_SMT_TAC[];
          ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_lab;
            tr_tensor_diagonal_recut_starter_guess_job]];
        ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_IMAGE; PAIR_EQ] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_factor; tr_tensor_diagonal_recut_starter_state;
              tr_tensor_diagonal_recut_starter_emit; ISUM_RESTRICT_SET] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `v:num->R option` THEN DISCH_TAC THEN
  EXPAND_TAC "F0" THEN ASM_SIMP_TAC[o_THM; tr_tensor_diagonal_recut_starter_lab;
    tr_tensor_diagonal_recut_starter_guess_job; tr_tensor_diagonal_recut_starter_wt]);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_JOB_INDEX = prove
 (`!s (A:recut_starter) j.
     j IN tr_tensor_diagonal_recut_starter_job s A
     ==> tr_tensor_diagonal_recut_capsule_index j < tr_tensor_diagonal_recut_packet_limit s`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_recut_starter_job; tr_tensor_diagonal_recut_capsule; IN_ELIM_THM;
              PAIR_EQ; tr_tensor_diagonal_recut_capsule_index] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_SLABS = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> ?Sl:num->(num,num)tr_tensor_diagonal_slab.
           (!n. n < tr_tensor_diagonal_recut_packet_limit s
                ==> tr_tensor_diagonal_slab (tr_tensor_diagonal_recut_terminals s n) (Sl n) /\
                    tr_tensor_diagonal_slab_small (Sl n) (tr_tensor_diagonal_scale_B s (10 EXP 1400))
                      (tr_tensor_diagonal_scale_B s 10000)) /\
           (!j. j IN tr_tensor_diagonal_recut_starter_job s A
                ==> tr_tensor_diagonal_slab_value (Sl (tr_tensor_diagonal_recut_capsule_index j))
                      (tr_tensor_diagonal_recut_starter_bits s A j) =
                    tr_tensor_diagonal_recut_starter_factor s A j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  SUBGOAL_THEN
   `!n. n < tr_tensor_diagonal_recut_packet_limit s
        ==> ?sl:(num,num)tr_tensor_diagonal_slab.
              tr_tensor_diagonal_slab (tr_tensor_diagonal_recut_terminals s n) sl /\
              tr_tensor_diagonal_slab_small sl (tr_tensor_diagonal_scale_B s (10 EXP 1400)) (tr_tensor_diagonal_scale_B s 10000) /\
              (!x. tr_tensor_diagonal_slab_value sl x =
                   isum (tr_tensor_diagonal_recut_starter_guess s (A:recut_starter) n)
                     (\a. if (!t. t < tr_tensor_diagonal_recut_terminals s n
                                  ==> (tr_tensor_diagonal_recut_starter_lab s A n a t <=> x t))
                          then tr_tensor_diagonal_recut_starter_wt s A n a else &0))`
    MP_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_codec s (A:recut_starter) n`;
                   `tr_tensor_diagonal_recut_width s`; `tr_tensor_diagonal_scale_B s (10 EXP 1100)`;
                   `tr_tensor_diagonal_recut_terminals s n`; `tr_tensor_diagonal_recut_starter_lab s (A:recut_starter) n`;
                   `tr_tensor_diagonal_recut_starter_wt s (A:recut_starter) n`]
                  TR_TENSOR_DIAGONAL_CODEC_FAST_SLAB) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_DOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_CODEC_FAST; TR_TENSOR_DIAGONAL_RECUT_STARTER_WT_EASY;
                   TR_TENSOR_DIAGONAL_RECUT_STARTER_WT_BOUND] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[LE_0] THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_LAB_EASY) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_recut_Terminals];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sl:(num,num)tr_tensor_diagonal_slab` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `sl:(num,num)tr_tensor_diagonal_slab` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SLAB_SMALL_MONO THEN
    MAP_EVERY EXISTS_TAC [`(tr_tensor_diagonal_recut_terminals s n + tr_tensor_diagonal_scale_B s (10 EXP 1100) + 6) EXP 4`;
                          `tr_tensor_diagonal_recut_width s + 10`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n + 1 <= tr_tensor_diagonal_scale_B s (10 EXP 960)` ASSUME_TAC THENL
     [UNDISCH_TAC `n < tr_tensor_diagonal_recut_packet_limit s` THEN
      REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_terminals; tr_tensor_diagonal_recut_tape; tr_tensor_diagonal_recut_width] THEN
    CONJ_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `n + 1 <= tr_tensor_diagonal_scale_B s (10 EXP 960)`] [];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `Sl:num->(num,num)tr_tensor_diagonal_slab`) THEN
  EXISTS_TAC `Sl:num->(num,num)tr_tensor_diagonal_slab` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_JOB_INDEX;
    TR_TENSOR_DIAGONAL_RECUT_STARTER_COMPILED_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The compressed stage.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_INDUCT,tr_tensor_diagonal_recut_stage_RECURSION = define_type
 "tr_tensor_diagonal_recut_stage =
    tr_tensor_diagonal_recut_mk_stage (num->(num,num)tr_tensor_diagonal_slab)
      ((num)tr_tensor_diagonal_cost_gate) (num->(num,num,num)tr_tensor_diagonal_kit)";;

let tr_tensor_diagonal_recut_stage_S = define
 `tr_tensor_diagonal_recut_stage_S (tr_tensor_diagonal_recut_mk_stage sl ga kt) = sl`;;

let tr_tensor_diagonal_recut_stage_gate = define
 `tr_tensor_diagonal_recut_stage_gate (tr_tensor_diagonal_recut_mk_stage sl ga kt) = ga`;;

let tr_tensor_diagonal_recut_stage_kit = define
 `tr_tensor_diagonal_recut_stage_kit (tr_tensor_diagonal_recut_mk_stage sl ga kt) = kt`;;

let tr_tensor_diagonal_recut_stage = new_definition
 `tr_tensor_diagonal_recut_stage s (A:recut_starter) E <=>
    (!n. n < tr_tensor_diagonal_recut_packet_limit s
         ==> tr_tensor_diagonal_slab (tr_tensor_diagonal_recut_terminals s n) (tr_tensor_diagonal_recut_stage_S E n)) /\
    (!j. j IN tr_tensor_diagonal_recut_starter_job s A
         ==> tr_tensor_diagonal_slab_value (tr_tensor_diagonal_recut_stage_S E (tr_tensor_diagonal_recut_capsule_index j))
               (tr_tensor_diagonal_recut_starter_bits s A j) =
             tr_tensor_diagonal_recut_starter_factor s A j) /\
    tr_tensor_diagonal_grammar_compression s tr_tensor_diagonal_recut_recut_index 10000
      {n:num | n < tr_tensor_diagonal_recut_packet_limit s} (tr_tensor_diagonal_recut_terminals s)
      (tr_tensor_diagonal_recut_stage_S E) (tr_tensor_diagonal_recut_stage_gate E)
      (tr_tensor_diagonal_recut_stage_kit E)`;;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_OBTAIN_STAGE = prove
 (`tr_tensor_diagonal_has_compression
   ==> ?T0. !s (A:recut_starter).
              T0 <= tr_tensor_diagonal_scale_T s /\ tr_tensor_diagonal_recut_starter s A
              ==> ?E. tr_tensor_diagonal_recut_stage s A E`,
  REWRITE_TAC[tr_tensor_diagonal_has_compression] THEN
  DISCH_THEN(MP_TAC o SPECL [`10 EXP 1400`; `tr_tensor_diagonal_recut_recut_index`; `10000`]) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `T0:num`) THEN EXISTS_TAC `T0:num` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_SLABS) THEN
  DISCH_THEN(X_CHOOSE_THEN `Sl:num->(num,num)tr_tensor_diagonal_slab` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:tr_tensor_diagonal_scale`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`{n:num | n < tr_tensor_diagonal_recut_packet_limit s}`;
                             `tr_tensor_diagonal_recut_terminals s`; `Sl:num->(num,num)tr_tensor_diagonal_slab`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; TR_TENSOR_DIAGONAL_RECUT_TERMINALS_POS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cg:(num)tr_tensor_diagonal_cost_gate` (X_CHOOSE_TAC `kt:num->(num,num,num)tr_tensor_diagonal_kit`)) THEN
  EXISTS_TAC `tr_tensor_diagonal_recut_mk_stage Sl Cg kt` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage; tr_tensor_diagonal_recut_stage_S; tr_tensor_diagonal_recut_stage_gate;
               tr_tensor_diagonal_recut_stage_kit]);;

let tr_tensor_diagonal_recut_stage_bundle = new_definition
 `tr_tensor_diagonal_recut_stage_bundle s (A:recut_starter) E
    (p:K#num#(num->(C+bool option)#int)->bool) =
    tr_tensor_diagonal_bundle_value p
      (\j. tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j))
      (tr_tensor_diagonal_recut_stage_gate E)
      (\j. tr_tensor_diagonal_recut_starter_bits s A j)
      (tr_tensor_diagonal_recut_starter_temperature p)`;;

let tr_tensor_diagonal_recut_stage_value = new_definition
 `tr_tensor_diagonal_recut_stage_value s (A:recut_starter) E x =
    sum {p | tr_tensor_diagonal_recut_starter_allowed s A x p}
        (\p. tr_tensor_diagonal_recut_stage_bundle s A E p)`;;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_IPRODUCT = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) g.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> iproduct Ix (\i. g (e i)) = iproduct Jx g`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_IPRODUCT);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_NSUM = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) g.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> nsum Ix (\i. g (e i)) = nsum Jx g`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_NSUM);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_COST = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) (U:J->(R,K,D)tr_tensor_diagonal_kit) c.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> tr_tensor_diagonal_bundle_cost Ix (\i. U (e i)) (RESTRICTION Ix (\i. c (e i))) =
         tr_tensor_diagonal_bundle_cost Jx U c`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_COST);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_BUNDLE = prove
 (`!(Ix:I->bool) (Jx:J->bool) (e:I->J) (U:J->(R,K,D)tr_tensor_diagonal_kit) C x j.
     (!m. m IN Ix ==> e m IN Jx) /\ (!y. y IN Jx ==> ?!m. m IN Ix /\ e m = y)
     ==> tr_tensor_diagonal_bundle_value Ix (\i. U (e i)) C (\i. x (e i)) j =
         tr_tensor_diagonal_bundle_value Jx U C x j`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_BUNDLE);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_ENUM = prove
 (`!p:J->bool. FINITE p
     ==> ?e:num->J. (!m. m IN {i | i < CARD p} ==> e m IN p) /\
                    (!y. y IN p ==> ?!m. m IN {i | i < CARD p} /\ e m = y)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_PHASE_A_RX_ENUM);;

let TR_TENSOR_DIAGONAL_RECUT_SLABS_STAGE_PARTS = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_stage s A E
     ==> (!j. j IN tr_tensor_diagonal_recut_starter_job s A
              ==> tr_tensor_diagonal_slab_value (tr_tensor_diagonal_recut_stage_S E (tr_tensor_diagonal_recut_capsule_index j))
                    (tr_tensor_diagonal_recut_starter_bits s A j) =
                  tr_tensor_diagonal_recut_starter_factor s A j) /\
         (!(Ix:num->bool) (a:num->num) (x:num->num->bool) j.
            FINITE Ix /\ (!i. i IN Ix ==> a i IN {n:num | n < tr_tensor_diagonal_recut_packet_limit s}) /\
            nsum Ix (\i. tr_tensor_diagonal_recut_terminals s (a i)) <=
              tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_recut_recut_index /\
            j <= &0
            ==> tr_tensor_diagonal_near
                  (tr_tensor_diagonal_err (tr_tensor_diagonal_scale_N s *
                     tr_tensor_diagonal_scale_B s tr_tensor_diagonal_recut_recut_index * tr_tensor_diagonal_scale_B s 1))
                  (&2 zpow j *
                   real_of_int (iproduct Ix (\i. tr_tensor_diagonal_slab_value (tr_tensor_diagonal_recut_stage_S E (a i)) (x i))))
                  (tr_tensor_diagonal_bundle_value Ix (\i. tr_tensor_diagonal_recut_stage_kit E (a i))
                     (tr_tensor_diagonal_recut_stage_gate E) x j)) /\
         (!(Ix:num->bool) (a:num->num) (x:num->num->bool) j c.
            FINITE Ix /\ (!i. i IN Ix ==> a i IN {n:num | n < tr_tensor_diagonal_recut_packet_limit s}) /\
            nsum Ix (\i. tr_tensor_diagonal_recut_terminals s (a i)) <=
              tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_recut_recut_index /\
            j <= &0 /\
            c IN cartesian_product Ix (\i. tr_tensor_diagonal_knit_cfg
                   (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (a i))) (x i)) /\
            tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_recut_stage_gate E) j
              (tr_tensor_diagonal_bundle_cost Ix (\i. tr_tensor_diagonal_recut_stage_kit E (a i)) c)
            ==> nsum Ix (\i. tr_tensor_diagonal_mcard (c i)) <=
                  tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_recut_recut_index *
                  tr_tensor_diagonal_scale_B s 1 /\
                --(&(tr_tensor_diagonal_scale_D s)) <=
                  tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_recut_stage_gate E) j
                    (tr_tensor_diagonal_bundle_cost Ix (\i. tr_tensor_diagonal_recut_stage_kit E (a i)) c) /\
                tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_recut_stage_gate E) j
                    (tr_tensor_diagonal_bundle_cost Ix (\i. tr_tensor_diagonal_recut_stage_kit E (a i)) c) <= &0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage; tr_tensor_diagonal_grammar_compression]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_BUNDLE_NEAR = prove
 (`!s (A:recut_starter) E x p.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     tr_tensor_diagonal_recut_starter_allowed s A x p
     ==> tr_tensor_diagonal_near
           (tr_tensor_diagonal_err (tr_tensor_diagonal_recut_volume s * tr_tensor_diagonal_scale_B s 1))
           (&2 zpow tr_tensor_diagonal_recut_starter_temperature p *
            real_of_int (iproduct p (\j. tr_tensor_diagonal_recut_starter_factor s A j)))
           (tr_tensor_diagonal_recut_stage_bundle s A E p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "al"))) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "spec") (CONJUNCTS_THEN2 (LABEL_TAC "near") (K ALL_TAC)) o
    MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_STAGE_PARTS) THEN
  USE_THEN "al" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter_allowed]) THEN
  MP_TAC(ISPEC `p:K#num#(num->(C+bool option)#int)->bool` TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->K#num#(num->(C+bool option)#int)` (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
  SUBGOAL_THEN `!i. i < CARD (p:K#num#(num->(C+bool option)#int)->bool)
                    ==> (e:num->K#num#(num->(C+bool option)#int)) i IN tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`
    (LABEL_TAC "ej") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "near" (MP_TAC o SPECL
    [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`;
     `\i. tr_tensor_diagonal_recut_capsule_index ((e:num->K#num#(num->(C+bool option)#int)) i)`;
     `\i. tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) ((e:num->K#num#(num->(C+bool option)#int)) i)`;
     `tr_tensor_diagonal_recut_starter_temperature (p:K#num#(num->(C+bool option)#int)->bool)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_JOB_INDEX];
      MP_TAC(ISPECL [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`; `p:K#num#(num->(C+bool option)#int)->bool`;
                     `e:num->K#num#(num->(C+bool option)#int)`;
                     `\j. tr_tensor_diagonal_recut_terminals s (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)))`]
                    TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_NSUM) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_recut_volume; TR_TENSOR_DIAGONAL_RECUT_STARTER_SUM_TERMINALS];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEMPERATURE_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iproduct {i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}
      (\i. tr_tensor_diagonal_slab_value
             (tr_tensor_diagonal_recut_stage_S E (tr_tensor_diagonal_recut_capsule_index ((e:num->K#num#(num->(C+bool option)#int)) i)))
             (tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) (e i))) =
    iproduct p (\j. tr_tensor_diagonal_recut_starter_factor s A j)` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `iproduct {i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)} (\i.
      (\j. tr_tensor_diagonal_recut_starter_factor s (A:recut_starter) j)
      ((e:num->K#num#(num->(C+bool option)#int)) i))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IPRODUCT_EQ];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_IPRODUCT THEN
      USE_THEN "e1" (fun th -> USE_THEN "e2" (fun th' -> REWRITE_TAC[th; th']))];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`; `p:K#num#(num->(C+bool option)#int)->bool`;
                 `e:num->K#num#(num->(C+bool option)#int)`;
                 `\j. tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)))`;
                 `tr_tensor_diagonal_recut_stage_gate E`;
                 `\j. tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) j`;
                 `tr_tensor_diagonal_recut_starter_temperature (p:K#num#(num->(C+bool option)#int)->bool)`]
                TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_BUNDLE) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_bundle; tr_tensor_diagonal_recut_volume]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_VALUE_NEAR = prove
 (`!s (A:recut_starter) E x.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_near (&1 / &4)
           (tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_recut_starter_soup A) x)
           (tr_tensor_diagonal_recut_stage_value s A E x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_PARTS) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_VAL_EQ th]) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_value] THEN
  SUBGOAL_THEN `&1 / &4 = tr_tensor_diagonal_err 2` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_err] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:(num->bool)->bool` o MATCH_MP TR_TENSOR_DIAGONAL_RECUT_STARTER_PROFILE_CARD) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_NEAR_SUM_BUDGET THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_recut_volume s * tr_tensor_diagonal_scale_B s 1`;
                        `tr_tensor_diagonal_recut_volume s`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_BUNDLE_NEAR];
    REWRITE_TAC[tr_tensor_diagonal_recut_volume] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [tr_tensor_diagonal_recut_recut_index] []]);;

(* ------------------------------------------------------------------------- *)
(* Exposing the grammar executions inside bundle values.                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_state = new_definition
 `tr_tensor_diagonal_recut_stage_state s (A:recut_starter) E
    (j:K#num#(num->(C+bool option)#int)) =
    tr_tensor_diagonal_knit_cfg
      (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j)))
      (tr_tensor_diagonal_recut_starter_bits s A j)`;;

let tr_tensor_diagonal_recut_stage_cost = new_definition
 `tr_tensor_diagonal_recut_stage_cost E (p:K#num#(num->(C+bool option)#int)->bool) v =
    tr_tensor_diagonal_bundle_cost p
      (\j. tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j)) v`;;

let tr_tensor_diagonal_recut_stage_accept = new_definition
 `tr_tensor_diagonal_recut_stage_accept E (p:K#num#(num->(C+bool option)#int)->bool) v <=>
    tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_recut_stage_gate E)
      (tr_tensor_diagonal_recut_starter_temperature p) (tr_tensor_diagonal_recut_stage_cost E p v)`;;

let tr_tensor_diagonal_recut_stage_exponent = new_definition
 `tr_tensor_diagonal_recut_stage_exponent E (p:K#num#(num->(C+bool option)#int)->bool) v =
    tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_recut_stage_gate E)
      (tr_tensor_diagonal_recut_starter_temperature p) (tr_tensor_diagonal_recut_stage_cost E p v)`;;

let tr_tensor_diagonal_recut_stage_term = new_definition
 `tr_tensor_diagonal_recut_stage_term E (p:K#num#(num->(C+bool option)#int)->bool) v =
    &2 zpow tr_tensor_diagonal_recut_stage_exponent E p v *
    real_of_int (iproduct p (\j. tr_tensor_diagonal_kit_weight
                                   (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j))
                                   (v j)))`;;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_BOUNDS = prove
 (`!s (A:recut_starter) E x p v.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     tr_tensor_diagonal_recut_starter_allowed s A x p /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p /\
     tr_tensor_diagonal_recut_stage_accept E p v
     ==> nsum p (\j. tr_tensor_diagonal_mcard (v j)) <=
         tr_tensor_diagonal_recut_volume s * tr_tensor_diagonal_scale_B s 1 /\
         --(&(tr_tensor_diagonal_scale_D s)) <= tr_tensor_diagonal_recut_stage_exponent E p v /\
         tr_tensor_diagonal_recut_stage_exponent E p v <= &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "al")
    (CONJUNCTS_THEN2 (LABEL_TAC "vc") (LABEL_TAC "acc"))))) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "bnd")) o
    MATCH_MP TR_TENSOR_DIAGONAL_RECUT_SLABS_STAGE_PARTS) THEN
  USE_THEN "al" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter_allowed]) THEN
  MP_TAC(ISPEC `p:K#num#(num->(C+bool option)#int)->bool` TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->K#num#(num->(C+bool option)#int)` (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))) THEN
  SUBGOAL_THEN `(!m. m IN {i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)} ==> (e:num->K#num#(num->(C+bool option)#int)) m IN p) /\
                (!y. y IN p ==> ?!m. m IN {i:num | i < CARD p} /\ e m = y)` (LABEL_TAC "bij") THENL
   [USE_THEN "e1" (fun th -> USE_THEN "e2" (fun th' -> REWRITE_TAC[th; th'])); ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < CARD (p:K#num#(num->(C+bool option)#int)->bool)
                    ==> (e:num->K#num#(num->(C+bool option)#int)) i IN tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`
    (LABEL_TAC "ej") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`; `p:K#num#(num->(C+bool option)#int)->bool`;
                 `e:num->K#num#(num->(C+bool option)#int)`;
                 `\j. tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)))`;
                 `v:K#num#(num->(C+bool option)#int)->num->num`] TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_COST) THEN
  USE_THEN "bij" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  USE_THEN "bnd" (MP_TAC o SPECL
    [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`;
     `\i. tr_tensor_diagonal_recut_capsule_index ((e:num->K#num#(num->(C+bool option)#int)) i)`;
     `\i. tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) ((e:num->K#num#(num->(C+bool option)#int)) i)`;
     `tr_tensor_diagonal_recut_starter_temperature (p:K#num#(num->(C+bool option)#int)->bool)`;
     `RESTRICTION {i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}
        (\i. (v:K#num#(num->(C+bool option)#int)->num->num) ((e:num->K#num#(num->(C+bool option)#int)) i))`]) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SLABS_JOB_INDEX];
      MP_TAC(ISPECL [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`; `p:K#num#(num->(C+bool option)#int)->bool`;
                     `e:num->K#num#(num->(C+bool option)#int)`;
                     `\j. tr_tensor_diagonal_recut_terminals s (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)))`]
                    TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_NSUM) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_recut_volume; TR_TENSOR_DIAGONAL_RECUT_STARTER_SUM_TERMINALS];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_TEMPERATURE_LE];
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "vc" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_jobs_choices; cartesian_product; IN_ELIM_THM]) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_state];
      USE_THEN "acc" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_stage_accept; tr_tensor_diagonal_recut_stage_cost]) THEN
      REWRITE_TAC[]];
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_exponent; tr_tensor_diagonal_recut_stage_cost] THEN
    MP_TAC(ISPECL [`{i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}`; `p:K#num#(num->(C+bool option)#int)->bool`;
                   `e:num->K#num#(num->(C+bool option)#int)`;
                   `\j. tr_tensor_diagonal_mcard ((v:K#num#(num->(C+bool option)#int)->num->num) j)`]
                  TR_TENSOR_DIAGONAL_RECUT_SLABS_RX_NSUM) THEN
    USE_THEN "bij" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `nsum {i:num | i < CARD (p:K#num#(num->(C+bool option)#int)->bool)}
                    (\i. tr_tensor_diagonal_mcard (RESTRICTION {i:num | i < CARD p}
                           (\i. (v:K#num#(num->(C+bool option)#int)->num->num) ((e:num->K#num#(num->(C+bool option)#int)) i)) i)) =
                  nsum {i:num | i < CARD p} (\i. tr_tensor_diagonal_mcard (v (e i)))` SUBST1_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_volume; MULT_ASSOC]]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_BUNDLE_EQ = prove
 (`!s (A:recut_starter) E p.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     p IN tr_tensor_diagonal_recut_starter_profile s A
     ==> tr_tensor_diagonal_recut_stage_bundle s A E p =
         sum {v | v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_stage_state s A E) p /\
                  tr_tensor_diagonal_recut_stage_accept E p v}
             (\v. tr_tensor_diagonal_recut_stage_term E p v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_recut_stage_state s (A:recut_starter) E =
                (\j. tr_tensor_diagonal_knit_cfg
                       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j)))
                       (tr_tensor_diagonal_recut_starter_bits s A j))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_recut_stage_state]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_bundle; tr_tensor_diagonal_bundle_value; SUM_RESTRICT_SET;
              tr_tensor_diagonal_jobs_choices; tr_tensor_diagonal_recut_stage_accept; tr_tensor_diagonal_recut_stage_cost;
              tr_tensor_diagonal_recut_stage_term; tr_tensor_diagonal_recut_stage_exponent]);;
