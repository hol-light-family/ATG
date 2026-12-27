(* ------------------------------------------------------------------------- *)
(* Simulating a soup by the verifier host: legal payloads (ordinary: blank   *)
(* or a soup row; exterior: by the site header) carry the charges of the     *)
(* corresponding soup contribution as notes on boxes (threshold and coded    *)
(* coordinate) and three special amounts (size cap, exponent against the     *)
(* pin). Legality is cheaply testable, so pair lifting gives an input whose  *)
(* packet permissions enforce it (a session). At this input the admissible   *)
(* plan families correspond to sorted tapes of rows whose multisets are the  *)
(* pinned valid soup configurations, so the verifier counts exactly the      *)
(* soup pin counts, plus one at pin zero (diagonal). Hence the host          *)
(* diagonal: the theorem TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP states it     *)
(* itself (no constant names it; the encoding notes on its quantifiers are   *)
(* in the head of Tensor/tr_tensor_diagonal_host.ml).                        *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_host_packet.ml,                 *)
(* Tensor/tr_tensor_diagonal_host_cargo.ml,                                  *)
(* Tensor/tr_tensor_diagonal_host_verify.ml,                                 *)
(* Tensor/tr_tensor_diagonal_soup.ml, Tensor/tr_tensor_diagonal_soup_fast.ml *)
(* and Tensor/tr_tensor_diagonal_jobs.ml):                                   *)
(* - The soup to simulate: the predicate                                     *)
(*   tr_tensor_diagonal_host_sim s A rowc key coord on the soup and          *)
(*   explicit row, key and coordinate codecs with num bits                   *)
(*   (tr_tensor_diagonal_soup_small_b and tr_tensor_diagonal_soup_fast_data, *)
(*   as in Tensor/tr_tensor_diagonal_soup_fast.ml). The constructions on it  *)
(*   take the codecs they use (rowc and/or coord). The coded coordinate of   *)
(*   c, a word on the numbers below tr_tensor_diagonal_host_span s, is       *)
(*   tr_tensor_diagonal_codec_patch along tr_tensor_diagonal_codec_into_fin, *)
(*   RESTRICTION-ed to the numbers below the span (so that boxes and labels  *)
(*   lie in the codec domains); likewise for the row labels.                 *)
(* - Emissions are pairs em = (dst, amount) of functions on slots (FST em,   *)
(*   SND em) satisfying tr_tensor_diagonal_codec_emissions on the slots      *)
(*   j < tr_tensor_diagonal_host_arity s;                                    *)
(*   tr_tensor_diagonal_host_sim_row_em and                                  *)
(*   tr_tensor_diagonal_host_sim_ext_em are Hilbert choices of padded        *)
(*   emissions (valid by TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM and              *)
(*   _HOST_SIM_EXT_EM, from TR_TENSOR_DIAGONAL_CODEC_EMITS_PAD). Notes are   *)
(*   RESTRICTION-ed to the slots.                                            *)
(* - Payloads, packets, data, plans are the tuples of                        *)
(*   Tensor/tr_tensor_diagonal_host_packet.ml; weights and amounts are       *)
(*   integers (tr_tensor_diagonal_host_sim_unit is &1,                       *)
(*   tr_tensor_diagonal_host_sim_opposite is negation);                      *)
(*   tr_tensor_diagonal_host_sim_three u v is a function on j < 3            *)
(*   (RESTRICTION). tr_tensor_diagonal_host_sim_base is the all-false pid.   *)
(*   tr_tensor_diagonal_host_sim_legal is defined by cases on the header     *)
(*   option; its range of padded payloads ranges over NONE and the rows of   *)
(*   A.                                                                      *)
(* - A session (an input and scripts) is a define_type record with the       *)
(*   accessors tr_tensor_diagonal_host_sim_session_input,                    *)
(*   tr_tensor_diagonal_host_sim_session_scripts and the validity            *)
(*   tr_tensor_diagonal_host_sim_session s A rowc coord J: the input lies    *)
(*   in tr_tensor_diagonal_scale_input s, scripts of data are scripts, and   *)
(*   for typed headers and packets a packet is allowed at the input exactly  *)
(*   when its body is legal and its script is that of the session.           *)
(* - The tapes are the set tr_tensor_diagonal_host_sim_session_tape s A of   *)
(*   EXTENSIONAL functions on the positions below 2 EXP (L + qh), for        *)
(*   tr_tensor_diagonal_scale_L s and tr_tensor_diagonal_host_qh s, with     *)
(*   values NONE or rows of A. tr_tensor_diagonal_host_sim_session_plans is  *)
(*   RESTRICTION-ed to pids and seats (members of                            *)
(*   tr_tensor_diagonal_host_plans s). That a tape is sorted is written out  *)
(*   on the positions with the packet order                                  *)
(*   tr_tensor_diagonal_host_packet_le s;                                    *)
(*   tr_tensor_diagonal_host_sim_session_good is a set of tapes. The         *)
(*   contents of a tape are tr_tensor_diagonal_recut_contents on the         *)
(*   positions.                                                              *)
(* - TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PROD_PLANS is stated for integer    *)
(*   products, and for integer sums as _HOST_SIM_SESSION_SUM_PLANS.          *)
(* - The scale s and the soup A carry their validity as hypotheses           *)
(*   (tr_tensor_diagonal_scale s, tr_tensor_diagonal_soup A); pins are       *)
(*   numbers in tr_tensor_diagonal_scale_pin s; headers, packets, plans      *)
(*   are typed by membership.                                                *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 111 of 112 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_host_verify.ml";;
needs "Tensor/tr_tensor_diagonal_jobs.ml";;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The soup to simulate.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sim = new_definition
 `tr_tensor_diagonal_host_sim s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (key:(K->bool)#(num->bool)#(K->num->bool))
      (coord:(C->bool)#(num->bool)#(C->num->bool)) <=>
    tr_tensor_diagonal_soup_small_b s A /\
    tr_tensor_diagonal_soup_fast_data s A (tr_tensor_diagonal_host_arity_gate s) (tr_tensor_diagonal_host_arity s)
      rowc key coord`;;

(* ------------------------------------------------------------------------- *)
(* Soup charges in notes.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sim_box = new_definition
 `tr_tensor_diagonal_host_sim_box s (A:diagonal_soup)
      (coord:(C->bool)#(num->bool)#(C->num->bool)) (c:C) =
    (tr_tensor_diagonal_soup_threshold A c,
     RESTRICTION {i:num | i < tr_tensor_diagonal_host_span s}
       (tr_tensor_diagonal_codec_patch coord
          (tr_tensor_diagonal_codec_into_fin coord (tr_tensor_diagonal_host_span s)) c))`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_codec rowc /\ tr_tensor_diagonal_codec_dom rowc = tr_tensor_diagonal_soup_Row A /\
         tr_tensor_diagonal_codec coord /\ tr_tensor_diagonal_codec_dom coord = tr_tensor_diagonal_soup_Coord A /\
         tr_tensor_diagonal_codec_len rowc <= tr_tensor_diagonal_host_arity s /\
         tr_tensor_diagonal_codec_len coord <= tr_tensor_diagonal_host_arity s /\
         tr_tensor_diagonal_codec_len rowc <= tr_tensor_diagonal_host_span s /\
         tr_tensor_diagonal_codec_len coord <= tr_tensor_diagonal_host_span s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data; tr_tensor_diagonal_codec_fast] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_arity s <= tr_tensor_diagonal_host_span s` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_arity; tr_tensor_diagonal_host_span] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PATCH_EQ = prove
 (`!(c:diagonal_codec) n x y.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_len c <= n /\
     x IN tr_tensor_diagonal_codec_dom c /\ y IN tr_tensor_diagonal_codec_dom c /\
     RESTRICTION {i:num | i < n} (tr_tensor_diagonal_codec_patch c (tr_tensor_diagonal_codec_into_fin c n) x) =
     RESTRICTION {i:num | i < n} (tr_tensor_diagonal_codec_patch c (tr_tensor_diagonal_codec_into_fin c n) y)
     ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_CODEC_INTO_FIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:diagonal_codec`; `tr_tensor_diagonal_codec_into_fin (c:diagonal_codec) n`]
    TR_TENSOR_DIAGONAL_CODEC_PATCH_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_SMT_TAC[RESTRICTION;
    TR_TENSOR_DIAGONAL_CODEC_PATCH_OUTSIDE]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_BOX_INJECTIVE = prove
 (`!s (A:diagonal_soup) rowc key coord c c'.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     c IN tr_tensor_diagonal_soup_Coord A /\ c' IN tr_tensor_diagonal_soup_Coord A /\
     tr_tensor_diagonal_host_sim_box s A coord c = tr_tensor_diagonal_host_sim_box s A coord c'
     ==> c = c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_box; PAIR_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PATCH_EQ]);;

let tr_tensor_diagonal_host_sim_notes = new_definition
 `tr_tensor_diagonal_host_sim_notes s (A:diagonal_soup)
      (coord:(C->bool)#(num->bool)#(C->num->bool)) (em:(num->X->C)#(num->X->int)) (a:X) =
    RESTRICTION {j:num | j < tr_tensor_diagonal_host_arity s}
      (\j. tr_tensor_diagonal_host_sim_box s A coord (FST em j a),SND em j a)`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_EM = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q (Ix:I->bool) dst amount i.
     tr_tensor_diagonal_codec_emissions c w U S k q Ix dst amount /\ i IN Ix
     ==> tr_tensor_diagonal_codec_easy c w U S k (dst i) /\
         (!x. x IN U ==> dst i x IN tr_tensor_diagonal_codec_dom c) /\
         tr_tensor_diagonal_digits w U S k (amount i) /\
         (!x. x IN U ==> abs (amount i x) <= &2 pow k)`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emissions]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_BOX = prove
 (`!s (A:diagonal_soup) rowc key coord (U:X->bool) S q em a c.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) U S (tr_tensor_diagonal_host_arity s) q
       {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em) /\
     a IN U /\ c IN tr_tensor_diagonal_soup_Coord A
     ==> tr_tensor_diagonal_host_notes_amt s (tr_tensor_diagonal_host_sim_notes s A coord em a)
           (tr_tensor_diagonal_host_sim_box s A coord c) = q a c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  MP_TAC(ISPECL [`coord:(C->bool)#(num->bool)#(C->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                 `U:X->bool`; `S:(X->bool)->bool`; `tr_tensor_diagonal_host_arity s`; `q:X->C->int`;
                 `{j:num | j < tr_tensor_diagonal_host_arity s}`; `FST (em:(num->X->C)#(num->X->int))`;
                 `SND (em:(num->X->C)#(num->X->int))`; `a:X`; `c:C`] TR_TENSOR_DIAGONAL_CODEC_EMISSIONS_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_notes_amt; tr_tensor_diagonal_host_sim_notes] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  SUBGOAL_THEN `FST (em:(num->X->C)#(num->X->int)) j a IN tr_tensor_diagonal_soup_Coord (A:diagonal_soup)`
  ASSUME_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_EM]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_BOX_INJECTIVE]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_OUTSIDE = prove
 (`!s (A:diagonal_soup) rowc key coord (U:X->bool) S q em a b.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) U S (tr_tensor_diagonal_host_arity s) q
       {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em) /\
     a IN U /\ ~(?c. c IN tr_tensor_diagonal_soup_Coord A /\ b = tr_tensor_diagonal_host_sim_box s A coord c)
     ==> tr_tensor_diagonal_host_notes_amt s (tr_tensor_diagonal_host_sim_notes s A coord em a) b = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_notes_amt; tr_tensor_diagonal_host_sim_notes] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  EXISTS_TAC `FST (em:(num->X->C)#(num->X->int)) j a` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_EM]);;

let hsim_has c tm = can (find_term (fun u -> try fst(dest_const u) = c with Failure _ -> false)) tm;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SIGNED_MONO = prove
 (`!s z. abs z <= &2 pow tr_tensor_diagonal_host_arity s
         ==> z IN tr_tensor_diagonal_signed (tr_tensor_diagonal_host_span s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_signed; IN_ELIM_THM] THEN
  TRANS_TAC INT_LE_TRANS `(&2:int) pow tr_tensor_diagonal_host_arity s` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_POW_MONO THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[tr_tensor_diagonal_host_arity; tr_tensor_diagonal_host_span] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_HOST_SIM_EASY_NOTES = prove
 (`!s (A:diagonal_soup) rowc key coord (U:X->bool) S q em.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) U S (tr_tensor_diagonal_host_arity s) q
       {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em)
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_notes_codec s) (tr_tensor_diagonal_host_arity_gate s) U S
           (tr_tensor_diagonal_scale_B s (10 EXP 610)) (tr_tensor_diagonal_host_sim_notes s A coord em)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_sim" (concl th))) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_notes_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`coord:(C->bool)#(num->bool)#(C->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                 `U:X->bool`; `S:(X->bool)->bool`; `tr_tensor_diagonal_host_arity s`; `q:X->C->int`;
                 `{j:num | j < tr_tensor_diagonal_host_arity s}`; `FST (em:(num->X->C)#(num->X->int))`;
                 `SND (em:(num->X->C)#(num->X->int))`; `j:num`] TR_TENSOR_DIAGONAL_HOST_SIMULATE_EM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
  EXISTS_TAC `\a:X. (tr_tensor_diagonal_host_sim_box s (A:diagonal_soup) coord (FST (em:(num->X->C)#(num->X->int)) j a),
                     SND em j a)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `a:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_notes; RESTRICTION]] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; tr_tensor_diagonal_host_box_codec;
              tr_tensor_diagonal_host_sim_box; TR_TENSOR_DIAGONAL_CODEC_EASY_BOOL_IFF] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_len (coord:(C->bool)#(num->bool)#(C->num->bool)) *
                tr_tensor_diagonal_host_arity s + tr_tensor_diagonal_host_arity s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_COMP THEN ASM_REWRITE_TAC[ETA_AX];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `tr_tensor_diagonal_codec_len (coord:(C->bool)#(num->bool)#(C->num->bool)) <=
                 tr_tensor_diagonal_host_arity s`; tr_tensor_diagonal_host_arity] []];
    REWRITE_TAC[tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_HOST_PKT_EASY_WORD_RESTRICT] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `tr_tensor_diagonal_host_arity s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PATCH THEN ASM_SMT_TAC[ETA_AX;
       TR_TENSOR_DIAGONAL_CODEC_INTO_FIN];
      REWRITE_TAC[tr_tensor_diagonal_host_arity] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
      CONV_TAC NUM_REDUCE_CONV];
    ASM_SIMP_TAC[tr_tensor_diagonal_host_amt_codec; ETA_AX;
      TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF; TR_TENSOR_DIAGONAL_HOST_SIMULATE_SIGNED_MONO] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_host_arity s` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_host_arity] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let tr_tensor_diagonal_host_sim_row_em = new_definition
 `tr_tensor_diagonal_host_sim_row_em s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) =
    @em:(num->R->C)#(num->R->int).
       tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) (tr_tensor_diagonal_soup_Row A)
         (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_host_arity s) (tr_tensor_diagonal_soup_charge A)
         {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em)`;;

let tr_tensor_diagonal_host_sim_ext_em = new_definition
 `tr_tensor_diagonal_host_sim_ext_em s (A:diagonal_soup)
      (coord:(C->bool)#(num->bool)#(C->num->bool)) =
    @em:(num->(num->bool)#bool->C)#(num->(num->bool)#bool->int).
       tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s)
         (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
         (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_host_arity s)
         (\p. tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p))
         {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em)`;;

(* The chosen emissions are emissions.                                       *)

let TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) (tr_tensor_diagonal_soup_Row A)
           (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_host_arity s) (tr_tensor_diagonal_soup_charge A)
           {j:num | j < tr_tensor_diagonal_host_arity s}
           (FST (tr_tensor_diagonal_host_sim_row_em s A rowc coord))
           (SND (tr_tensor_diagonal_host_sim_row_em s A rowc coord))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_row_em] THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data]) THEN
  MP_TAC(ISPECL [`coord:(C->bool)#(num->bool)#(C->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                 `tr_tensor_diagonal_soup_Row (A:diagonal_soup)`;
                 `tr_tensor_diagonal_codec_src (rowc:(R->bool)#(num->bool)#(R->num->bool))`;
                 `tr_tensor_diagonal_host_arity s`; `tr_tensor_diagonal_soup_charge (A:diagonal_soup)`]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_PAD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN EXISTS_TAC `(dst:num->R->C,amount:num->R->int)` THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_EXT_EM = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)) (tr_tensor_diagonal_host_arity s)
           (\p. tr_tensor_diagonal_soup_ext_charge A (FST p) (SND p))
           {j:num | j < tr_tensor_diagonal_host_arity s}
           (FST (tr_tensor_diagonal_host_sim_ext_em s A coord))
           (SND (tr_tensor_diagonal_host_sim_ext_em s A coord))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_ext_em] THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data]) THEN
  MP_TAC(ISPECL [`coord:(C->bool)#(num->bool)#(C->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                 `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s)`;
                 `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_soup_input_codec s)`;
                 `tr_tensor_diagonal_host_arity s`;
                 `\p:(num->bool)#bool. tr_tensor_diagonal_soup_ext_charge (A:diagonal_soup) (FST p) (SND p)`]
    TR_TENSOR_DIAGONAL_CODEC_EMITS_PAD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN EXISTS_TAC `(dst:num->(num->bool)#bool->C,amount:num->(num->bool)#bool->int)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Legal payloads.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sim_unit = new_definition
 `tr_tensor_diagonal_host_sim_unit = &1:int`;;

let tr_tensor_diagonal_host_sim_blank = new_definition
 `tr_tensor_diagonal_host_sim_blank s =
    (RESTRICTION {i:num | i < tr_tensor_diagonal_host_span s} (\i. F),
     tr_tensor_diagonal_host_sim_unit,
     RESTRICTION {j:num | j < 3} (\j. tr_tensor_diagonal_host_zero_amt),
     RESTRICTION {j:num | j < tr_tensor_diagonal_host_arity s}
       (\j. (F,RESTRICTION {i:num | i < tr_tensor_diagonal_host_span s} (\i. F)),tr_tensor_diagonal_host_zero_amt))`;;

let TR_TENSOR_DIAGONAL_HOST_SIM_BLANK_NOTES = prove
 (`!s b. tr_tensor_diagonal_host_notes_amt s
           (tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_sim_blank s)) b = &0`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_notes_amt; tr_tensor_diagonal_host_payload_notes;
    tr_tensor_diagonal_host_sim_blank; ISUM_EQ_0; RESTRICTION; TR_TENSOR_DIAGONAL_POST_AT_APPLY;
    tr_tensor_diagonal_host_zero_amt; COND_ID]);;

let tr_tensor_diagonal_host_sim_opposite = new_definition
 `tr_tensor_diagonal_host_sim_opposite (u:int) = --u`;;

let tr_tensor_diagonal_host_sim_three = new_definition
 `tr_tensor_diagonal_host_sim_three (u:int) (v:int) =
    RESTRICTION {j:num | j < 3}
      (\j. if j = 0 then u else if j = 1 then v else tr_tensor_diagonal_host_sim_opposite v)`;;

let tr_tensor_diagonal_host_sim_exponent = new_definition
 `tr_tensor_diagonal_host_sim_exponent (A:diagonal_soup) (r:R) = tr_tensor_diagonal_soup_exp A r`;;

let tr_tensor_diagonal_host_sim_row = new_definition
 `tr_tensor_diagonal_host_sim_row s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) (r:R) =
    (RESTRICTION {i:num | i < tr_tensor_diagonal_host_span s}
       (tr_tensor_diagonal_codec_patch rowc (tr_tensor_diagonal_codec_into_fin rowc (tr_tensor_diagonal_host_span s)) r),
     tr_tensor_diagonal_soup_weight A r,
     tr_tensor_diagonal_host_sim_three tr_tensor_diagonal_host_one_amt (tr_tensor_diagonal_host_sim_exponent A r),
     tr_tensor_diagonal_host_sim_notes s A coord (tr_tensor_diagonal_host_sim_row_em s A rowc coord) r)`;;

let tr_tensor_diagonal_host_sim_padded = new_definition
 `tr_tensor_diagonal_host_sim_padded s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) (a:R option) =
    tr_tensor_diagonal_option_elim (tr_tensor_diagonal_host_sim_blank s)
      (tr_tensor_diagonal_host_sim_row s A rowc coord) a`;;

let TR_TENSOR_DIAGONAL_HOST_SIM_ROW_NE = prove
 (`!s (A:diagonal_soup) rowc coord r.
     ~(tr_tensor_diagonal_host_sim_row s A rowc coord r = tr_tensor_diagonal_host_sim_blank s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_row; tr_tensor_diagonal_host_sim_blank; PAIR_EQ] THEN
  DISCH_THEN(MP_TAC o C AP_THM `0` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_three; RESTRICTION; IN_ELIM_THM; ARITH;
              tr_tensor_diagonal_host_one_amt; tr_tensor_diagonal_host_zero_amt] THEN
  CONV_TAC INT_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_HOST_SIM_PADDED_INJECTIVE = prove
 (`!s (A:diagonal_soup) rowc key coord a b.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     a IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\
     b IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\
     tr_tensor_diagonal_host_sim_padded s A rowc coord a = tr_tensor_diagonal_host_sim_padded s A rowc coord b
     ==> a = b`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> STRUCT_CASES_TAC(ISPEC v (cases "option"))) [`a:R option`; `b:R option`] THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ; UNWIND_THM1;
    tr_tensor_diagonal_host_sim_padded; tr_tensor_diagonal_option_elim;
    GSYM TR_TENSOR_DIAGONAL_HOST_SIM_ROW_NE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_row; PAIR_EQ] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PATCH_EQ]);;

let tr_tensor_diagonal_host_sim_base = new_definition
 `tr_tensor_diagonal_host_sim_base s = RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F)`;;

let tr_tensor_diagonal_host_sim_cap = new_definition
 `tr_tensor_diagonal_host_sim_cap (A:diagonal_soup) = --(&(tr_tensor_diagonal_soup_cap A)):int`;;

let tr_tensor_diagonal_host_sim_pin = new_definition
 `tr_tensor_diagonal_host_sim_pin (i:num) = &i:int`;;

let tr_tensor_diagonal_host_sim_exterior = new_definition
 `tr_tensor_diagonal_host_sim_exterior s (A:diagonal_soup)
      (coord:(C->bool)#(num->bool)#(C->num->bool)) (h:(num->bool)#bool#num) =
    (RESTRICTION {i:num | i < tr_tensor_diagonal_host_span s} (\i. F),
     tr_tensor_diagonal_host_sim_unit,
     (if FST h = tr_tensor_diagonal_host_sim_base s
      then tr_tensor_diagonal_host_sim_three (tr_tensor_diagonal_host_sim_cap A)
             (tr_tensor_diagonal_host_sim_pin (SND (SND h)))
      else RESTRICTION {j:num | j < 3} (\j. tr_tensor_diagonal_host_zero_amt)),
     tr_tensor_diagonal_host_sim_notes s A coord (tr_tensor_diagonal_host_sim_ext_em s A coord) (FST h,FST (SND h)))`;;

let tr_tensor_diagonal_host_sim_legal = define
 `(tr_tensor_diagonal_host_sim_legal s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool))
      ((NONE:((num->bool)#bool#num)option),(b:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))) <=>
    b IN IMAGE (tr_tensor_diagonal_host_sim_padded s A rowc coord)
           ((NONE:R option) INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A))) /\
  (tr_tensor_diagonal_host_sim_legal s A rowc coord (SOME h,b) <=>
    tr_tensor_diagonal_host_sim_exterior s A coord h = b)`;;

(* ------------------------------------------------------------------------- *)
(* Complexity.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE = prove
 (`!s (U:X->bool) S u v j.
     tr_tensor_diagonal_scale s /\ j < 3 /\ abs u <= &2 pow tr_tensor_diagonal_host_span s /\
     (!a. a IN U ==> abs (v a) <= &2 pow tr_tensor_diagonal_host_span s) /\
     tr_tensor_diagonal_digits (tr_tensor_diagonal_host_arity_gate s) U S (tr_tensor_diagonal_host_arity s) v
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_amt_codec s) (tr_tensor_diagonal_host_arity_gate s)
           U S (tr_tensor_diagonal_scale_B s (10 EXP 620)) (\a. tr_tensor_diagonal_host_sim_three u (v a) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_three; RESTRICTION; IN_ELIM_THM; tr_tensor_diagonal_host_sim_opposite] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST;
    tr_tensor_diagonal_host_amt_codec] THEN
  ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ETA_AX; TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF; tr_tensor_diagonal_signed;
      IN_ELIM_THM]
      THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_host_arity s` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_host_arity] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
    CONV_TAC NUM_REDUCE_CONV;
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF; tr_tensor_diagonal_signed; IN_ELIM_THM;
      INT_ABS_NEG] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `(tr_tensor_diagonal_host_span s + 2) * (tr_tensor_diagonal_host_arity s + 3)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_NEG THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[tr_tensor_diagonal_host_arity; tr_tensor_diagonal_host_span] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_EASY_ROW = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_payload_codec s) (tr_tensor_diagonal_host_arity_gate s)
           (tr_tensor_diagonal_soup_Row A) (tr_tensor_diagonal_codec_src rowc) (tr_tensor_diagonal_scale_B s (10 EXP 620))
           (tr_tensor_diagonal_host_sim_row s A rowc coord)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_sim" (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup] o
    check (fun th -> hsim_has "tr_tensor_diagonal_soup" (concl th) && not (hsim_has "tr_tensor_diagonal_host_sim" (concl th)) &&
                     not (is_eq (concl th)))) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF; tr_tensor_diagonal_host_payload_label;
    tr_tensor_diagonal_host_payload_wt; tr_tensor_diagonal_host_payload_special;
    tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_row] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_HOST_PKT_EASY_WORD_RESTRICT] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PATCH THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rowc:(R->bool)#(num->bool)#(R->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                     `tr_tensor_diagonal_scale_B s (10 EXP 620)`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_INTO_FIN]];
    ASM_SIMP_TAC[ETA_AX; TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_IFF; tr_tensor_diagonal_signed;
      IN_ELIM_THM; INT_POW] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `tr_tensor_diagonal_host_arity s` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_host_arity] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
    CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_exponent] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_one_amt; INT_ABS_NUM] THEN MATCH_MP_TAC INT_POW_LE_1 THEN INT_ARITH_TAC;
      X_GEN_TAC `r:R` THEN DISCH_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
      EXISTS_TAC `(&2:int) pow tr_tensor_diagonal_host_arity s` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[tr_tensor_diagonal_host_arity; tr_tensor_diagonal_host_span] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 610)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIM_EASY_NOTES THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_EASY = prove
 (`!s w. tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_header_codec s)) 0
           (FST:(num->bool)#bool#num->num->bool) /\
         tr_tensor_diagonal_codec_easy tr_tensor_diagonal_codec_bool w
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_header_codec s)) 0
           (\h:(num->bool)#bool#num. FST (SND h)) /\
         tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pin_codec s) w
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_header_codec s)) 0
           (\h:(num->bool)#bool#num. SND (SND h))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_header_codec s`; `w:num`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  GEN_REWRITE_TAC (LAND_CONV o funpow 5 RATOR_CONV o RAND_CONV) [tr_tensor_diagonal_scale_header_codec] THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; ETA_AX]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN = prove
 (`!s h. h IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s) <=>
         FST h IN tr_tensor_diagonal_scale_pid s /\ SND (SND h) < tr_tensor_diagonal_scale_D s + 1`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; FORALL_PAIR_THM; tr_tensor_diagonal_scale_header;
              IN_CROSS; IN_UNIV; tr_tensor_diagonal_scale_pin; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_EASY_EXTERIOR = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_payload_codec s) (tr_tensor_diagonal_host_arity_gate s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_scale_header_codec s)) (tr_tensor_diagonal_scale_B s (10 EXP 630))
           (tr_tensor_diagonal_host_sim_exterior s A coord)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_arity_gate s`]
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_EASY) THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF; tr_tensor_diagonal_host_payload_label;
    tr_tensor_diagonal_host_payload_wt; tr_tensor_diagonal_host_payload_special;
    tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_exterior;
    TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COND_RATOR; RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pid_codec s) * (0 + 2) +
                tr_tensor_diagonal_scale_B s (10 EXP 620) + 0 + 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_ITE THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
          TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN; tr_tensor_diagonal_host_sim_base;
          tr_tensor_diagonal_scale_pid; IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE THEN
        ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_cap; tr_tensor_diagonal_host_sim_pin;
          INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
        REPEAT CONJ_TAC THENL
         [TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s
            (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10)` THEN
          CONJ_TAC THENL
           [UNDISCH_TAC `tr_tensor_diagonal_host_sim s (A:diagonal_soup) rowc key coord` THEN
            SIMP_TAC[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_small_b];
            REWRITE_TAC[tr_tensor_diagonal_host_span] THEN
            DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
          X_GEN_TAC `h:(num->bool)#bool#num` THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN] THEN
          STRIP_TAC THEN TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_D s` THEN
          CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[tr_tensor_diagonal_host_span] THEN
          DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
          ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DIGITS_MONO; tr_tensor_diagonal_n_digits;
            TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL; tr_tensor_diagonal_scale_pin_codec;
            TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN]];
        REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST]];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_PID_LEN] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN
    EXISTS_TAC `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_soup_input_codec s) * 0 +
                tr_tensor_diagonal_scale_B s (10 EXP 610)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_COMP THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[tr_tensor_diagonal_soup_input_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
        SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_WORD; TR_TENSOR_DIAGONAL_CODEC_BOOL; FINITE_NUMSEG_LT];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIM_EASY_NOTES THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_EXT_EM];
        REWRITE_TAC[tr_tensor_diagonal_soup_input_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
        ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_scale_pid_codec];
        SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN; tr_tensor_diagonal_soup_input_codec;
          TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; tr_tensor_diagonal_codec_word;
          tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; IN_UNIV;
          tr_tensor_diagonal_scale_pid]];
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN
      CONV_TAC NUM_REDUCE_CONV]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_EASY_IFF = prove
 (`!s w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_data_codec s) w U S k z <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_scale_header_codec s)) w U S k
       (\a. FST (z a)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_payload_codec s) w U S k (\a. SND (z a))`,
  REWRITE_TAC[tr_tensor_diagonal_host_data_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT = prove
 (`!(s:A->bool) (f:A->B). EXTENSIONAL s (RESTRICTION s f)`,
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_ARITY_SPAN = prove
 (`!s (z:int). abs z <= &2 pow tr_tensor_diagonal_host_arity s ==> abs z <= &2 pow tr_tensor_diagonal_host_span s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN
  EXISTS_TAC `(&2:int) pow tr_tensor_diagonal_host_arity s` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_POW_MONO THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[tr_tensor_diagonal_host_arity; tr_tensor_diagonal_host_span] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_B_MONO THEN CONV_TAC NUM_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE_IN = prove
 (`!s (u:int) (v:int). abs u <= &2 pow tr_tensor_diagonal_host_span s /\ abs v <= &2 pow tr_tensor_diagonal_host_span s
           ==> tr_tensor_diagonal_host_sim_three u v IN
               cartesian_product {j:num | j < 3} (\j. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_sim_three; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_amt_codec; tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              tr_tensor_diagonal_signed; IN_ELIM_THM; RESTRICTION; tr_tensor_diagonal_host_sim_opposite] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_NOTES_IN = prove
 (`!s (A:diagonal_soup) rowc key coord (U:X->bool) S q em a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_codec_emissions coord (tr_tensor_diagonal_host_arity_gate s) U S (tr_tensor_diagonal_host_arity s) q
       {j:num | j < tr_tensor_diagonal_host_arity s} (FST em) (SND em) /\
     a IN U
     ==> tr_tensor_diagonal_host_sim_notes s A coord em a IN tr_tensor_diagonal_host_notes s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_sim_notes;
              TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`coord:(C->bool)#(num->bool)#(C->num->bool)`; `tr_tensor_diagonal_host_arity_gate s`;
                 `U:X->bool`; `S:(X->bool)->bool`; `tr_tensor_diagonal_host_arity s`; `q:X->C->int`;
                 `{j:num | j < tr_tensor_diagonal_host_arity s}`; `FST (em:(num->X->C)#(num->X->int))`;
                 `SND (em:(num->X->C)#(num->X->int))`; `j:num`] TR_TENSOR_DIAGONAL_HOST_SIMULATE_EM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_CROSS; tr_tensor_diagonal_host_box_codec; tr_tensor_diagonal_host_label_codec;
              tr_tensor_diagonal_host_amt_codec; TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; tr_tensor_diagonal_codec_word;
              tr_tensor_diagonal_codec_bool; tr_tensor_diagonal_codec_signed; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              IN_UNIV; IN_ELIM_THM; tr_tensor_diagonal_signed; tr_tensor_diagonal_host_sim_box;
              TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_ARITY_SPAN THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PAYLOAD_EQ = prove
 (`!s. tr_tensor_diagonal_host_payload s =
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_label_codec s) CROSS
       tr_tensor_diagonal_host_Weight CROSS
       cartesian_product {j:num | j < 3} (\j. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s)) CROSS
       tr_tensor_diagonal_host_notes s`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_ROW_IN = prove
 (`!s (A:diagonal_soup) rowc key coord r.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     r IN tr_tensor_diagonal_soup_Row A
     ==> tr_tensor_diagonal_host_sim_row s A rowc coord r IN tr_tensor_diagonal_host_payload s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_sim" (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup] o
    check (fun th -> hsim_has "tr_tensor_diagonal_soup" (concl th) && not (hsim_has "tr_tensor_diagonal_host_sim" (concl th)) &&
                     not (is_eq (concl th)) && not (hsim_has "IN" (concl th)))) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PAYLOAD_EQ; tr_tensor_diagonal_host_sim_row; IN_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_label_codec; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
                IN_ELIM_THM; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT];
    ASM_SIMP_TAC[tr_tensor_diagonal_host_Weight; tr_tensor_diagonal_signed; IN_ELIM_THM; INT_POW];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE_IN; tr_tensor_diagonal_host_one_amt;
      tr_tensor_diagonal_host_sim_exponent; INT_POW_LE_1;
      TR_TENSOR_DIAGONAL_HOST_SIMULATE_ARITY_SPAN];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_NOTES_IN; TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SPAN_LE = prove
 (`!s (z:int) n. abs z <= &n /\ n <= 2 EXP tr_tensor_diagonal_host_span s
           ==> abs z <= &2 pow tr_tensor_diagonal_host_span s`,
  ASM_SMT_TAC[INT_OF_NUM_POW]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_CAP_LE = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> abs (tr_tensor_diagonal_host_sim_cap A) <= &2 pow tr_tensor_diagonal_host_span s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_SPAN_LE THEN
  EXISTS_TAC `tr_tensor_diagonal_soup_cap (A:diagonal_soup)` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_cap; INT_ABS_NEG; INT_ABS_NUM; INT_LE_REFL] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s
    (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10)` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_host_sim s (A:diagonal_soup) rowc key coord` THEN
    SIMP_TAC[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_small_b];
    REWRITE_TAC[tr_tensor_diagonal_host_span] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PIN_LE = prove
 (`!s i. tr_tensor_diagonal_scale s /\ i < tr_tensor_diagonal_scale_D s + 1
         ==> abs (tr_tensor_diagonal_host_sim_pin i) <= &2 pow tr_tensor_diagonal_host_span s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_SPAN_LE THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_pin; INT_ABS_NUM; INT_LE_REFL] THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_D s` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[tr_tensor_diagonal_host_span] THEN
                  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_IN = prove
 (`!s (A:diagonal_soup) rowc key coord h.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     h IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s)
     ==> tr_tensor_diagonal_host_sim_exterior s A coord h IN tr_tensor_diagonal_host_payload s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PAYLOAD_EQ; tr_tensor_diagonal_host_sim_exterior; IN_CROSS] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_label_codec; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
                IN_ELIM_THM; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT];
    REWRITE_TAC[tr_tensor_diagonal_host_Weight; tr_tensor_diagonal_signed; IN_ELIM_THM; INT_POW;
                tr_tensor_diagonal_host_sim_unit] THEN INT_ARITH_TAC;
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_THREE_IN;
       TR_TENSOR_DIAGONAL_HOST_SIMULATE_CAP_LE; TR_TENSOR_DIAGONAL_HOST_SIMULATE_PIN_LE;
       TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN];
      SIMP_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT; RESTRICTION;
        tr_tensor_diagonal_host_amt_codec; tr_tensor_diagonal_codec_signed;
        TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; tr_tensor_diagonal_signed; IN_ELIM_THM;
        tr_tensor_diagonal_host_zero_amt; INT_ABS_NUM; INT_POW_LE; INT_POS]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_NOTES_IN THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_EXT_EM; TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_IN;
      tr_tensor_diagonal_soup_input_codec; TR_TENSOR_DIAGONAL_HOST_PKT_DOMS;
      tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_bool;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; tr_tensor_diagonal_scale_pid]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_BLANK_IN = prove
 (`!s. tr_tensor_diagonal_host_sim_blank s IN tr_tensor_diagonal_host_payload s`,
  GEN_TAC THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; tr_tensor_diagonal_host_sim_blank; IN_CROSS;
    IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_label_codec; tr_tensor_diagonal_codec_word;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT;
    tr_tensor_diagonal_host_Weight; tr_tensor_diagonal_signed; INT_POW;
    tr_tensor_diagonal_host_sim_unit; INT_ABS_NUM; INT_LE_REFL; RESTRICTION;
    tr_tensor_diagonal_host_amt_codec; tr_tensor_diagonal_codec_signed;
    tr_tensor_diagonal_host_zero_amt; INT_POW_LE; INT_POS; tr_tensor_diagonal_host_box_codec;
    TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; tr_tensor_diagonal_codec_bool; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_BIT_FINISH = prove
 (`!w (U:X->bool) S k b k' b'.
     tr_tensor_diagonal_bit w U S k b
     ==> k <= k' /\ (!x. x IN U ==> (b x <=> b' x)) ==> tr_tensor_diagonal_bit w U S k' b'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `b:X->bool` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_MONO]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM = prove
 (`!s. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_data_codec s) =
       (NONE INSERT IMAGE SOME (tr_tensor_diagonal_scale_header s)) CROSS tr_tensor_diagonal_host_payload s`,
  REWRITE_TAC[GSYM tr_tensor_diagonal_host_data; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_CODECS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_data_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_header_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_payload_codec s)`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_TEST_LEGAL = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_host_arity_gate s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_data_codec s))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_data_codec s)) (tr_tensor_diagonal_host_test_budget s)
           (tr_tensor_diagonal_host_sim_legal s A rowc coord)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_sim" (concl th))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_SIMULATE_CODECS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_data_codec s`; `tr_tensor_diagonal_host_arity_gate s`;
                 `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_data_codec s)`;
                 `tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_data_codec s)`; `0`;
                 `\y:((num->bool)#bool#num)option#((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)). y`;
                 `(NONE:((num->bool)#bool#num)option,tr_tensor_diagonal_host_sim_blank s)`]
    TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ID; TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM;
      IN_CROSS; IN_INSERT; TR_TENSOR_DIAGONAL_HOST_SIMULATE_BLANK_IN];
    DISCH_THEN(LABEL_TAC "hb" o BETA_RULE)] THEN
  MP_TAC(ISPECL [`rowc:(R->bool)#(num->bool)#(R->num->bool)`; `tr_tensor_diagonal_host_data_codec s`;
                 `tr_tensor_diagonal_host_arity_gate s`; `tr_tensor_diagonal_host_arity s`;
                 `tr_tensor_diagonal_scale_B s (10 EXP 620)`; `0`;
                 `\r:R. (NONE:((num->bool)#bool#num)option,tr_tensor_diagonal_host_sim_row s (A:diagonal_soup) rowc coord r)`]
    TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_EASY_IFF;
        TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; ETA_AX; TR_TENSOR_DIAGONAL_HOST_SIM_EASY_ROW];
      MATCH_MP_TAC(INST_TYPE [`:num`,`:C`] TR_TENSOR_DIAGONAL_CODEC_EASY_OF_PATCH) THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_diagonal_codec_into_fin (rowc:(R->bool)#(num->bool)#(R->num->bool)) (tr_tensor_diagonal_host_span s)`;
        `{i:num | i < tr_tensor_diagonal_host_span s}`] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`tr_tensor_diagonal_host_data_codec s`; `tr_tensor_diagonal_host_arity_gate s`;
                       `tr_tensor_diagonal_soup_Row (A:diagonal_soup)`; `0`;
                       `\r:R. (NONE:((num->bool)#bool#num)option,tr_tensor_diagonal_host_sim_row s (A:diagonal_soup) rowc coord r)`]
          TR_TENSOR_DIAGONAL_CODEC_EASY_FROM_INPUT) THEN
        REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_EASY_IFF; TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF;
                    tr_tensor_diagonal_host_payload_label; tr_tensor_diagonal_host_sim_row;
                    tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_HOST_PKT_EASY_WORD_RESTRICT] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_INTO_FIN]];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM; IN_CROSS;
        TR_TENSOR_DIAGONAL_HOST_SIMULATE_ROW_IN]];
    DISCH_THEN(LABEL_TAC "hu")] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_header_codec s`; `tr_tensor_diagonal_host_data_codec s`;
                 `tr_tensor_diagonal_host_arity_gate s`; `tr_tensor_diagonal_scale_B s (10 EXP 9)`;
                 `tr_tensor_diagonal_scale_B s (10 EXP 630)`; `0`;
                 `\h:(num->bool)#bool#num. (SOME h,tr_tensor_diagonal_host_sim_exterior s (A:diagonal_soup) coord h)`]
    TR_TENSOR_DIAGONAL_CODEC_FAST_TEST_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_EASY_IFF] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_SOME THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ID];
        REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_EASY_EXTERIOR]];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_OF_SOME THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_host_data_codec s`; `tr_tensor_diagonal_host_arity_gate s`;
                     `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_header_codec s)`; `0`;
                     `\h:(num->bool)#bool#num. (SOME h,tr_tensor_diagonal_host_sim_exterior s (A:diagonal_soup) coord h)`]
        TR_TENSOR_DIAGONAL_CODEC_EASY_FROM_INPUT) THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_EASY_IFF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM; IN_CROSS; IN_INSERT; IN_IMAGE; option_INJ;
                  option_DISTINCT] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_IN]];
    DISCH_THEN(LABEL_TAC "hv")] THEN
  USE_THEN "hb" (fun hb -> USE_THEN "hu" (fun hu -> USE_THEN "hv" (fun hv ->
    MATCH_MP_TAC (MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_BIT_FINISH
      (MATCH_MP TR_TENSOR_DIAGONAL_BIT_OR (CONJ hb (MATCH_MP TR_TENSOR_DIAGONAL_BIT_OR (CONJ hu hv)))))))) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `0`] TR_TENSOR_DIAGONAL_HOST_FAST_DATA) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN STRIP_TAC THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; tr_tensor_diagonal_host_test_budget; tr_tensor_diagonal_host_arity] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_data_codec s) <= tr_tensor_diagonal_scale_B s (10 EXP 620)`] [];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM] THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:((num->bool)#bool#num)option`;
                       `u:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)`] THEN
  REWRITE_TAC[IN_CROSS] THEN
  STRUCT_CASES_TAC(ISPEC `t:((num->bool)#bool#num)option` (cases "option")) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_legal; PAIR_EQ; option_DISTINCT; option_INJ; IN_INSERT; IN_IMAGE;
                  TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS] THEN
  STRIP_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_sim_padded] THEN MESON_TAC[tr_tensor_diagonal_option_elim];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sessions: an input enforcing legality.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sim_session_INDUCT,tr_tensor_diagonal_host_sim_session_RECURSION = define_type
 "tr_tensor_diagonal_host_sim_session =
    tr_tensor_diagonal_host_sim_mk_session ((num->bool)->bool)
      (((num->bool)#bool#num)option#((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))->num->num->bool)";;

let tr_tensor_diagonal_host_sim_session_input = define
 `tr_tensor_diagonal_host_sim_session_input (tr_tensor_diagonal_host_sim_mk_session x sc) = x`;;

let tr_tensor_diagonal_host_sim_session_scripts = define
 `tr_tensor_diagonal_host_sim_session_scripts (tr_tensor_diagonal_host_sim_mk_session x sc) = sc`;;

let tr_tensor_diagonal_host_sim_session = new_definition
 `tr_tensor_diagonal_host_sim_session s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) J <=>
    tr_tensor_diagonal_host_sim_session_input J IN tr_tensor_diagonal_scale_input s /\
    (!d. d IN tr_tensor_diagonal_host_data s
         ==> tr_tensor_diagonal_host_sim_session_scripts J d IN tr_tensor_diagonal_host_script s) /\
    (!t u. t IN ((NONE:((num->bool)#bool#num)option) INSERT IMAGE SOME (tr_tensor_diagonal_scale_header s)) /\
           u IN tr_tensor_diagonal_host_packet s
           ==> (tr_tensor_diagonal_host_allowed s (tr_tensor_diagonal_host_sim_session_input J) t u <=>
                tr_tensor_diagonal_host_sim_legal s A rowc coord (t,tr_tensor_diagonal_host_packet_body u) /\
                tr_tensor_diagonal_host_sim_session_scripts J (t,tr_tensor_diagonal_host_packet_body u) =
                tr_tensor_diagonal_host_packet_script u))`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_REQ_OUT = prove
 (`!s x (y:num->num->bool) i j.
     tr_tensor_diagonal_scale s /\ ~(j < tr_tensor_diagonal_scale_L s)
     ==> ~(tr_tensor_diagonal_joint_pairs_request (tr_tensor_diagonal_host_data_codec s)
             (tr_tensor_diagonal_host_test_budget s) (tr_tensor_diagonal_host_arity_gate s)
             (tr_tensor_diagonal_scale_L s) x y i j)`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_request] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PATCH_OUTSIDE; TR_TENSOR_DIAGONAL_CODEC_INTO_FIN;
    TR_TENSOR_DIAGONAL_DSL_LIFT_QUERY; TR_TENSOR_DIAGONAL_HOST_WIDTH_LE]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PACKET_IN = prove
 (`!s u. u IN tr_tensor_diagonal_host_packet s <=>
         tr_tensor_diagonal_host_packet_body u IN tr_tensor_diagonal_host_payload s /\
         tr_tensor_diagonal_host_packet_script u IN tr_tensor_diagonal_host_script s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS;
    tr_tensor_diagonal_host_packet_body; tr_tensor_diagonal_host_packet_script]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_EXISTS_SESSION = prove
 (`!s (A:diagonal_soup) rowc key coord.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord
     ==> ?J. tr_tensor_diagonal_host_sim_session s A rowc coord J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_data_codec s`; `tr_tensor_diagonal_host_test_budget s`;
                 `tr_tensor_diagonal_host_arity_gate s`; `tr_tensor_diagonal_scale_L s`;
                 `tr_tensor_diagonal_host_arity_gate s`;
                 `tr_tensor_diagonal_host_sim_legal s (A:diagonal_soup) rowc coord`]
    TR_TENSOR_DIAGONAL_JOINT_PAIRS_REALIZE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_CODECS; TR_TENSOR_DIAGONAL_HOST_WIDTH_LE;
      TR_TENSOR_DIAGONAL_HOST_SIM_TEST_LEGAL; tr_tensor_diagonal_host_test_budget;
      TR_TENSOR_DIAGONAL_SCALE_B_POS; ARITH_RULE `MAX 4 w <= w <=> 4 <= w`;
      tr_tensor_diagonal_host_arity_gate] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_host_sim_mk_session
                (RESTRICTION (tr_tensor_diagonal_scale_pid s)
                   (\p. allow (\j. if j < tr_tensor_diagonal_scale_L s then p j else F)))
                (H:((num->bool)#bool#num)option#((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))->num->num->bool)` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session; tr_tensor_diagonal_host_sim_session_input;
              tr_tensor_diagonal_host_sim_session_scripts] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_input; IN_ELIM_THM; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT];
    ASM_SMT_TAC[tr_tensor_diagonal_host_data; tr_tensor_diagonal_host_script];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PACKET_IN] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_allowed; tr_tensor_diagonal_host_requests] THEN
    SUBGOAL_THEN
     `!i. RESTRICTION (tr_tensor_diagonal_scale_pid s)
            (\p. allow (\j. if j < tr_tensor_diagonal_scale_L s then p j else F))
            (tr_tensor_diagonal_host_request s t u i) <=>
          allow (tr_tensor_diagonal_joint_pairs_request (tr_tensor_diagonal_host_data_codec s)
                   (tr_tensor_diagonal_host_test_budget s) (tr_tensor_diagonal_host_arity_gate s)
                   (tr_tensor_diagonal_scale_L s) (t,tr_tensor_diagonal_host_packet_body u)
                   (tr_tensor_diagonal_host_packet_script u) i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[RESTRICTION; TR_TENSOR_DIAGONAL_HOST_REQUEST_PID] THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[tr_tensor_diagonal_host_request; RESTRICTION; IN_ELIM_THM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_REQ_OUT];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_DATA_DOM; IN_CROSS;
        tr_tensor_diagonal_host_script]]]);;

let tr_tensor_diagonal_host_sim_session_ord = new_definition
 `tr_tensor_diagonal_host_sim_session_ord s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) J (a:R option) =
    (tr_tensor_diagonal_host_sim_padded s A rowc coord a,
     tr_tensor_diagonal_host_sim_session_scripts J (NONE,tr_tensor_diagonal_host_sim_padded s A rowc coord a))`;;

let tr_tensor_diagonal_host_sim_session_ext = new_definition
 `tr_tensor_diagonal_host_sim_session_ext s (A:diagonal_soup)
      (coord:(C->bool)#(num->bool)#(C->num->bool)) J (h:(num->bool)#bool#num) =
    (tr_tensor_diagonal_host_sim_exterior s A coord h,
     tr_tensor_diagonal_host_sim_session_scripts J (SOME h,tr_tensor_diagonal_host_sim_exterior s A coord h))`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SESSION_OK = prove
 (`!s (A:diagonal_soup) rowc coord J t u.
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\
     t IN ((NONE:((num->bool)#bool#num)option) INSERT IMAGE SOME (tr_tensor_diagonal_scale_header s)) /\
     u IN tr_tensor_diagonal_host_packet s
     ==> (tr_tensor_diagonal_host_allowed s (tr_tensor_diagonal_host_sim_session_input J) t u <=>
          tr_tensor_diagonal_host_sim_legal s A rowc coord (t,tr_tensor_diagonal_host_packet_body u) /\
          tr_tensor_diagonal_host_sim_session_scripts J (t,tr_tensor_diagonal_host_packet_body u) =
          tr_tensor_diagonal_host_packet_script u)`,
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_NONE = prove
 (`!s (A:diagonal_soup) rowc key coord J u.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ u IN tr_tensor_diagonal_host_packet s
     ==> (tr_tensor_diagonal_host_allowed s (tr_tensor_diagonal_host_sim_session_input J) NONE u <=>
          ?a. a IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\
              tr_tensor_diagonal_host_sim_session_ord s A rowc coord J a = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
                 `rowc:(R->bool)#(num->bool)#(R->num->bool)`; `coord:(C->bool)#(num->bool)#(C->num->bool)`;
                 `J:tr_tensor_diagonal_host_sim_session`; `NONE:((num->bool)#bool#num)option`;
                 `u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)`]
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_SESSION_OK) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_sim_legal; IN_IMAGE; tr_tensor_diagonal_host_sim_session_ord;
    tr_tensor_diagonal_host_packet_body; tr_tensor_diagonal_host_packet_script]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_SOME = prove
 (`!s (A:diagonal_soup) rowc key coord J h u.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\
     h IN tr_tensor_diagonal_scale_header s /\ u IN tr_tensor_diagonal_host_packet s
     ==> (tr_tensor_diagonal_host_allowed s (tr_tensor_diagonal_host_sim_session_input J) (SOME h) u <=>
          tr_tensor_diagonal_host_sim_session_ext s A coord J h = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
                 `rowc:(R->bool)#(num->bool)#(R->num->bool)`; `coord:(C->bool)#(num->bool)#(C->num->bool)`;
                 `J:tr_tensor_diagonal_host_sim_session`; `SOME (h:(num->bool)#bool#num)`;
                 `u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)`]
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_SESSION_OK) THEN
  ASM_SMT_TAC[IN_IMAGE; tr_tensor_diagonal_host_sim_legal;
    tr_tensor_diagonal_host_sim_session_ext; tr_tensor_diagonal_host_packet_body;
    tr_tensor_diagonal_host_packet_script]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ORD_INJECTIVE = prove
 (`!s (A:diagonal_soup) rowc key coord J a b.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     a IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\
     b IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\
     tr_tensor_diagonal_host_sim_session_ord s A rowc coord J a =
     tr_tensor_diagonal_host_sim_session_ord s A rowc coord J b
     ==> a = b`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_sim_session_ord;
    TR_TENSOR_DIAGONAL_HOST_SIM_PADDED_INJECTIVE]);;

(* Tapes of optional rows and the plans they define.                        *)

let tr_tensor_diagonal_host_sim_session_tape = new_definition
 `tr_tensor_diagonal_host_sim_session_tape s (A:diagonal_soup) =
    cartesian_product {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)}
      (\k. (NONE:R option) INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A))`;;

let tr_tensor_diagonal_host_sim_session_plans = new_definition
 `tr_tensor_diagonal_host_sim_session_plans s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) J i
      (a:num->R option) =
    RESTRICTION (tr_tensor_diagonal_scale_pid s)
      (\p. RESTRICTION (tr_tensor_diagonal_host_seat s)
             (\k. tr_tensor_diagonal_option_elim
                    (tr_tensor_diagonal_host_sim_session_ext s A coord J
                       (tr_tensor_diagonal_host_header (tr_tensor_diagonal_host_sim_session_input J) i p))
                    (\j. tr_tensor_diagonal_host_sim_session_ord s A rowc coord J
                           (a (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_qh s) (p,j))))
                    k))`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT = prove
 (`!s h. (!p j. p IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP h
                ==> tr_tensor_diagonal_host_slot s h (p,j) < 2 EXP (tr_tensor_diagonal_scale_L s + h)) /\
         (!p j p' j'. p IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP h /\
                      p' IN tr_tensor_diagonal_scale_pid s /\ j' < 2 EXP h /\
                      tr_tensor_diagonal_host_slot s h (p,j) = tr_tensor_diagonal_host_slot s h (p',j')
                      ==> p = p' /\ j = j') /\
         (!k. k < 2 EXP (tr_tensor_diagonal_scale_L s + h)
              ==> ?p j. p IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP h /\
                        tr_tensor_diagonal_host_slot s h (p,j) = k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_SLOT) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN = prove
 (`!s (A:diagonal_soup) a.
     a IN tr_tensor_diagonal_host_sim_session_tape s A <=>
     EXTENSIONAL {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a /\
     (!k. k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
          ==> a k IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)))`,
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session_tape; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_NONE = prove
 (`!s (A:diagonal_soup) rowc coord J i a p.
     p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p NONE =
         tr_tensor_diagonal_host_sim_session_ext s A coord J
           (tr_tensor_diagonal_host_header (tr_tensor_diagonal_host_sim_session_input J) i p)`,
  SIMP_TAC[tr_tensor_diagonal_host_sim_session_plans; RESTRICTION; tr_tensor_diagonal_host_seat; IN_INSERT;
           tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME = prove
 (`!s (A:diagonal_soup) rowc coord J i a p j.
     p IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP tr_tensor_diagonal_host_qh s
     ==> tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p (SOME j) =
         tr_tensor_diagonal_host_sim_session_ord s A rowc coord J
           (a (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_qh s) (p,j)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_sim_session_plans; RESTRICTION; tr_tensor_diagonal_host_seat;
    IN_INSERT; IN_IMAGE; IN_ELIM_THM; option_INJ; UNWIND_THM1; tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_PIN = prove
 (`!s x i p. p IN tr_tensor_diagonal_scale_pid s /\ i IN tr_tensor_diagonal_scale_pin s
             ==> tr_tensor_diagonal_host_header x i p IN tr_tensor_diagonal_scale_header s`,
  SIMP_TAC[tr_tensor_diagonal_host_header; tr_tensor_diagonal_scale_header; IN_CROSS; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN = prove
 (`!s (A:diagonal_soup) rowc key coord J a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\
     a IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A))
     ==> tr_tensor_diagonal_host_sim_session_ord s A rowc coord J a IN tr_tensor_diagonal_host_packet s`,
  ASM_SMT_TAC[IN_IMAGE; tr_tensor_diagonal_host_sim_padded; tr_tensor_diagonal_option_elim;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_BLANK_IN;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_ROW_IN; tr_tensor_diagonal_host_sim_session_ord;
      tr_tensor_diagonal_host_sim_session;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_PKT = prove
 (`!s (A:diagonal_soup) rowc key coord J h.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ h IN tr_tensor_diagonal_scale_header s
     ==> tr_tensor_diagonal_host_sim_session_ext s A coord J h IN tr_tensor_diagonal_host_packet s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_IN; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
    tr_tensor_diagonal_host_sim_session_ext; tr_tensor_diagonal_host_sim_session;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SEAT = prove
 (`!s k. k IN tr_tensor_diagonal_host_seat s <=>
         k = NONE \/ ?j. k = SOME j /\ j < 2 EXP tr_tensor_diagonal_host_qh s`,
  REWRITE_TAC[tr_tensor_diagonal_host_seat; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PERMITTED_PLANS = prove
 (`!s (A:diagonal_soup) rowc key coord J i a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A
     ==> tr_tensor_diagonal_host_permitted s (tr_tensor_diagonal_host_sim_session_input J) i
           (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[tr_tensor_diagonal_host_permitted;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_SEAT; tr_tensor_diagonal_host_tag;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_NONE; TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_PIN;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_SOME; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_PKT;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME; TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT; TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_NONE;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_IN = prove
 (`!s v. v IN tr_tensor_diagonal_host_plans s <=>
         EXTENSIONAL (tr_tensor_diagonal_scale_pid s) v /\
         (!p. p IN tr_tensor_diagonal_scale_pid s
              ==> EXTENSIONAL (tr_tensor_diagonal_host_seat s) (v p) /\
                  (!k. k IN tr_tensor_diagonal_host_seat s ==> v p k IN tr_tensor_diagonal_host_packet s))`,
  REWRITE_TAC[tr_tensor_diagonal_host_plans; tr_tensor_diagonal_host_plan; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PLANS_SURJ = prove
 (`!s (A:diagonal_soup) rowc key coord J i v.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s /\
     v IN tr_tensor_diagonal_host_plans s /\
     tr_tensor_diagonal_host_permitted s (tr_tensor_diagonal_host_sim_session_input J) i v
     ==> ?a. a IN tr_tensor_diagonal_host_sim_session_tape s A /\
             tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_IN] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_plans" (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_host_permitted] o
    check (fun th -> hsim_has "tr_tensor_diagonal_host_permitted" (concl th))) THEN
  SUBGOAL_THEN
   `!p j. p IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP tr_tensor_diagonal_host_qh s
          ==> ?b. b IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (A:diagonal_soup))) /\
                  tr_tensor_diagonal_host_sim_session_ord s A rowc coord J b = v p (SOME j)`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_NONE;
     TR_TENSOR_DIAGONAL_HOST_SIMULATE_SEAT;
     tr_tensor_diagonal_host_tag];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `u:(num->bool)->num->R option`)] THEN
  EXISTS_TAC `RESTRICTION {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)}
                (tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_qh s) (u:(num->bool)->num->R option))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN;
     TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT; RESTRICTION;
     TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT; TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `p:num->bool` THEN
  ASM_CASES_TAC `p IN tr_tensor_diagonal_scale_pid s` THENL
   [ALL_TAC;
    REWRITE_TAC[tr_tensor_diagonal_host_sim_session_plans; RESTRICTION] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `k:num option` THEN
  ASM_CASES_TAC `k IN tr_tensor_diagonal_host_seat s` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_session_plans; RESTRICTION] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]] THEN
  FIRST_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_SIMULATE_SEAT]) THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_NONE;
     TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_PIN;
     TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ALLOWED_SOME; tr_tensor_diagonal_host_tag];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME; TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT;
      RESTRICTION; TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT]]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_QUEUE_PLANS = prove
 (`!s (A:diagonal_soup) rowc coord J i a k.
     tr_tensor_diagonal_scale s /\ k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
     ==> tr_tensor_diagonal_host_queue s (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a) k =
         tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (a k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_qh s`] TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT) THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->bool` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_queue; TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT; tr_tensor_diagonal_host_ordinary;
               TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PLANS_INJECTIVE = prove
 (`!s (A:diagonal_soup) rowc key coord J i a b.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A /\ b IN tr_tensor_diagonal_host_sim_session_tape s A /\
     tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a =
     tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i b
     ==> a = b`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN; FUN_EQ_THM;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ORD_INJECTIVE;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_QUEUE_PLANS; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]);;

(* ------------------------------------------------------------------------- *)
(* Checking the count.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_CROSS_ITERATE = prove
 (`!op. monoidal op
        ==> !(s:A->bool) (t:B->bool) (g:A#B->V).
              FINITE s /\ FINITE t ==> iterate op (s CROSS t) g = iterate op s (\x. iterate op t (\y. g (x,y)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\x:A. (t:B->bool)`; `\x:A y:B. (g:A#B->V) (x,y)`]
    (MATCH_MP ITERATE_ITERATE_PRODUCT (ASSUME `monoidal (op:V->V->V)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT_ITERATE = prove
 (`!op. monoidal op
        ==> !s h (G:num->V).
              iterate op {j:num | j < 2 EXP (tr_tensor_diagonal_scale_L s + h)} G =
              iterate op (tr_tensor_diagonal_scale_pid s)
                (\p. iterate op {i:num | i < 2 EXP h} (\i. G (tr_tensor_diagonal_host_slot s h (p,i))))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `{i:num | i < 2 EXP h}`;
                 `\z:(num->bool)#num. (G:num->V) (tr_tensor_diagonal_host_slot s h z)`]
    (MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_CROSS_ITERATE (ASSUME `monoidal (op:V->V->V)`))) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PID_FINITE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC (MATCH_MP ITERATE_EQ_GENERAL (ASSUME `monoidal (op:V->V->V)`)) THEN
  EXISTS_TAC `tr_tensor_diagonal_host_slot s h` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SLOT; BIJ; INJ; SURJ]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_NONE_SOME = prove
 (`!x:A. ~(NONE = SOME x)`,
  MESON_TAC[option_DISTINCT]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_ITERATE = prove
 (`!op. monoidal op
        ==> !s (A:diagonal_soup) rowc coord J i a
              (f:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)->V).
              tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A /\
              f (tr_tensor_diagonal_host_sim_blank s) = neutral op
              ==> iterate op (tr_tensor_diagonal_scale_pid s)
                    (\p. iterate op (tr_tensor_diagonal_host_seat s)
                           (\k. f (tr_tensor_diagonal_host_packet_body
                                     (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k)))) =
                  op (iterate op {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)}
                        (\k. tr_tensor_diagonal_option_elim (neutral op)
                               (\r. f (tr_tensor_diagonal_host_sim_row s A rowc coord r)) (a k)))
                     (iterate op (tr_tensor_diagonal_scale_pid s)
                        (\p. f (tr_tensor_diagonal_host_sim_exterior s A coord
                                  (tr_tensor_diagonal_host_header (tr_tensor_diagonal_host_sim_session_input J) i p))))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. (f:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)->V)
          (tr_tensor_diagonal_host_packet_body (tr_tensor_diagonal_host_sim_session_ord s (A:diagonal_soup) rowc coord J b)) =
        tr_tensor_diagonal_option_elim (neutral op) (\r:R. f (tr_tensor_diagonal_host_sim_row s A rowc coord r)) b`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `b:R option` (cases "option")) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_session_ord; tr_tensor_diagonal_host_packet_body;
                    tr_tensor_diagonal_host_sim_padded; tr_tensor_diagonal_option_elim];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_qh s`;
                 `\k. tr_tensor_diagonal_option_elim (neutral op)
                        (\r:R. (f:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)->V)
                                 (tr_tensor_diagonal_host_sim_row s (A:diagonal_soup) rowc coord r)) ((a:num->R option) k)`]
    (MATCH_MP TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT_ITERATE (ASSUME `monoidal (op:V->V->V)`))) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM (MATCH_MP ITERATE_OP (ASSUME `monoidal (op:V->V->V)`)); TR_TENSOR_DIAGONAL_HOST_PID_FINITE] THEN
  MATCH_MP_TAC (MATCH_MP ITERATE_EQ (ASSUME `monoidal (op:V->V->V)`)) THEN
  X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_seat;
    MATCH_MP ITERATE_CLAUSES (ASSUME `monoidal (op:V->V->V)`); FINITE_IMAGE; FINITE_NUMSEG_LT;
    IN_IMAGE; TR_TENSOR_DIAGONAL_HOST_SIMULATE_NONE_SOME;
    MATCH_MP ITERATE_IMAGE (ASSUME `monoidal (op:V->V->V)`); option_INJ; o_DEF;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_NONE; tr_tensor_diagonal_host_sim_session_ext;
    tr_tensor_diagonal_host_packet_body] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [CONJUNCT1 (REWRITE_RULE[monoidal] th)]) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_packet_body; ITERATE_EQ;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PROD_PLANS = prove
 (`!s (A:diagonal_soup) rowc coord J i a f.
     tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A /\
     f (tr_tensor_diagonal_host_sim_blank s) = &1
     ==> iproduct (tr_tensor_diagonal_scale_pid s)
           (\p. iproduct (tr_tensor_diagonal_host_seat s)
                  (\k. f (tr_tensor_diagonal_host_packet_body
                            (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k)))) =
         tr_tensor_diagonal_miproduct
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)
           (\r. f (tr_tensor_diagonal_host_sim_row s A rowc coord r)) *
         iproduct (tr_tensor_diagonal_scale_pid s)
           (\p. f (tr_tensor_diagonal_host_sim_exterior s A coord
                     (tr_tensor_diagonal_host_header (tr_tensor_diagonal_host_sim_session_input J) i p)))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_ITERATE; MONOIDAL_INT_MUL; NEUTRAL_INT_MUL;
    iproduct; TR_TENSOR_DIAGONAL_RECUT_PROD_CONTENTS; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_CONTENTS = prove
 (`!(Ix:I->bool) (v:I->A option) g.
     FINITE Ix
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_recut_contents Ix v) g =
         isum Ix (\i. tr_tensor_diagonal_option_elim (&0) g (v i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ix:I->bool`; `v:I->A option`; `\(r:A) (c:1). (g:A->int) r`] TR_TENSOR_DIAGONAL_RECUT_TOTAL_CONTENTS) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_jobs_total; FUN_EQ_THM; ETA_AX]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SUM_PLANS = prove
 (`!s (A:diagonal_soup) rowc coord J i a f.
     tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A /\
     f (tr_tensor_diagonal_host_sim_blank s) = &0
     ==> isum (tr_tensor_diagonal_scale_pid s)
           (\p. isum (tr_tensor_diagonal_host_seat s)
                  (\k. f (tr_tensor_diagonal_host_packet_body
                            (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k)))) =
         tr_tensor_diagonal_misum
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)
           (\r. f (tr_tensor_diagonal_host_sim_row s A rowc coord r)) +
         isum (tr_tensor_diagonal_scale_pid s)
           (\p. f (tr_tensor_diagonal_host_sim_exterior s A coord
                     (tr_tensor_diagonal_host_header (tr_tensor_diagonal_host_sim_session_input J) i p)))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_ITERATE; MONOIDAL_INT_ADD; NEUTRAL_INT_ADD;
    isum; TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_CONTENTS; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_WEIGHTS_PLANS = prove
 (`!s (A:diagonal_soup) rowc coord J i a.
     tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A
     ==> tr_tensor_diagonal_host_weights s (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a) =
         tr_tensor_diagonal_soup_weights A
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_weights; tr_tensor_diagonal_host_weight] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PROD_PLANS; tr_tensor_diagonal_host_payload_wt;
    tr_tensor_diagonal_host_sim_blank; tr_tensor_diagonal_host_sim_unit;
    tr_tensor_diagonal_host_sim_row; tr_tensor_diagonal_host_sim_exterior; IPRODUCT_ONE;
    INT_MUL_RID; tr_tensor_diagonal_soup_weights; ETA_AX]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_SUPP = prove
 (`!s (A:diagonal_soup) a r.
     a IN tr_tensor_diagonal_host_sim_session_tape s A /\
     r IN tr_tensor_diagonal_msupp
            (tr_tensor_diagonal_recut_contents
               {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)
     ==> r IN tr_tensor_diagonal_soup_Row A`,
  REPEAT GEN_TAC THEN SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_EQ = prove
 (`!(m:A->num) f g. (!x. x IN tr_tensor_diagonal_msupp m ==> f x = g x)
                    ==> tr_tensor_diagonal_misum m f = tr_tensor_diagonal_misum m g`,
  ASM_SMT_TAC[tr_tensor_diagonal_misum; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_INPUT_IN = prove
 (`!s p (x:bool). p IN tr_tensor_diagonal_scale_pid s
                  ==> (p,x) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_soup_input_codec s)`,
  REWRITE_TAC[tr_tensor_diagonal_soup_input_codec; TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; tr_tensor_diagonal_codec_word;
              tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; IN_UNIV;
                tr_tensor_diagonal_scale_pid]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_BOX_PLANS = prove
 (`!s (A:diagonal_soup) rowc key coord J i a c.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A /\ c IN tr_tensor_diagonal_soup_Coord A
     ==> isum (tr_tensor_diagonal_scale_pid s)
           (\p. isum (tr_tensor_diagonal_host_seat s)
                  (\k. tr_tensor_diagonal_host_notes_amt s
                         (tr_tensor_diagonal_host_payload_notes
                            (tr_tensor_diagonal_host_packet_body
                               (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k)))
                         (tr_tensor_diagonal_host_sim_box s A coord c))) =
         tr_tensor_diagonal_soup_charges A
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a) c +
         isum (tr_tensor_diagonal_scale_pid s)
           (\p. tr_tensor_diagonal_soup_ext_charge A p (tr_tensor_diagonal_host_sim_session_input J p) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
                 `rowc:(R->bool)#(num->bool)#(R->num->bool)`; `coord:(C->bool)#(num->bool)#(C->num->bool)`;
                 `J:tr_tensor_diagonal_host_sim_session`; `i:num`; `a:num->R option`;
                 `\y. tr_tensor_diagonal_host_notes_amt s (tr_tensor_diagonal_host_payload_notes y)
                        (tr_tensor_diagonal_host_sim_box s (A:diagonal_soup) coord c)`]
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SUM_PLANS) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_BLANK_NOTES] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_charges] THEN BINOP_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_EQ THEN X_GEN_TAC `r:R` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_row] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_BOX THEN
    MAP_EVERY EXISTS_TAC [`rowc:(R->bool)#(num->bool)#(R->num->bool)`; `key:(K->bool)#(num->bool)#(K->num->bool)`;
      `tr_tensor_diagonal_soup_Row (A:diagonal_soup)`;
      `tr_tensor_diagonal_codec_src (rowc:(R->bool)#(num->bool)#(R->num->bool))`] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM;
      TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_SUPP];
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_exterior;
                tr_tensor_diagonal_host_header] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_BOX; TR_TENSOR_DIAGONAL_HOST_SIM_EXT_EM;
      TR_TENSOR_DIAGONAL_HOST_SIMULATE_INPUT_IN]]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_BOX_OUTSIDE = prove
 (`!s (A:diagonal_soup) rowc key coord J i a b.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A /\
     ~(?c. c IN tr_tensor_diagonal_soup_Coord A /\ b = tr_tensor_diagonal_host_sim_box s A coord c)
     ==> isum (tr_tensor_diagonal_scale_pid s)
           (\p. isum (tr_tensor_diagonal_host_seat s)
                  (\k. tr_tensor_diagonal_host_notes_amt s
                         (tr_tensor_diagonal_host_payload_notes
                            (tr_tensor_diagonal_host_packet_body
                               (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k))) b)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
                 `rowc:(R->bool)#(num->bool)#(R->num->bool)`; `coord:(C->bool)#(num->bool)#(C->num->bool)`;
                 `J:tr_tensor_diagonal_host_sim_session`; `i:num`; `a:num->R option`;
                 `\y. tr_tensor_diagonal_host_notes_amt s (tr_tensor_diagonal_host_payload_notes y) b`]
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SUM_PLANS) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_BLANK_NOTES] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(INT_ARITH `(x:int) = &0 /\ (y:int) = &0 ==> x + y = &0`) THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `tr_tensor_diagonal_misum
        (tr_tensor_diagonal_recut_contents
           {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} (a:num->R option))
        (\r. &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_MISUM_EQ THEN X_GEN_TAC `r:R` THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_row] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_OUTSIDE; TR_TENSOR_DIAGONAL_HOST_SIM_ROW_EM;
        TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_SUPP];
      REWRITE_TAC[tr_tensor_diagonal_misum; INT_MUL_RZERO; ISUM_0]];
    MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_sim_exterior;
                tr_tensor_diagonal_host_header] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_NOTES_OUTSIDE; TR_TENSOR_DIAGONAL_HOST_SIM_EXT_EM;
      TR_TENSOR_DIAGONAL_HOST_SIMULATE_INPUT_IN]]);;

let tr_tensor_diagonal_host_sim_session_tally = new_definition
 `tr_tensor_diagonal_host_sim_session_tally s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) J i
      (a:num->R option) j =
    isum (tr_tensor_diagonal_scale_pid s)
      (\p. isum (tr_tensor_diagonal_host_seat s)
             (\k. tr_tensor_diagonal_host_payload_special
                    (tr_tensor_diagonal_host_packet_body
                       (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a p k)) j))`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_BASE_PID = prove
 (`!s. tr_tensor_diagonal_host_sim_base s IN tr_tensor_diagonal_scale_pid s`,
  REWRITE_TAC[tr_tensor_diagonal_host_sim_base; tr_tensor_diagonal_scale_pid; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_TALLY_EQ = prove
 (`!s (A:diagonal_soup) rowc coord J i a j.
     tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A /\ j < 3
     ==> tr_tensor_diagonal_host_sim_session_tally s A rowc coord J i a j =
         tr_tensor_diagonal_misum
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)
           (\r. tr_tensor_diagonal_host_sim_three tr_tensor_diagonal_host_one_amt
                  (tr_tensor_diagonal_host_sim_exponent A r) j) +
         tr_tensor_diagonal_host_sim_three (tr_tensor_diagonal_host_sim_cap A) (tr_tensor_diagonal_host_sim_pin i) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_session_tally] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:diagonal_soup`;
                 `rowc:(R->bool)#(num->bool)#(R->num->bool)`; `coord:(C->bool)#(num->bool)#(C->num->bool)`;
                 `J:tr_tensor_diagonal_host_sim_session`; `i:num`; `a:num->R option`;
                 `\y:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int). tr_tensor_diagonal_host_payload_special y j`]
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SUM_PLANS) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_payload_special; tr_tensor_diagonal_host_sim_blank;
    RESTRICTION; IN_ELIM_THM; tr_tensor_diagonal_host_zero_amt; tr_tensor_diagonal_host_sim_row;
    tr_tensor_diagonal_host_sim_exterior; tr_tensor_diagonal_host_header; COND_RATOR; ISUM_DELTA;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_BASE_PID]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_FINITE = prove
 (`!(Ix:I->bool) (v:I->A option).
     FINITE Ix ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_contents Ix v))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\i. tr_tensor_diagonal_option_get ((v:I->A option) i)) Ix` THEN
  ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS;
    TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_ISUM_NUM = prove
 (`!(f:A->num) s. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; ISUM_CLAUSES; NSUM_CLAUSES]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_FORALL_LT_3 = prove
 (`!P. (!j. j < 3 ==> P j) <=> P 0 /\ P 1 /\ P 2`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `j < 3 <=> j = 0 \/ j = 1 \/ j = 2`] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_TALLY_SPEC = prove
 (`!s (A:diagonal_soup) rowc coord J i a.
     tr_tensor_diagonal_scale s /\ a IN tr_tensor_diagonal_host_sim_session_tape s A
     ==> ((!j. j < 3 ==> tr_tensor_diagonal_host_sim_session_tally s A rowc coord J i a j <= &0) <=>
          tr_tensor_diagonal_mcard
            (tr_tensor_diagonal_recut_contents
               {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)
          <= tr_tensor_diagonal_soup_cap A /\
          tr_tensor_diagonal_soup_exponent A
            (tr_tensor_diagonal_recut_contents
               {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a) = --(&i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_FORALL_LT_3;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_TALLY_EQ; ARITH] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_contents
                  {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} (a:num->R option)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_FINITE THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ABBREV_TAC `m = tr_tensor_diagonal_recut_contents
                    {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} (a:num->R option)` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_three; RESTRICTION; IN_ELIM_THM; ARITH; tr_tensor_diagonal_host_sim_opposite;
              tr_tensor_diagonal_host_one_amt; tr_tensor_diagonal_host_sim_exponent; tr_tensor_diagonal_host_sim_cap;
              tr_tensor_diagonal_host_sim_pin] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_exponent; tr_tensor_diagonal_misum; tr_tensor_diagonal_mcard] THEN
  ASM_SIMP_TAC[INT_MUL_RID; INT_MUL_RNEG; ISUM_NEG; TR_TENSOR_DIAGONAL_HOST_SIMULATE_ISUM_NUM] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_diagonal_host_sim_session_pinned = new_definition
 `tr_tensor_diagonal_host_sim_session_pinned s (A:diagonal_soup) J i (m:R->num) <=>
    tr_tensor_diagonal_soup_valid s A (tr_tensor_diagonal_host_sim_session_input J) m /\
    tr_tensor_diagonal_soup_exponent A m = --(&i)`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_BOX_DOM = prove
 (`!s (A:diagonal_soup) coord c.
     tr_tensor_diagonal_host_sim_box s A coord c IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_box_codec s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_sim_box; tr_tensor_diagonal_host_box_codec; tr_tensor_diagonal_host_label_codec;
              TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_bool;
              TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_CROSS; IN_UNIV; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ADMISSIBLE_PLANS = prove
 (`!s (A:diagonal_soup) rowc key coord J i a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A
     ==> (tr_tensor_diagonal_host_admissible s (tr_tensor_diagonal_host_sim_session_input J) i
            (tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a) <=>
          (!j k. j <= k /\ k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
                 ==> tr_tensor_diagonal_host_packet_le s
                       (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (a j))
                       (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (a k))) /\
          tr_tensor_diagonal_host_sim_session_pinned s A J i
            (tr_tensor_diagonal_recut_contents
               {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_admissible;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PERMITTED_PLANS;
    GSYM tr_tensor_diagonal_host_sim_session_tally; TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_TALLY_SPEC;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_QUEUE_PLANS; ARITH_RULE `j <= k /\ k < n ==> j < n`] THEN
  SUBGOAL_THEN
   `(!b. b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_box_codec s)
         ==> isum (tr_tensor_diagonal_scale_pid s)
               (\p. isum (tr_tensor_diagonal_host_seat s)
                      (\k. tr_tensor_diagonal_host_notes_amt s
                             (tr_tensor_diagonal_host_payload_notes
                                (tr_tensor_diagonal_host_packet_body
                                   (tr_tensor_diagonal_host_sim_session_plans s (A:diagonal_soup) rowc coord J i (a:num->R option) p k))) b))
             <= (if FST b then &1 else &0)) <=>
    (!c:C. c IN tr_tensor_diagonal_soup_Coord A
         ==> tr_tensor_diagonal_soup_charges A
               (tr_tensor_diagonal_recut_contents
                  {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a) c +
             isum (tr_tensor_diagonal_scale_pid s)
               (\p. tr_tensor_diagonal_soup_ext_charge A p (tr_tensor_diagonal_host_sim_session_input J p) c)
             <= (if tr_tensor_diagonal_soup_threshold A c then &1 else &0))`
  SUBST1_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `tr_tensor_diagonal_host_sim_box s (A:diagonal_soup) coord c`) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_BOX_DOM;
        TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_BOX_PLANS; tr_tensor_diagonal_host_sim_box];
      X_GEN_TAC `b:bool#(num->bool)` THEN DISCH_TAC THEN
      ASM_CASES_TAC `?c. c IN tr_tensor_diagonal_soup_Coord A /\
                         b = tr_tensor_diagonal_host_sim_box s (A:diagonal_soup) coord c` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_BOX_PLANS;
          tr_tensor_diagonal_host_sim_box];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_BOX_OUTSIDE]]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session_pinned; tr_tensor_diagonal_soup_valid] THEN
  SUBGOAL_THEN `--(&(tr_tensor_diagonal_scale_D s)) <= --(&i):int /\ --(&i):int <= &0`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_LE_NEG2; INT_NEG_LE0; INT_OF_NUM_LE; INT_POS] THEN
    UNDISCH_TAC `i IN tr_tensor_diagonal_scale_pin s` THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_pin; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_FINITE;
    FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_HOST_SIMULATE_CONTENTS_SUPP]);;

(* ------------------------------------------------------------------------- *)
(* Matching counts.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sim_session_good = new_definition
 `tr_tensor_diagonal_host_sim_session_good s (A:diagonal_soup)
      (rowc:(R->bool)#(num->bool)#(R->num->bool)) (coord:(C->bool)#(num->bool)#(C->num->bool)) J i =
    {a | a IN tr_tensor_diagonal_host_sim_session_tape s A /\
         (!j k. j <= k /\ k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
                ==> tr_tensor_diagonal_host_packet_le s
                      (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (a j))
                      (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (a k))) /\
         tr_tensor_diagonal_host_sim_session_pinned s A J i
           (tr_tensor_diagonal_recut_contents
              {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a)}`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_FINITE = prove
 (`!s (A:diagonal_soup).
     tr_tensor_diagonal_soup A ==> FINITE (tr_tensor_diagonal_host_sim_session_tape s A)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_sim_session_tape; FINITE_CARTESIAN_PRODUCT] THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SMT_TAC[FINITE_INSERT; FINITE_IMAGE; tr_tensor_diagonal_soup]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_TYPE = prove
 (`!s (A:diagonal_soup) rowc key coord J i a.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s /\
     a IN tr_tensor_diagonal_host_sim_session_tape s A
     ==> tr_tensor_diagonal_host_sim_session_plans s A rowc coord J i a IN tr_tensor_diagonal_host_plans s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_IN] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_sim_session_plans; TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT]; ALL_TAC] THEN
  X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_session_plans; RESTRICTION;
                    TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_RESTRICT];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_SEAT; TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_NONE;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_EXT_PKT; TR_TENSOR_DIAGONAL_HOST_SIMULATE_HEADER_PIN;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_SOME; TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN;
    TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN; TR_TENSOR_DIAGONAL_HOST_SIMULATE_SLOT]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SCORE_EQ = prove
 (`!s (A:diagonal_soup) rowc key coord J i.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s
     ==> tr_tensor_diagonal_host_score s (tr_tensor_diagonal_host_sim_session_input J) i =
         isum (tr_tensor_diagonal_host_sim_session_good s A rowc coord J i)
           (\a. tr_tensor_diagonal_soup_weights A
                  (tr_tensor_diagonal_recut_contents
                     {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_score] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TRANSPORT THEN
  EXISTS_TAC `tr_tensor_diagonal_host_sim_session_plans s (A:diagonal_soup) rowc coord J i` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session_good; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_FINITE];
    MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PLAN_CODEC];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_PLANS_TYPE;
      TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ADMISSIBLE_PLANS];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PLANS_INJECTIVE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_WEIGHTS_PLANS];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_PLANS_SURJ; tr_tensor_diagonal_host_admissible;
      TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ADMISSIBLE_PLANS]]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORDER = prove
 (`!s (A:diagonal_soup) rowc key coord J.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J
     ==> ?le. tr_tensor_diagonal_linear_order le /\
              !(v:num->R option) n.
                (!k. k < n ==> v k IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)))
                ==> ((!j k. j <= k /\ k < n
                            ==> tr_tensor_diagonal_host_packet_le s
                                  (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (v j))
                                  (tr_tensor_diagonal_host_sim_session_ord s A rowc coord J (v k))) <=>
                     (!j k. j < n /\ k < n /\ j <= k ==> le (v j) (v k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = \x:R option. tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s)
                     (tr_tensor_diagonal_host_sim_session_ord s (A:diagonal_soup) rowc coord J x)` THEN
  MP_TAC(ISPEC `e:R option->num` TR_TENSOR_DIAGONAL_HOST_SIMULATE_REFINE_ORDER) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `le:R option->R option->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (A:diagonal_soup))) /\
          y IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row A)) /\ (e:R option->num) x = e y
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_ORD_INJECTIVE;
      TR_TENSOR_DIAGONAL_HOST_PACKET_LE_ORDER; TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK;
        TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_MONO_LE THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK; TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_LE_REFINE; TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK;
      TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORD_IN]]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SCORE_PIN_COUNTS = prove
 (`!s (A:diagonal_soup) rowc key coord J i.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J /\ i IN tr_tensor_diagonal_scale_pin s
     ==> tr_tensor_diagonal_host_score s (tr_tensor_diagonal_host_sim_session_input J) i =
         tr_tensor_diagonal_soup_pin_counts s A (tr_tensor_diagonal_host_sim_session_input J) i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_SIMULATE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `le:R option->R option->bool` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SCORE_EQ;
    tr_tensor_diagonal_soup_pin_counts] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TRANSPORT THEN
  EXISTS_TAC `\a:num->R option. tr_tensor_diagonal_recut_contents
                 {k:num | k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)} a` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_sim_session_good; tr_tensor_diagonal_soup_config; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_FINITE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOUP_CONFIG_FINITE; tr_tensor_diagonal_soup_config];
    SIMP_TAC[tr_tensor_diagonal_host_sim_session_pinned];
    MAP_EVERY X_GEN_TAC [`a:num->R option`; `b:num->R option`] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN]) THEN
    MAP_EVERY (fun t ->
      SUBGOAL_THEN (subst [t,`w:num->R option`]
        `!j k. j < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s) /\
               k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s) /\ j <= k
               ==> (le:R option->R option->bool) ((w:num->R option) j) (w k)`) ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC]) [`a:num->R option`; `b:num->R option`] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    ASM_CASES_TAC `k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)` THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_CONTENTS_INJ];
      RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
                                  IN_ELIM_THM]) THEN ASM_SIMP_TAC[]];
    SIMP_TAC[tr_tensor_diagonal_host_sim_session_pinned];
    X_GEN_TAC `m:R->num` THEN
    ASM_CASES_TAC `tr_tensor_diagonal_soup_exponent (A:diagonal_soup) (m:R->num) = --(&i)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_soup_valid] o
      check (fun th -> hsim_has "tr_tensor_diagonal_soup_valid" (concl th))) THEN
    MP_TAC(ISPECL [`le:R option->R option->bool`;
                   `2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)`; `m:R->num`]
      TR_TENSOR_DIAGONAL_RECUT_EXISTS_CONTENTS_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_host_sim;
        tr_tensor_diagonal_soup_small_b; tr_tensor_diagonal_scale_N; TR_TENSOR_DIAGONAL_HOST_POW_QH;
        EXP_ADD];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->R option` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:num->R option` THEN ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim_session_pinned;
                                                      tr_tensor_diagonal_soup_valid] THEN
    SUBGOAL_THEN `!k. k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
                      ==> (v:num->R option) k IN (NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (A:diagonal_soup)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      DISJ_CASES_THEN STRIP_ASSUME_TAC (ISPEC `(v:num->R option) k` (cases "option")) THEN
      ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ; UNWIND_THM1] THEN
      UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (A:diagonal_soup)) (m:R->num)` THEN
      REWRITE_TAC[tr_tensor_diagonal_multiset; SUBSET] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> hsim_has "tr_tensor_diagonal_recut_contents" (concl th))) THEN
      SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIMULATE_TAPE_IN]]);;

let TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_DIAGONAL = prove
 (`!s (A:diagonal_soup) rowc key coord J.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_soup A /\ tr_tensor_diagonal_host_sim s A rowc key coord /\
     tr_tensor_diagonal_host_sim_session s A rowc coord J
     ==> tr_tensor_diagonal_host_val s (tr_tensor_diagonal_host_verifier s) (tr_tensor_diagonal_host_sim_session_input J) =
         &1 + tr_tensor_diagonal_soup_val s A (tr_tensor_diagonal_host_sim_session_input J)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VAL_EQ_ONE_ADD; TR_TENSOR_DIAGONAL_HOST_VERIFIER_COUNT;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_SCORE_PIN_COUNTS]);;

(* ------------------------------------------------------------------------- *)
(* The host diagonal.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_ASSEMBLY_STEP = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> ?Fh. tr_tensor_diagonal_host_fast s Fh /\
                !S:(num,num,num)tr_tensor_diagonal_soup.
                  tr_tensor_diagonal_soup S /\
                  tr_tensor_diagonal_soup_small_b s S /\
                  tr_tensor_diagonal_soup_fast_b s S
                  ==> ?x. x IN tr_tensor_diagonal_scale_input s /\
                          tr_tensor_diagonal_host_val s Fh x =
                          &1 + tr_tensor_diagonal_soup_val s S x`,
  X_GEN_TAC `s:tr_tensor_diagonal_scale` THEN DISCH_TAC THEN
  EXISTS_TAC `tr_tensor_diagonal_host_verifier s` THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFIER_FAST] THEN
  X_GEN_TAC `S:(num,num,num)tr_tensor_diagonal_soup` THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_fast_b; tr_tensor_diagonal_soup_fast] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rowc:(num->bool)#(num->bool)#(num->num->bool)`
      (X_CHOOSE_THEN `key:(num->bool)#(num->bool)#(num->num->bool)`
        (X_CHOOSE_THEN `coord:(num->bool)#(num->bool)#(num->num->bool)` ASSUME_TAC))))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_sim s (S:(num,num,num)tr_tensor_diagonal_soup) rowc key coord` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_host_sim; tr_tensor_diagonal_host_arity_gate; tr_tensor_diagonal_host_arity];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SIM_EXISTS_SESSION; tr_tensor_diagonal_host_sim_session;
    TR_TENSOR_DIAGONAL_HOST_SIM_SESSION_DIAGONAL]);;
