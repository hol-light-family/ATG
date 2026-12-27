(* ------------------------------------------------------------------------- *)
(* Packets and plans: the universal signed count of the diagonalizing host.  *)
(* A packet is a payload (label, weight in -1..1, three special amounts, an  *)
(* array of charge notes) with a script; a plan is the block of ordinary     *)
(* packets of one site plus one exterior packet. Admissible plan families    *)
(* are permitted (all requests of all packets honoured by the input bits),   *)
(* sorted, and satisfy the box and special totals; all checks except the     *)
(* sorting amount to one cargo check                                         *)
(* (TR_TENSOR_DIAGONAL_HOST_ADMISSIBLE_IFF) on blocks of letters computed    *)
(* cheaply by the sites (TR_TENSOR_DIAGONAL_HOST_EASY_LETTERS).              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_host_cargo.ml,         *)
(* Tensor/tr_tensor_diagonal_host_network.ml,                                *)
(* Tensor/tr_tensor_diagonal_dsl.ml and                                      *)
(* Tensor/tr_tensor_diagonal_dsl_lift.ml):                                   *)
(* - Codecs are the triples of Tensor/tr_tensor_diagonal_dsl.ml. The weights *)
(*   are the integer set tr_tensor_diagonal_host_Weight, that is             *)
(*   tr_tensor_diagonal_signed 0 (capital W: tr_tensor_diagonal_host_weight  *)
(*   is the weight of a plan). The arrays of notes are functions on          *)
(*   numbers; a payload is a tuple (label, wt, special, notes) of type       *)
(*   (num->bool)#int#(num->int)#(num->(bool#(num->bool))#int) and a packet   *)
(*   a pair (body, script) with script:num->num->bool, with the accessor     *)
(*   constants tr_tensor_diagonal_host_payload_label, _payload_wt,           *)
(*   _payload_special, _payload_notes, tr_tensor_diagonal_host_packet_body   *)
(*   and _packet_script; the codecs are the product codecs. The payloads,    *)
(*   data, packets, plans, plan families, seats, posts, all posts and        *)
(*   requests are the sets tr_tensor_diagonal_host_payload s, _data,         *)
(*   _packet, _plan, _plans, _seat, _posts, _all_posts and _reqs (codec      *)
(*   domains and cartesian products of EXTENSIONAL functions).               *)
(* - tr_tensor_diagonal_host_seat s is a set of num option values; plans     *)
(*   are functions from num option to packets; families of plans are         *)
(*   functions on the pids. Sums and products over index sets, seats and     *)
(*   pids are isum/iproduct over the carriers; the sum over the admissible   *)
(*   families (tr_tensor_diagonal_host_score) is isum over the admissible    *)
(*   members of tr_tensor_diagonal_host_plans s.                             *)
(* - The linear order on packets is the relation                             *)
(*   tr_tensor_diagonal_host_packet_le s: the order of the values of         *)
(*   tr_tensor_diagonal_codec_enc_nat, with ties broken by a fixed           *)
(*   well-order of the HOL type, so that it is a linear order on the whole   *)
(*   type (TR_TENSOR_DIAGONAL_HOST_PACKET_LE_ORDER); on packets it is the    *)
(*   order of these values (TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK), as for  *)
(*   letters in Tensor/tr_tensor_diagonal_host_cargo.ml. That the queue of a *)
(*   family is monotone is written out on the positions below                *)
(*   2 EXP (L + qh).                                                         *)
(* - tr_tensor_diagonal_host_request is                                      *)
(*   tr_tensor_diagonal_joint_pairs_request of                               *)
(*   Tensor/tr_tensor_diagonal_dsl_lift.ml RESTRICTION-ed to the numbers     *)
(*   below L, so that it is a pid (TR_TENSOR_DIAGONAL_HOST_REQUEST_PID; the  *)
(*   request of that file is F off the image of the bits);                   *)
(*   tr_tensor_diagonal_host_allowed quantifies over i below                 *)
(*   tr_tensor_diagonal_host_requests s.                                     *)
(* - tr_tensor_diagonal_host_allot is a chosen injection of                  *)
(*   tr_tensor_diagonal_host_all_posts s into the positions below            *)
(*   2 EXP tr_tensor_diagonal_host_ch s (TR_TENSOR_DIAGONAL_HOST_ALLOT);     *)
(*   tr_tensor_diagonal_host_letters uses the Hilbert choice of the          *)
(*   preimage and is RESTRICTION-ed to the positions, so that it is a cargo  *)
(*   block.                                                                  *)
(* - The validity of the scale is a hypothesis tr_tensor_diagonal_scale s    *)
(*   where sizes matter. Admissibility, permission and balances quantify     *)
(*   over pids, seats, box addresses (codec domain) and j < 3. Situation     *)
(*   carriers U are explicit in the statements on                            *)
(*   tr_tensor_diagonal_codec_easy and tr_tensor_diagonal_digits             *)
(*   (TR_TENSOR_DIAGONAL_HOST_EASY_..., _DIGITS_WEIGHT); the typing of the   *)
(*   decoded values on U is a hypothesis where it is needed.                 *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 110 of 111 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_lift.ml";;
needs "Tensor/tr_tensor_diagonal_host_cargo.ml";;
needs "Tensor/tr_tensor_diagonal_host_codec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Payloads, data, scripts, packets.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_Weight = new_definition
 `tr_tensor_diagonal_host_Weight = tr_tensor_diagonal_signed 0`;;

let TR_TENSOR_DIAGONAL_HOST_WT_ABS = prove
 (`!u. u IN tr_tensor_diagonal_host_Weight ==> abs u <= &1`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_Weight; tr_tensor_diagonal_signed; IN_ELIM_THM; INT_POW]);;

let tr_tensor_diagonal_host_arity = new_definition
 `tr_tensor_diagonal_host_arity s = tr_tensor_diagonal_scale_B s (10 EXP 600)`;;

let tr_tensor_diagonal_host_notes_codec = new_definition
 `tr_tensor_diagonal_host_notes_codec s =
    tr_tensor_diagonal_codec_pi {j:num | j < tr_tensor_diagonal_host_arity s}
      (\j. tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_box_codec s) (tr_tensor_diagonal_host_amt_codec s))`;;

let tr_tensor_diagonal_host_notes = new_definition
 `tr_tensor_diagonal_host_notes s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_notes_codec s)`;;

let tr_tensor_diagonal_host_payload_label = new_definition
 `tr_tensor_diagonal_host_payload_label
     (u:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)) = FST u`;;

let tr_tensor_diagonal_host_payload_wt = new_definition
 `tr_tensor_diagonal_host_payload_wt
     (u:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)) = FST (SND u)`;;

let tr_tensor_diagonal_host_payload_special = new_definition
 `tr_tensor_diagonal_host_payload_special
     (u:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)) = FST (SND (SND u))`;;

let tr_tensor_diagonal_host_payload_notes = new_definition
 `tr_tensor_diagonal_host_payload_notes
     (u:(num->bool)#int#(num->int)#(num->(bool#(num->bool))#int)) = SND (SND (SND u))`;;

let tr_tensor_diagonal_host_payload_codec = new_definition
 `tr_tensor_diagonal_host_payload_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_label_codec s)
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_signed 0)
        (tr_tensor_diagonal_codec_prod
           (tr_tensor_diagonal_codec_pi {j:num | j < 3} (\j. tr_tensor_diagonal_host_amt_codec s))
           (tr_tensor_diagonal_host_notes_codec s)))`;;

let tr_tensor_diagonal_host_payload = new_definition
 `tr_tensor_diagonal_host_payload s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_payload_codec s)`;;

let tr_tensor_diagonal_host_data_codec = new_definition
 `tr_tensor_diagonal_host_data_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_scale_header_codec s))
      (tr_tensor_diagonal_host_payload_codec s)`;;

let tr_tensor_diagonal_host_data = new_definition
 `tr_tensor_diagonal_host_data s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_data_codec s)`;;

let tr_tensor_diagonal_host_test_budget = new_definition
 `tr_tensor_diagonal_host_test_budget s = tr_tensor_diagonal_scale_B s (10 EXP 700)`;;

let tr_tensor_diagonal_host_arity_gate = new_definition
 `tr_tensor_diagonal_host_arity_gate s = tr_tensor_diagonal_scale_B s 30000`;;

let tr_tensor_diagonal_host_script = new_definition
 `tr_tensor_diagonal_host_script s =
    tr_tensor_diagonal_joint_pairs_script (tr_tensor_diagonal_host_test_budget s)
      (tr_tensor_diagonal_host_arity_gate s)`;;

let tr_tensor_diagonal_host_script_codec = new_definition
 `tr_tensor_diagonal_host_script_codec s =
    tr_tensor_diagonal_joint_pairs_script_codec (tr_tensor_diagonal_host_test_budget s)
      (tr_tensor_diagonal_host_arity_gate s)`;;

let tr_tensor_diagonal_host_packet_body = new_definition
 `tr_tensor_diagonal_host_packet_body
     (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) = FST u`;;

let tr_tensor_diagonal_host_packet_script = new_definition
 `tr_tensor_diagonal_host_packet_script
     (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) = SND u`;;

let tr_tensor_diagonal_host_packet_codec = new_definition
 `tr_tensor_diagonal_host_packet_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_payload_codec s) (tr_tensor_diagonal_host_script_codec s)`;;

let tr_tensor_diagonal_host_packet = new_definition
 `tr_tensor_diagonal_host_packet s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_packet_codec s)`;;

(* Validity and domains of the codecs.                                       *)

let TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_notes_codec s) /\
       tr_tensor_diagonal_host_notes s =
       cartesian_product {j:num | j < tr_tensor_diagonal_host_arity s}
         (\j. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_box_codec s) CROSS
              tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s)) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_payload_codec s) /\
       tr_tensor_diagonal_host_payload s =
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_label_codec s) CROSS
       (tr_tensor_diagonal_host_Weight CROSS
        (cartesian_product {j:num | j < 3} (\j. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s))
         CROSS tr_tensor_diagonal_host_notes s)) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_data_codec s) /\
       tr_tensor_diagonal_host_data s =
       (NONE INSERT IMAGE SOME (tr_tensor_diagonal_scale_header s)) CROSS tr_tensor_diagonal_host_payload s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_script_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_script_codec s) = tr_tensor_diagonal_host_script s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_packet_codec s) /\
       tr_tensor_diagonal_host_packet s =
       tr_tensor_diagonal_host_payload s CROSS tr_tensor_diagonal_host_script s`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_host_label_codec s)` ASSUME_TAC THENL
   [SIMP_TAC[tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_host_notes_codec s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_notes_codec; TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT;
     TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK;
       tr_tensor_diagonal_host_box_codec; TR_TENSOR_DIAGONAL_CODEC_BOOL];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_host_payload_codec s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_payload_codec; TR_TENSOR_DIAGONAL_CODEC_PROD;
     TR_TENSOR_DIAGONAL_CODEC_SIGNED; TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT;
     TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_host_script_codec s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_script_codec; tr_tensor_diagonal_joint_pairs_script_codec;
     TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_CODEC_WORD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_notes; tr_tensor_diagonal_host_notes_codec;
                tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_dom];
    REWRITE_TAC[tr_tensor_diagonal_host_payload; tr_tensor_diagonal_host_payload_codec;
                tr_tensor_diagonal_host_notes; tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_prod;
                tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_codec_signed; tr_tensor_diagonal_host_Weight];
    REWRITE_TAC[tr_tensor_diagonal_host_data_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS];
    ASM_SMT_TAC[tr_tensor_diagonal_host_data; tr_tensor_diagonal_host_data_codec;
      tr_tensor_diagonal_host_payload;
      tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_option; tr_tensor_diagonal_codec_dom;
      TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS];
    REWRITE_TAC[tr_tensor_diagonal_host_script_codec; tr_tensor_diagonal_host_script;
                tr_tensor_diagonal_joint_pairs_script_codec; tr_tensor_diagonal_joint_pairs_script;
                tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_word; tr_tensor_diagonal_codec_dom];
    ASM_SMT_TAC[tr_tensor_diagonal_host_packet_codec; TR_TENSOR_DIAGONAL_CODEC_PROD];
    ASM_SIMP_TAC[tr_tensor_diagonal_host_packet; tr_tensor_diagonal_host_packet_codec;
      tr_tensor_diagonal_host_payload; tr_tensor_diagonal_host_script;
      tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_dom;
      tr_tensor_diagonal_host_script_codec; tr_tensor_diagonal_joint_pairs_script_codec;
      tr_tensor_diagonal_joint_pairs_script; tr_tensor_diagonal_codec_pi;
      tr_tensor_diagonal_codec_word]]);;

let TR_TENSOR_DIAGONAL_HOST_PACKET_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_host_packet s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_packet; TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS]);;

(* The order of packets.                                                     *)

let tr_tensor_diagonal_host_packet_tiebreak = new_definition
 `tr_tensor_diagonal_host_packet_tiebreak =
    @w:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)->
       ((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)->bool.
       woset w /\ fld w = UNIV`;;

let tr_tensor_diagonal_host_packet_le = new_definition
 `tr_tensor_diagonal_host_packet_le s
     (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) u' <=>
    tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u <
    tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u' \/
    (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u =
     tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u' /\
     tr_tensor_diagonal_host_packet_tiebreak u u')`;;

let TR_TENSOR_DIAGONAL_HOST_PKT_TIEBREAK = prove
 (`(!u. tr_tensor_diagonal_host_packet_tiebreak u u) /\
   (!u u' u''. tr_tensor_diagonal_host_packet_tiebreak u u' /\ tr_tensor_diagonal_host_packet_tiebreak u' u''
               ==> tr_tensor_diagonal_host_packet_tiebreak u u'') /\
   (!u u'. tr_tensor_diagonal_host_packet_tiebreak u u' /\ tr_tensor_diagonal_host_packet_tiebreak u' u ==> u = u') /\
   (!u u'. tr_tensor_diagonal_host_packet_tiebreak u u' \/ tr_tensor_diagonal_host_packet_tiebreak u' u)`,
  MP_TAC(ISPEC `(:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool))` WO) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_packet_tiebreak; woset]);;

let TR_TENSOR_DIAGONAL_HOST_PACKET_LE_ORDER = prove
 (`!s. (!u u'. tr_tensor_diagonal_host_packet_le s u u' \/ tr_tensor_diagonal_host_packet_le s u' u) /\
       (!u u' u''. tr_tensor_diagonal_host_packet_le s u u' /\ tr_tensor_diagonal_host_packet_le s u' u''
                   ==> tr_tensor_diagonal_host_packet_le s u u'') /\
       (!u u'. tr_tensor_diagonal_host_packet_le s u u' /\ tr_tensor_diagonal_host_packet_le s u' u ==> u = u')`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_packet_le] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_TIEBREAK]);;

let TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK = prove
 (`!s u u'.
     u IN tr_tensor_diagonal_host_packet s /\ u' IN tr_tensor_diagonal_host_packet s
     ==> (tr_tensor_diagonal_host_packet_le s u u' <=>
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u <=
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) u')`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_packet_le; TR_TENSOR_DIAGONAL_HOST_PKT_TIEBREAK;
    TR_TENSOR_DIAGONAL_CODEC_ENC_NAT;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; tr_tensor_diagonal_host_packet]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_box_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_label_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_amt_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_box_codec s)
                                   (tr_tensor_diagonal_host_amt_codec s)) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_signed 0) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_pi {j:num | j < 3} (\j. tr_tensor_diagonal_host_amt_codec s)) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_word {j:num | j < tr_tensor_diagonal_host_arity_gate s}) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_scale_header_codec s))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_box_codec; tr_tensor_diagonal_host_label_codec;
    TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_WORD;
    FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK; TR_TENSOR_DIAGONAL_CODEC_SIGNED;
    TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS;
    TR_TENSOR_DIAGONAL_CODEC_PI]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_FAST_NOTES = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_notes_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 613))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_host_arity s *
              ((tr_tensor_diagonal_scale_B s (10 EXP 611) + tr_tensor_diagonal_scale_B s (10 EXP 612) + 1) + 1)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_host_notes_codec; TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN;
      TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD;
      TR_TENSOR_DIAGONAL_HOST_FAST_BOX; TR_TENSOR_DIAGONAL_HOST_FAST_AMT];
    REWRITE_TAC[tr_tensor_diagonal_host_arity] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_PAYLOAD = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_payload_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 615))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_host_span s +
              ((7 * 0 + 37) +
               (3 * (tr_tensor_diagonal_scale_B s (10 EXP 612) + 1) +
                tr_tensor_diagonal_scale_B s (10 EXP 613) + 1) + 1) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_payload_codec] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_FAST_LABEL; TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_CODEC_PROD;
       TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_SIGNED; TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS;
      TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS;
      TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_HOST_PKT_FAST_NOTES;
      TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN; TR_TENSOR_DIAGONAL_HOST_FAST_AMT];
    REWRITE_TAC[tr_tensor_diagonal_host_span] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_FAST_SCRIPT = prove
 (`!s w. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_script_codec s) w
           (tr_tensor_diagonal_host_test_budget s * (tr_tensor_diagonal_host_arity_gate s + 1))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_script_codec; tr_tensor_diagonal_joint_pairs_script_codec;
    TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN; TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT;
    TR_TENSOR_DIAGONAL_HOST_FAST_WORD_FIN]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_PACKET = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_packet_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 710))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 615) +
              tr_tensor_diagonal_host_test_budget s * (tr_tensor_diagonal_host_arity_gate s + 1) + 1` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_host_packet_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD;
      TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_FAST_PAYLOAD;
      TR_TENSOR_DIAGONAL_HOST_PKT_FAST_SCRIPT];
    REWRITE_TAC[tr_tensor_diagonal_host_test_budget; tr_tensor_diagonal_host_arity_gate] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_DATA = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_data_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 620))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `(3 * tr_tensor_diagonal_scale_B s (10 EXP 9) + 1) + tr_tensor_diagonal_scale_B s (10 EXP 615) + 1` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_host_data_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD;
      TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_FAST_PAYLOAD;
      TR_TENSOR_DIAGONAL_HOST_PKT_CODEC_OKS; TR_TENSOR_DIAGONAL_CODEC_FAST_OPTION;
      TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC];
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let tr_tensor_diagonal_host_requests = new_definition
 `tr_tensor_diagonal_host_requests s =
    tr_tensor_diagonal_joint_pairs_count (tr_tensor_diagonal_host_data_codec s)
      (tr_tensor_diagonal_host_test_budget s)`;;

let TR_TENSOR_DIAGONAL_HOST_REQUESTS_LE = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> tr_tensor_diagonal_host_requests s <= tr_tensor_diagonal_scale_B s (10 EXP 710)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_requests] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_data_codec s))` ASSUME_TAC THENL
   [SMT_TAC[tr_tensor_diagonal_codec; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOINT_PAIRS_COUNT_EQ] THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `0`] TR_TENSOR_DIAGONAL_HOST_FAST_DATA) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_codec_fast] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[tr_tensor_diagonal_host_test_budget] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [CONJUNCT1 th] []));;

let TR_TENSOR_DIAGONAL_HOST_WIDTH_LE = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> tr_tensor_diagonal_joint_pairs_width (tr_tensor_diagonal_host_data_codec s)
             (tr_tensor_diagonal_host_test_budget s) (tr_tensor_diagonal_host_arity_gate s) <=
           tr_tensor_diagonal_scale_L s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_joint_pairs_width;
    GSYM tr_tensor_diagonal_host_requests] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_clog2 (tr_tensor_diagonal_host_requests s) <=
                10 EXP 710 * tr_tensor_diagonal_scale_T s` ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_DSL_CLOG2)) THEN
    ASM_SIMP_TAC[GSYM tr_tensor_diagonal_scale_B; TR_TENSOR_DIAGONAL_HOST_REQUESTS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_arity_gate] THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `tr_tensor_diagonal_clog2 (tr_tensor_diagonal_host_requests s) <=
             10 EXP 710 * tr_tensor_diagonal_scale_T s`] []);;

(* ------------------------------------------------------------------------- *)
(* Seats and plans.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_qh = new_definition
 `tr_tensor_diagonal_host_qh s =
    (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10) * tr_tensor_diagonal_scale_T s`;;

let TR_TENSOR_DIAGONAL_HOST_POW_QH = prove
 (`!s. 2 EXP tr_tensor_diagonal_host_qh s =
       tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10)`,
  REWRITE_TAC[tr_tensor_diagonal_host_qh; tr_tensor_diagonal_scale_B]);;

let tr_tensor_diagonal_host_seat = new_definition
 `tr_tensor_diagonal_host_seat s =
    (NONE:num option) INSERT IMAGE SOME {j:num | j < 2 EXP tr_tensor_diagonal_host_qh s}`;;

let TR_TENSOR_DIAGONAL_HOST_SEAT_CARD = prove
 (`!s. FINITE (tr_tensor_diagonal_host_seat s) /\
       CARD (tr_tensor_diagonal_host_seat s) =
       tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10) + 1`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_seat; TR_TENSOR_DIAGONAL_HOST_POW_QH; FINITE_INSERT;
    FINITE_IMAGE; FINITE_NUMSEG_LT; CARD_CLAUSES; IN_IMAGE; option_DISTINCT; CARD_IMAGE_INJ;
    option_INJ; CARD_NUMSEG_LT; ADD1]);;

let tr_tensor_diagonal_host_plan = new_definition
 `tr_tensor_diagonal_host_plan s =
    cartesian_product (tr_tensor_diagonal_host_seat s) (\a. tr_tensor_diagonal_host_packet s)`;;

let tr_tensor_diagonal_host_plans = new_definition
 `tr_tensor_diagonal_host_plans s =
    cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_host_plan s)`;;

let tr_tensor_diagonal_host_plan_codec = new_definition
 `tr_tensor_diagonal_host_plan_codec s =
    tr_tensor_diagonal_codec_pi (tr_tensor_diagonal_host_seat s) (\a. tr_tensor_diagonal_host_packet_codec s)`;;

let TR_TENSOR_DIAGONAL_HOST_PLAN_CODEC = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_plan_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_plan_codec s) = tr_tensor_diagonal_host_plan s /\
       FINITE (tr_tensor_diagonal_host_plan s) /\ FINITE (tr_tensor_diagonal_host_plans s)`,
  GEN_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_SEAT_CARD) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_plan; FINITE_CARTESIAN_PRODUCT_FINITE;
    TR_TENSOR_DIAGONAL_HOST_PACKET_FINITE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_plan_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PI THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS];
    REWRITE_TAC[tr_tensor_diagonal_host_plan_codec; tr_tensor_diagonal_codec_pi;
                tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_host_packet];
    ASM_SMT_TAC[tr_tensor_diagonal_host_plans; FINITE_CARTESIAN_PRODUCT_FINITE;
      TR_TENSOR_DIAGONAL_HOST_PID_FINITE; tr_tensor_diagonal_host_plan;
        TR_TENSOR_DIAGONAL_HOST_PACKET_FINITE]]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_PLAN = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_plan_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 15))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `CARD (tr_tensor_diagonal_host_seat s) * (tr_tensor_diagonal_scale_B s (10 EXP 710) + 1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_plan_codec] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_PI; TR_TENSOR_DIAGONAL_HOST_SEAT_CARD;
      TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_FAST_PACKET];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SEAT_CARD] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

(* ------------------------------------------------------------------------- *)
(* Requests, permission, admissibility and the score.                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_request = new_definition
 `tr_tensor_diagonal_host_request s (h:((num->bool)#bool#num)option)
     (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) i =
    RESTRICTION {j:num | j < tr_tensor_diagonal_scale_L s}
      (tr_tensor_diagonal_joint_pairs_request (tr_tensor_diagonal_host_data_codec s)
         (tr_tensor_diagonal_host_test_budget s) (tr_tensor_diagonal_host_arity_gate s)
         (tr_tensor_diagonal_scale_L s) (h,tr_tensor_diagonal_host_packet_body u)
         (tr_tensor_diagonal_host_packet_script u) i)`;;

let TR_TENSOR_DIAGONAL_HOST_REQUEST_PID = prove
 (`!s h u i. tr_tensor_diagonal_host_request s h u i IN tr_tensor_diagonal_scale_pid s`,
  REWRITE_TAC[tr_tensor_diagonal_host_request; tr_tensor_diagonal_scale_pid; IN_ELIM_THM;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let tr_tensor_diagonal_host_allowed = new_definition
 `tr_tensor_diagonal_host_allowed s (x:(num->bool)->bool) h
     (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) <=>
    !i. i < tr_tensor_diagonal_host_requests s ==> x (tr_tensor_diagonal_host_request s h u i)`;;

let tr_tensor_diagonal_host_notes_amt = new_definition
 `tr_tensor_diagonal_host_notes_amt s (t:num->(bool#(num->bool))#int) (b:bool#(num->bool)) =
    isum {j:num | j < tr_tensor_diagonal_host_arity s}
      (\j. tr_tensor_diagonal_post_at (FST (t j)) (SND (t j)) b)`;;

let tr_tensor_diagonal_host_header = new_definition
 `tr_tensor_diagonal_host_header (x:(num->bool)->bool) (i:num) (p:num->bool) = (p,x p,i)`;;

let tr_tensor_diagonal_host_tag = define
 `(tr_tensor_diagonal_host_tag (h:(num->bool)#bool#num) NONE = SOME h) /\
  (tr_tensor_diagonal_host_tag h (SOME (j:num)) = NONE)`;;

let tr_tensor_diagonal_host_ordinary = new_definition
 `tr_tensor_diagonal_host_ordinary
     (u:num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    \j. u (SOME j)`;;

let tr_tensor_diagonal_host_queue = new_definition
 `tr_tensor_diagonal_host_queue s
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_qh s) (\p. tr_tensor_diagonal_host_ordinary (v p))`;;

let tr_tensor_diagonal_host_weight = new_definition
 `tr_tensor_diagonal_host_weight s
     (u:num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    iproduct (tr_tensor_diagonal_host_seat s)
      (\a. tr_tensor_diagonal_host_payload_wt (tr_tensor_diagonal_host_packet_body (u a)))`;;

let tr_tensor_diagonal_host_weights = new_definition
 `tr_tensor_diagonal_host_weights s
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    iproduct (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_host_weight s (v p))`;;

let tr_tensor_diagonal_host_permitted = new_definition
 `tr_tensor_diagonal_host_permitted s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) <=>
    !p a. p IN tr_tensor_diagonal_scale_pid s /\ a IN tr_tensor_diagonal_host_seat s
          ==> tr_tensor_diagonal_host_allowed s x
                (tr_tensor_diagonal_host_tag (tr_tensor_diagonal_host_header x i p) a) (v p a)`;;

let tr_tensor_diagonal_host_admissible = new_definition
 `tr_tensor_diagonal_host_admissible s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) <=>
    tr_tensor_diagonal_host_permitted s x i v /\
    (!j k. j <= k /\ k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
           ==> tr_tensor_diagonal_host_packet_le s (tr_tensor_diagonal_host_queue s v j)
                 (tr_tensor_diagonal_host_queue s v k)) /\
    (!b. b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_box_codec s)
         ==> isum (tr_tensor_diagonal_scale_pid s)
               (\p. isum (tr_tensor_diagonal_host_seat s)
                      (\a. tr_tensor_diagonal_host_notes_amt s
                             (tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_packet_body (v p a))) b))
             <= (if FST b then &1 else &0)) /\
    (!j. j < 3
         ==> isum (tr_tensor_diagonal_scale_pid s)
               (\p. isum (tr_tensor_diagonal_host_seat s)
                      (\a. tr_tensor_diagonal_host_payload_special (tr_tensor_diagonal_host_packet_body (v p a)) j))
             <= &0)`;;

let tr_tensor_diagonal_host_score = new_definition
 `tr_tensor_diagonal_host_score s (x:(num->bool)->bool) (i:num) =
    isum {v | v IN tr_tensor_diagonal_host_plans s /\ tr_tensor_diagonal_host_admissible s x i v}
      (tr_tensor_diagonal_host_weights s)`;;

let TR_TENSOR_DIAGONAL_HOST_PKT_IPRODUCT_ABS = prove
 (`!(f:A->int) s. FINITE s /\ (!x. x IN s ==> abs (f x) <= &1) ==> abs (iproduct s f) <= &1`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IPRODUCT_CLAUSES; INT_ABS_NUM; INT_LE_REFL; FORALL_IN_INSERT; INT_ABS_MUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(INT_ARITH `(x:int) <= &1 * &1 ==> x <= &1`) THEN
  MATCH_MP_TAC INT_LE_MUL2 THEN ASM_SIMP_TAC[INT_ABS_POS]);;

let TR_TENSOR_DIAGONAL_HOST_WEIGHT_ABS = prove
 (`!s u. u IN tr_tensor_diagonal_host_plan s ==> abs (tr_tensor_diagonal_host_weight s u) <= &1`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_weight; TR_TENSOR_DIAGONAL_HOST_PKT_IPRODUCT_ABS;
    TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; TR_TENSOR_DIAGONAL_HOST_WT_ABS; tr_tensor_diagonal_host_plan;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS_FST_SND;
    tr_tensor_diagonal_host_payload_wt; tr_tensor_diagonal_host_packet_body]);;

(* ------------------------------------------------------------------------- *)
(* Admissibility except sorting as a cargo check.                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_zero_amt = new_definition
 `tr_tensor_diagonal_host_zero_amt = &0:int`;;

let tr_tensor_diagonal_host_one_amt = new_definition
 `tr_tensor_diagonal_host_one_amt = &1:int`;;

let tr_tensor_diagonal_host_credit = new_definition
 `tr_tensor_diagonal_host_credit s = --(&(2 EXP tr_tensor_diagonal_host_span s)):int`;;

let TR_TENSOR_DIAGONAL_HOST_AMTS = prove
 (`!s. tr_tensor_diagonal_host_zero_amt IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s) /\
       tr_tensor_diagonal_host_one_amt IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s) /\
       tr_tensor_diagonal_host_credit s IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s)`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_zero_amt; tr_tensor_diagonal_host_one_amt;
    tr_tensor_diagonal_host_credit; tr_tensor_diagonal_host_amt_codec;
    tr_tensor_diagonal_codec_signed; tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_signed;
    IN_ELIM_THM; INT_ABS_NEG; INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE; LE_0; LE_REFL;
    ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; ARITH_EQ]);;

let tr_tensor_diagonal_host_posts = new_definition
 `tr_tensor_diagonal_host_posts s =
    IMAGE INL {j:num | j < tr_tensor_diagonal_host_arity s} UNION
    IMAGE INR (IMAGE INL {j:num | j < 3} UNION IMAGE INR {j:num | j < tr_tensor_diagonal_host_requests s})`;;

let tr_tensor_diagonal_host_post = define
 `(tr_tensor_diagonal_host_post s (t:((num->bool)#bool#num)option)
      (u:((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) (INL j) =
      (INL (FST (tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_packet_body u) j)),
       SND (tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_packet_body u) j))
      :(bool#(num->bool)+num+(num->bool))#int) /\
  (tr_tensor_diagonal_host_post s t u (INR (INL j)) =
      (INR (INL j), tr_tensor_diagonal_host_payload_special (tr_tensor_diagonal_host_packet_body u) j)) /\
  (tr_tensor_diagonal_host_post s t u (INR (INR j)) =
      (INR (INR (tr_tensor_diagonal_host_request s t u j)), tr_tensor_diagonal_host_one_amt))`;;

let tr_tensor_diagonal_host_give = new_definition
 `tr_tensor_diagonal_host_give s (h:(num->bool)#bool#num) =
    ((INR (INR (FST h)),
      if FST (SND h) then tr_tensor_diagonal_host_credit s else tr_tensor_diagonal_host_zero_amt)
     :(bool#(num->bool)+num+(num->bool))#int)`;;

let tr_tensor_diagonal_host_all_posts = new_definition
 `tr_tensor_diagonal_host_all_posts s =
    (NONE:(num option#(num+num+num))option) INSERT
    IMAGE SOME (tr_tensor_diagonal_host_seat s CROSS tr_tensor_diagonal_host_posts s)`;;

let tr_tensor_diagonal_host_raw = define
 `(tr_tensor_diagonal_host_raw s (h:(num->bool)#bool#num)
      (u:num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) NONE =
      tr_tensor_diagonal_host_give s h) /\
  (tr_tensor_diagonal_host_raw s h u (SOME aj) =
      tr_tensor_diagonal_host_post s (tr_tensor_diagonal_host_tag h (FST aj)) (u (FST aj)) (SND aj))`;;

let tr_tensor_diagonal_host_allot = new_definition
 `tr_tensor_diagonal_host_allot s =
    @e:(num option#(num+num+num))option->num.
       (!z. z IN tr_tensor_diagonal_host_all_posts s ==> e z < 2 EXP tr_tensor_diagonal_host_ch s) /\
       (!y z. y IN tr_tensor_diagonal_host_all_posts s /\ z IN tr_tensor_diagonal_host_all_posts s /\
              e y = e z ==> y = z)`;;

let TR_TENSOR_DIAGONAL_HOST_PKT_CARD_SUM3 = prove
 (`!(A:X->bool) (B:Y->bool) (C:Z->bool).
     FINITE A /\ FINITE B /\ FINITE C
     ==> FINITE (IMAGE INL A UNION IMAGE INR (IMAGE INL B UNION IMAGE INR C)) /\
         CARD (IMAGE INL A UNION IMAGE INR (IMAGE INL B UNION IMAGE INR C)) = CARD A + CARD B + CARD C`,
  ASM_SMT_TAC[CARD_UNION; FINITE_UNION; FINITE_IMAGE; IN_IMAGE; CARD_IMAGE_INJ]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_POSTS = prove
 (`!s. FINITE (tr_tensor_diagonal_host_posts s) /\
       CARD (tr_tensor_diagonal_host_posts s) =
       tr_tensor_diagonal_host_arity s + 3 + tr_tensor_diagonal_host_requests s`,
  GEN_TAC THEN SIMP_TAC[tr_tensor_diagonal_host_posts; TR_TENSOR_DIAGONAL_HOST_PKT_CARD_SUM3;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_CARD_PID = prove
 (`!s. CARD (tr_tensor_diagonal_scale_pid s) = tr_tensor_diagonal_scale_N s`,
  GEN_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_scale_pid s =
                cartesian_product {i:num | i < tr_tensor_diagonal_scale_L s} (\i. (:bool))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_pid; cartesian_product; IN_UNIV]; ALL_TAC] THEN
  SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_CARD_CP; FINITE_NUMSEG_LT; FINITE_BOOL; CARD_BOOL; NPRODUCT_CONST;
    CARD_NUMSEG_LT; tr_tensor_diagonal_scale_N]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS = prove
 (`!s. FINITE (tr_tensor_diagonal_host_all_posts s) /\
       CARD (tr_tensor_diagonal_host_all_posts s) =
       CARD (tr_tensor_diagonal_host_seat s) * CARD (tr_tensor_diagonal_host_posts s) + 1`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; TR_TENSOR_DIAGONAL_HOST_PKT_POSTS;
    tr_tensor_diagonal_host_all_posts; FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; CARD_CLAUSES;
    IN_IMAGE; CARD_IMAGE_INJ; CARD_CROSS]);;

let TR_TENSOR_DIAGONAL_HOST_ALLOT = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> FINITE (tr_tensor_diagonal_host_all_posts s) /\
           (!z. z IN tr_tensor_diagonal_host_all_posts s
                ==> tr_tensor_diagonal_host_allot s z < 2 EXP tr_tensor_diagonal_host_ch s) /\
           (!y z. y IN tr_tensor_diagonal_host_all_posts s /\ z IN tr_tensor_diagonal_host_all_posts s /\
                  tr_tensor_diagonal_host_allot s y = tr_tensor_diagonal_host_allot s z ==> y = z)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS] THEN
  SUBGOAL_THEN `CARD (tr_tensor_diagonal_host_all_posts s) <= 2 EXP tr_tensor_diagonal_host_ch s`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS; TR_TENSOR_DIAGONAL_HOST_POW_CH;
                TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; TR_TENSOR_DIAGONAL_HOST_PKT_POSTS;
                tr_tensor_diagonal_host_arity] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [MATCH_MP TR_TENSOR_DIAGONAL_HOST_REQUESTS_LE (ASSUME `tr_tensor_diagonal_scale s`)] [];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_allot] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_all_posts s`; `{k:num | k < 2 EXP tr_tensor_diagonal_host_ch s}`]
         CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS); FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let tr_tensor_diagonal_host_letters = new_definition
 `tr_tensor_diagonal_host_letters s (h:(num->bool)#bool#num)
     (u:num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    RESTRICTION {k:num | k < 2 EXP tr_tensor_diagonal_host_ch s}
      (\k. if ?z. z IN tr_tensor_diagonal_host_all_posts s /\ tr_tensor_diagonal_host_allot s z = k
           then tr_tensor_diagonal_host_raw s h u
                  (@z. z IN tr_tensor_diagonal_host_all_posts s /\ tr_tensor_diagonal_host_allot s z = k)
           else (INR (INL 0), tr_tensor_diagonal_host_zero_amt))`;;

let TR_TENSOR_DIAGONAL_HOST_PKT_DOMS = prove
 (`(!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
      tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_sum c d) =
      IMAGE INL (tr_tensor_diagonal_codec_dom c) UNION IMAGE INR (tr_tensor_diagonal_codec_dom d)) /\
   (!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
      tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c d) =
      tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d) /\
   (!m. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_fin m) = {x:num | x < m})`,
  REWRITE_TAC[tr_tensor_diagonal_codec_sum; tr_tensor_diagonal_codec_restrict; tr_tensor_diagonal_codec_prod;
              tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_ADDR_IN = prove
 (`!s b j q.
     (INL b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) <=>
      b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_box_codec s)) /\
     (INR (INL j) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) <=> j < 3) /\
     (INR (INR q) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) <=>
      q IN tr_tensor_diagonal_scale_pid s)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_addr_codec; TR_TENSOR_DIAGONAL_HOST_PKT_DOMS;
    TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE;
    IN_ELIM_THM; UNWIND_THM1]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_POST_IN = prove
 (`!s t u j.
     u IN tr_tensor_diagonal_host_packet s /\ j IN tr_tensor_diagonal_host_posts s
     ==> tr_tensor_diagonal_host_post s t u j IN tr_tensor_diagonal_host_letter s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_posts; IN_UNION; IN_IMAGE; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS_FST_SND] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_post; tr_tensor_diagonal_host_letter; IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_HOST_PKT_ADDR_IN; TR_TENSOR_DIAGONAL_HOST_AMTS;
      TR_TENSOR_DIAGONAL_HOST_REQUEST_PID;
    tr_tensor_diagonal_host_payload_notes; tr_tensor_diagonal_host_payload_special;
    tr_tensor_diagonal_host_packet_body]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_RAW_IN = prove
 (`!s h u z.
     h IN tr_tensor_diagonal_scale_header s /\ u IN tr_tensor_diagonal_host_plan s /\
     z IN tr_tensor_diagonal_host_all_posts s
     ==> tr_tensor_diagonal_host_raw s h u z IN tr_tensor_diagonal_host_letter s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_all_posts; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_raw; tr_tensor_diagonal_host_give;
    tr_tensor_diagonal_host_letter; IN_CROSS_FST_SND; TR_TENSOR_DIAGONAL_HOST_PKT_ADDR_IN;
    tr_tensor_diagonal_scale_header; TR_TENSOR_DIAGONAL_HOST_AMTS;
    TR_TENSOR_DIAGONAL_HOST_PKT_POST_IN; tr_tensor_diagonal_host_plan; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_AT = prove
 (`!s h u k.
     k < 2 EXP tr_tensor_diagonal_host_ch s
     ==> tr_tensor_diagonal_host_letters s h u k =
         (if ?z. z IN tr_tensor_diagonal_host_all_posts s /\ tr_tensor_diagonal_host_allot s z = k
          then tr_tensor_diagonal_host_raw s h u
                 (@z. z IN tr_tensor_diagonal_host_all_posts s /\ tr_tensor_diagonal_host_allot s z = k)
          else (INR (INL 0), tr_tensor_diagonal_host_zero_amt))`,
  SIMP_TAC[tr_tensor_diagonal_host_letters; RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_ALLOT = prove
 (`!s h u z.
     tr_tensor_diagonal_scale s /\ z IN tr_tensor_diagonal_host_all_posts s
     ==> tr_tensor_diagonal_host_letters s h u (tr_tensor_diagonal_host_allot s z) =
         tr_tensor_diagonal_host_raw s h u z`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_ALLOT; TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_AT]);;

let TR_TENSOR_DIAGONAL_HOST_LETTERS_IN = prove
 (`!s h u.
     tr_tensor_diagonal_scale s /\ h IN tr_tensor_diagonal_scale_header s /\
     u IN tr_tensor_diagonal_host_plan s
     ==> tr_tensor_diagonal_host_letters s h u IN tr_tensor_diagonal_host_cargo_cargo_block s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_letters; tr_tensor_diagonal_host_cargo_cargo_block;
              RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_RAW_IN; tr_tensor_diagonal_host_letter; IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_HOST_PKT_ADDR_IN; TR_TENSOR_DIAGONAL_HOST_AMTS]);;

let tr_tensor_diagonal_host_cargo = new_definition
 `tr_tensor_diagonal_host_cargo s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) p =
    tr_tensor_diagonal_host_letters s (tr_tensor_diagonal_host_header x i p) (v p)`;;

let tr_tensor_diagonal_host_balance = new_definition
 `tr_tensor_diagonal_host_balance s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) d =
    isum (tr_tensor_diagonal_scale_pid s)
      (\p. isum {k:num | k < 2 EXP tr_tensor_diagonal_host_ch s}
             (\k. tr_tensor_diagonal_host_charge (tr_tensor_diagonal_host_cargo s x i v p k) d))`;;

let TR_TENSOR_DIAGONAL_HOST_SUM_LETTERS = prove
 (`!s h u d.
     tr_tensor_diagonal_scale s
     ==> isum {k:num | k < 2 EXP tr_tensor_diagonal_host_ch s}
           (\k. tr_tensor_diagonal_host_charge (tr_tensor_diagonal_host_letters s h u k) d) =
         tr_tensor_diagonal_host_charge (tr_tensor_diagonal_host_give s h) d +
         isum (tr_tensor_diagonal_host_seat s)
           (\a. isum (tr_tensor_diagonal_host_posts s)
                  (\j. tr_tensor_diagonal_host_charge
                         (tr_tensor_diagonal_host_post s (tr_tensor_diagonal_host_tag h a) (u a) j) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_ALLOT) THEN
  MP_TAC(ISPECL [`\k. tr_tensor_diagonal_host_charge (tr_tensor_diagonal_host_letters s h u k) d`;
                 `IMAGE (tr_tensor_diagonal_host_allot s) (tr_tensor_diagonal_host_all_posts s)`;
                 `{k:num | k < 2 EXP tr_tensor_diagonal_host_ch s}`] ISUM_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE;
     TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_AT; tr_tensor_diagonal_host_charge;
     tr_tensor_diagonal_host_zero_amt; TR_TENSOR_DIAGONAL_POST_AT_APPLY];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_IMAGE (lhand w))) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[o_DEF; TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_ALLOT;
    tr_tensor_diagonal_host_all_posts] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; TR_TENSOR_DIAGONAL_HOST_SEAT_CARD;
    TR_TENSOR_DIAGONAL_HOST_PKT_POSTS; ISUM_CLAUSES; IN_IMAGE; option_DISTINCT;
    tr_tensor_diagonal_host_raw; ISUM_IMAGE; option_INJ; o_DEF;
    TR_TENSOR_DIAGONAL_HOST_ISUM_CROSS]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_ISUM_SUM3 = prove
 (`!(A:X->bool) (B:Y->bool) (C:Z->bool) (G:X+Y+Z->int).
     FINITE A /\ FINITE B /\ FINITE C
     ==> isum (IMAGE INL A UNION IMAGE INR (IMAGE INL B UNION IMAGE INR C)) G =
         isum A (\j. G (INL j)) + isum B (\j. G (INR (INL j))) + isum C (\j. G (INR (INR j)))`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_UNION (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; DISJOINT; EXTENSION; IN_INTER; IN_IMAGE;
      NOT_IN_EMPTY] THEN MESON_TAC[sum_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_IMAGE (lhand(lhand w)))) THEN
  ANTS_TAC THENL [SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ISUM_IMAGE (rand(lhand w)))) THEN
  ANTS_TAC THENL [SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN ASM_SMT_TAC[ISUM_UNION; FINITE_IMAGE; DISJOINT; IN_IMAGE; ISUM_IMAGE;
    o_DEF]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_ISUM = prove
 (`!s (G:num+num+num->int).
     isum (tr_tensor_diagonal_host_posts s) G =
     isum {j:num | j < tr_tensor_diagonal_host_arity s} (\j. G (INL j)) +
     isum {j:num | j < 3} (\j. G (INR (INL j))) +
     isum {j:num | j < tr_tensor_diagonal_host_requests s} (\j. G (INR (INR j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_posts] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_PKT_ISUM_SUM3 THEN REWRITE_TAC[FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_ISUM_DELTA = prove
 (`!s (a:A) (f:A->int). isum s (\x. if a = x then f x else &0) = if a IN s then f a else &0`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS `isum (s:A->bool) (\x:A. if a = x then (f:A->int) a else &0)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN REWRITE_TAC[ISUM_DELTA]]);;

let TR_TENSOR_DIAGONAL_HOST_BALANCE_BOX = prove
 (`!s x i v b.
     tr_tensor_diagonal_scale s
     ==> tr_tensor_diagonal_host_balance s x i v (INL b) =
         isum (tr_tensor_diagonal_scale_pid s)
           (\p. isum (tr_tensor_diagonal_host_seat s)
                  (\a. tr_tensor_diagonal_host_notes_amt s
                         (tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_packet_body (v p a))) b))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_balance; tr_tensor_diagonal_host_cargo;
    TR_TENSOR_DIAGONAL_HOST_SUM_LETTERS] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_give; tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY;
              sum_DISTINCT; INT_ADD_LID] THEN
  MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_ISUM;
    tr_tensor_diagonal_host_post; sum_DISTINCT; sum_INJECTIVE; ISUM_0; INT_ADD_RID;
    tr_tensor_diagonal_host_notes_amt; TR_TENSOR_DIAGONAL_POST_AT_APPLY]);;

let TR_TENSOR_DIAGONAL_HOST_BALANCE_SPECIAL = prove
 (`!s x i v j.
     tr_tensor_diagonal_scale s /\ j < 3
     ==> tr_tensor_diagonal_host_balance s x i v (INR (INL j)) =
         isum (tr_tensor_diagonal_scale_pid s)
           (\p. isum (tr_tensor_diagonal_host_seat s)
                  (\a. tr_tensor_diagonal_host_payload_special (tr_tensor_diagonal_host_packet_body (v p a)) j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_balance; tr_tensor_diagonal_host_cargo;
    TR_TENSOR_DIAGONAL_HOST_SUM_LETTERS] THEN
  MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_give;
    tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY; sum_INJECTIVE; INT_ADD_LID;
    TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_ISUM; tr_tensor_diagonal_host_post; sum_DISTINCT; ISUM_0;
    INT_ADD_RID; TR_TENSOR_DIAGONAL_HOST_PKT_ISUM_DELTA; IN_ELIM_THM]);;

let tr_tensor_diagonal_host_reqs = new_definition
 `tr_tensor_diagonal_host_reqs s =
    tr_tensor_diagonal_scale_pid s CROSS
    (tr_tensor_diagonal_host_seat s CROSS {j:num | j < tr_tensor_diagonal_host_requests s})`;;

let tr_tensor_diagonal_host_req = new_definition
 `tr_tensor_diagonal_host_req s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool))
     (r:(num->bool)#num option#num) =
    tr_tensor_diagonal_host_request s
      (tr_tensor_diagonal_host_tag (tr_tensor_diagonal_host_header x i (FST r)) (FST (SND r)))
      (v (FST r) (FST (SND r))) (SND (SND r))`;;

let tr_tensor_diagonal_host_hits = new_definition
 `tr_tensor_diagonal_host_hits s (x:(num->bool)->bool) (i:num)
     (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) q =
    {r | r IN tr_tensor_diagonal_host_reqs s /\ q = tr_tensor_diagonal_host_req s x i v r}`;;

let TR_TENSOR_DIAGONAL_HOST_BALANCE_PID = prove
 (`!s x i v q.
     tr_tensor_diagonal_scale s /\ q IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_balance s x i v (INR (INR q)) =
         (if x q then --(&(2 EXP tr_tensor_diagonal_host_span s)) else &0) +
         &(CARD (tr_tensor_diagonal_host_hits s x i v q))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_balance; tr_tensor_diagonal_host_cargo;
    TR_TENSOR_DIAGONAL_HOST_SUM_LETTERS; ISUM_ADD; TR_TENSOR_DIAGONAL_HOST_PID_FINITE] THEN
  BINOP_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_host_give; tr_tensor_diagonal_host_header;
      tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY; sum_INJECTIVE;
      TR_TENSOR_DIAGONAL_HOST_PKT_ISUM_DELTA; tr_tensor_diagonal_host_credit;
      tr_tensor_diagonal_host_zero_amt];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_ISUM; tr_tensor_diagonal_host_post;
    tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY; GSYM sum_DISTINCT;
    sum_INJECTIVE; ISUM_0; INT_ADD_LID; tr_tensor_diagonal_host_one_amt;
    tr_tensor_diagonal_host_hits] THEN
  MP_TAC(ISPECL [`&1:int`;
                 `{r | r IN tr_tensor_diagonal_host_reqs s /\ q = tr_tensor_diagonal_host_req s x i v r}`]
         ISUM_CONST) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; INT_MUL_RID; tr_tensor_diagonal_host_reqs; FINITE_CROSS;
    TR_TENSOR_DIAGONAL_HOST_PID_FINITE; TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; FINITE_NUMSEG_LT;
    ISUM_RESTRICT_SET; TR_TENSOR_DIAGONAL_HOST_ISUM_CROSS; tr_tensor_diagonal_host_req]);;

let TR_TENSOR_DIAGONAL_HOST_REQS_CARD_LE = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> FINITE (tr_tensor_diagonal_host_reqs s) /\
           CARD (tr_tensor_diagonal_host_reqs s) <= 2 EXP tr_tensor_diagonal_host_span s`,
  GEN_TAC THEN DISCH_TAC THEN SIMP_TAC[tr_tensor_diagonal_host_reqs; FINITE_CROSS;
    TR_TENSOR_DIAGONAL_HOST_PID_FINITE; TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; FINITE_NUMSEG_LT;
    CARD_CROSS; CARD_NUMSEG_LT; TR_TENSOR_DIAGONAL_HOST_PKT_CARD_PID;
    tr_tensor_diagonal_host_span] THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [MATCH_MP TR_TENSOR_DIAGONAL_HOST_REQUESTS_LE (ASSUME `tr_tensor_diagonal_scale s`)] []);;

let TR_TENSOR_DIAGONAL_HOST_PERMITTED_IFF = prove
 (`!s x i v.
     tr_tensor_diagonal_scale s
     ==> (tr_tensor_diagonal_host_permitted s x i v <=>
          !q. q IN tr_tensor_diagonal_scale_pid s
              ==> tr_tensor_diagonal_host_balance s x i v (INR (INR q)) <= &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_REQS_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_BALANCE_PID; tr_tensor_diagonal_host_permitted;
    tr_tensor_diagonal_host_allowed] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `q:num->bool` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `(c:int) <= a ==> --a + c <= &0`) THEN REWRITE_TAC[INT_OF_NUM_LE] THEN
      TRANS_TAC LE_TRANS `CARD (tr_tensor_diagonal_host_reqs s)` THEN
      ASM_SIMP_TAC[CARD_SUBSET; tr_tensor_diagonal_host_hits; SUBSET; IN_ELIM_THM];
      SUBGOAL_THEN `tr_tensor_diagonal_host_hits s x i v q = {}`
        (fun th -> REWRITE_TAC[th; CARD_CLAUSES; INT_ADD_LID; INT_LE_REFL]) THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[tr_tensor_diagonal_host_hits; IN_ELIM_THM; NOT_IN_EMPTY;
                  tr_tensor_diagonal_host_reqs; FORALL_PAIR_THM; IN_CROSS; tr_tensor_diagonal_host_req] THEN
      ASM_MESON_TAC[]];
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `tr_tensor_diagonal_host_request s
         (tr_tensor_diagonal_host_tag (tr_tensor_diagonal_host_header x i p) a) (v p a) j`) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_REQUEST_PID] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ADD_LID; INT_OF_NUM_LE; LE] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) CARD_EQ_0 (rand w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_host_hits; FINITE_RESTRICT]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [EXTENSION] THEN
    REWRITE_TAC[tr_tensor_diagonal_host_hits; IN_ELIM_THM; NOT_IN_EMPTY; NOT_FORALL_THM] THEN
    EXISTS_TAC `(p:num->bool,(a:num option,j:num))` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_host_reqs; IN_CROSS; IN_ELIM_THM; tr_tensor_diagonal_host_req]]);;

let TR_TENSOR_DIAGONAL_HOST_ADMISSIBLE_IFF = prove
 (`!s x i v.
     tr_tensor_diagonal_scale s
     ==> (tr_tensor_diagonal_host_admissible s x i v <=>
          (!j k. j <= k /\ k < 2 EXP (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)
                 ==> tr_tensor_diagonal_host_packet_le s (tr_tensor_diagonal_host_queue s v j)
                       (tr_tensor_diagonal_host_queue s v k)) /\
          tr_tensor_diagonal_host_fits s (tr_tensor_diagonal_host_cargo s x i v))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_admissible; tr_tensor_diagonal_host_fits;
    GSYM tr_tensor_diagonal_host_balance; tr_tensor_diagonal_host_addr_codec;
    TR_TENSOR_DIAGONAL_HOST_PKT_DOMS; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; FORALL_IN_UNION;
    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_limit; tr_tensor_diagonal_host_threshold;
    tr_tensor_diagonal_sum_elim;
    TR_TENSOR_DIAGONAL_HOST_BALANCE_BOX; TR_TENSOR_DIAGONAL_HOST_BALANCE_SPECIAL;
    TR_TENSOR_DIAGONAL_HOST_PERMITTED_IFF]);;

(* ------------------------------------------------------------------------- *)
(* Complexity.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF = prove
 (`!s w (U:X->bool) S k u.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_payload_codec s) w U S k u <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_label_codec s) w U S k
       (\a. tr_tensor_diagonal_host_payload_label (u a)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_signed 0) w U S k
       (\a. tr_tensor_diagonal_host_payload_wt (u a)) /\
     (!j. j < 3
          ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_amt_codec s) w U S k
                (\a. tr_tensor_diagonal_host_payload_special (u a) j)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_notes_codec s) w U S k
       (\a. tr_tensor_diagonal_host_payload_notes (u a))`,
  REWRITE_TAC[tr_tensor_diagonal_host_payload_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
    TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM; tr_tensor_diagonal_host_payload_label;
    tr_tensor_diagonal_host_payload_wt; tr_tensor_diagonal_host_payload_special;
    tr_tensor_diagonal_host_payload_notes]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_PACKET_IFF = prove
 (`!s w (U:X->bool) S k u.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_packet_codec s) w U S k u <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_payload_codec s) w U S k
       (\a. tr_tensor_diagonal_host_packet_body (u a)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_script_codec s) w U S k
       (\a. tr_tensor_diagonal_host_packet_script (u a))`,
  REWRITE_TAC[tr_tensor_diagonal_host_packet_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              tr_tensor_diagonal_host_packet_body; tr_tensor_diagonal_host_packet_script]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_EASY_WORD_RESTRICT = prove
 (`!(Ix:B->bool) (f:X->B->bool) w (U:X->bool) S k.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word Ix) w U S k (\a. RESTRICTION Ix (f a)) <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_word Ix) w U S k f`,
  ASM_SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; RESTRICTION]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_IN = prove
 (`!s m. (INL m IN tr_tensor_diagonal_host_posts s <=> m < tr_tensor_diagonal_host_arity s) /\
         (INR (INL m) IN tr_tensor_diagonal_host_posts s <=> m < 3) /\
         (INR (INR m) IN tr_tensor_diagonal_host_posts s <=> m < tr_tensor_diagonal_host_requests s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_posts; IN_UNION; IN_IMAGE; IN_ELIM_THM; UNWIND_THM1;
    GSYM sum_DISTINCT; sum_INJECTIVE]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_POST = prove
 (`!s w (U:X->bool) S k t u j.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_scale_header_codec s))
       w U S k t /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_packet_codec s) w U S k u /\
     j IN tr_tensor_diagonal_host_posts s
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_letter_codec s) w U S k
           (\a. tr_tensor_diagonal_host_post s (t a) (u a) j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_EASY_PACKET_IFF] th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_EASY_PACKET_IFF;
                                  TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF] th)) THEN
  UNDISCH_TAC `j IN tr_tensor_diagonal_host_posts s` THEN
  SPEC_TAC(`j:num+num+num`,`j:num+num+num`) THEN
  REWRITE_TAC[FORALL_SUM_THM; TR_TENSOR_DIAGONAL_HOST_PKT_POSTS_IN; tr_tensor_diagonal_host_post;
    TR_TENSOR_DIAGONAL_HOST_EASY_LETTER_IFF; TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THENL
   [UNDISCH_TAC `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_notes_codec s) w U S k
                   (\a:X. tr_tensor_diagonal_host_payload_notes (tr_tensor_diagonal_host_packet_body (u a)))` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_host_notes_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF;
      IN_ELIM_THM; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; tr_tensor_diagonal_host_addr_codec;
      TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INL];
    REWRITE_TAC[tr_tensor_diagonal_host_addr_codec] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR THEN
    REWRITE_TAC[tr_tensor_diagonal_host_request; tr_tensor_diagonal_scale_pid_codec;
                TR_TENSOR_DIAGONAL_HOST_PKT_EASY_WORD_RESTRICT] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_JOINT_PAIRS_EASY_REQUEST THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_WIDTH_LE;
      GSYM tr_tensor_diagonal_host_requests; GSYM tr_tensor_diagonal_host_script_codec;
      tr_tensor_diagonal_host_data_codec] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS_IN = prove
 (`!s a b. NONE IN tr_tensor_diagonal_host_all_posts s /\
           (SOME (a,b) IN tr_tensor_diagonal_host_all_posts s <=>
            a IN tr_tensor_diagonal_host_seat s /\ b IN tr_tensor_diagonal_host_posts s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_all_posts; IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ;
    UNWIND_THM1; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_RAW = prove
 (`!s w (U:X->bool) S k h u j.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k h /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_plan_codec s) w U S k u /\
     j IN tr_tensor_diagonal_host_all_posts s
     ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_letter_codec s) w U S (k + 1)
           (\a. tr_tensor_diagonal_host_raw s (h a) (u a) j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE
   [tr_tensor_diagonal_scale_header_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
    TR_TENSOR_DIAGONAL_CODEC_EASY_BOOL_IFF] th)) THEN
  UNDISCH_TAC `j IN tr_tensor_diagonal_host_all_posts s` THEN
  SPEC_TAC(`j:(num option#(num+num+num))option`,`j:(num option#(num+num+num))option`) THEN
  GEN_REWRITE_TAC I [FORALL_OPTION_THM] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_HOST_PKT_ALL_POSTS_IN;
              tr_tensor_diagonal_host_raw] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_give; TR_TENSOR_DIAGONAL_HOST_EASY_LETTER_IFF] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_addr_codec] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_SFAST_EASY_SUM_INR THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO];
      MP_TAC(ISPECL [`tr_tensor_diagonal_host_amt_codec s`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`;
                     `k:num`; `0`; `0`; `\a:X. FST (SND ((h:X->(num->bool)#bool#num) a))`;
                     `\a:X. tr_tensor_diagonal_host_credit s`; `\a:X. tr_tensor_diagonal_host_zero_amt`]
             TR_TENSOR_DIAGONAL_CODEC_EASY_ITE) THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST; ADD_CLAUSES]];
    MAP_EVERY X_GEN_TAC [`a0:num option`; `j0:num+num+num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `k:num` THEN
    REWRITE_TAC[ARITH_RULE `k <= k + 1`] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_EASY_POST THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `a0 IN tr_tensor_diagonal_host_seat s` THEN
      SPEC_TAC(`a0:num option`,`a0:num option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; tr_tensor_diagonal_host_tag; TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
      DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_SOME THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[tr_tensor_diagonal_host_plan_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]]]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_LETTERS = prove
 (`!s w (U:X->bool) S k h u.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k h /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_plan_codec s) w U S k u
     ==> tr_tensor_diagonal_codec_easy
           (tr_tensor_diagonal_host_block_codec (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_letter_codec s))
           w U S (k + 1) (\a. tr_tensor_diagonal_host_letters s (h a) (u a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_block_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PKT_LETTERS_AT] THEN
  ASM_CASES_TAC `?z. z IN tr_tensor_diagonal_host_all_posts s /\ tr_tensor_diagonal_host_allot s z = i` THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_EASY_RAW THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_ORDINARY = prove
 (`!s w (U:X->bool) S k u.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_plan_codec s) w U S k u
     ==> tr_tensor_diagonal_codec_easy
           (tr_tensor_diagonal_host_block_codec (tr_tensor_diagonal_host_qh s) (tr_tensor_diagonal_host_packet_codec s))
           w U S k (\a. tr_tensor_diagonal_host_ordinary (u a))`,
  REWRITE_TAC[tr_tensor_diagonal_host_plan_codec; tr_tensor_diagonal_host_block_codec;
              TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM; tr_tensor_diagonal_host_ordinary] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_seat; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_HOST_PKT_PLAN_WT = prove
 (`!s u a. u IN tr_tensor_diagonal_host_plan s /\ a IN tr_tensor_diagonal_host_seat s
           ==> tr_tensor_diagonal_host_payload_wt (tr_tensor_diagonal_host_packet_body (u a)) IN
               tr_tensor_diagonal_host_Weight`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_plan; IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; IN_CROSS_FST_SND; tr_tensor_diagonal_host_payload_wt;
    tr_tensor_diagonal_host_packet_body]);;

let TR_TENSOR_DIAGONAL_HOST_DIGITS_WEIGHT = prove
 (`!s w (U:X->bool) S u.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_plan_codec s) w U S 0 u /\
     (!a. a IN U ==> u a IN tr_tensor_diagonal_host_plan s)
     ==> tr_tensor_diagonal_digits w U S (tr_tensor_diagonal_scale_B s (10 EXP 1020))
           (\a. tr_tensor_diagonal_host_weight s (u a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_weight] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC `CARD (tr_tensor_diagonal_host_seat s) * (2 * (0 + 6))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_PROD_SIGN THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SEAT_CARD; TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_VAL;
      tr_tensor_diagonal_host_plan_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF;
      TR_TENSOR_DIAGONAL_HOST_EASY_PACKET_IFF; TR_TENSOR_DIAGONAL_HOST_EASY_PAYLOAD_IFF;
      tr_tensor_diagonal_host_Weight; TR_TENSOR_DIAGONAL_HOST_PKT_PLAN_WT;
      TR_TENSOR_DIAGONAL_HOST_WT_ABS];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_SEAT_CARD] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;
