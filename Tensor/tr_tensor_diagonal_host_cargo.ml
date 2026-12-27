(* ------------------------------------------------------------------------- *)
(* Distributed cargo check: each site fields a block of letters (signed      *)
(* amounts to addresses); tr_tensor_diagonal_host_fits asks that the total   *)
(* sent to each address is at most its threshold. Certificate: the trace of  *)
(* a Batcher sort of all letters, running sums of the equal-address          *)
(* segments, and the trace of a cyclic shift of (letter, sum) bundles; the   *)
(* local check at a site is sound and complete with a unique certificate     *)
(* (TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_IFF), cheap                          *)
(* (TR_TENSOR_DIAGONAL_HOST_CARGO_TEST) and small                            *)
(* (TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_CERT).                                *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_dsl.ml,                         *)
(* Tensor/tr_tensor_diagonal_dsl_arithmetic.ml and                           *)
(* Tensor/tr_tensor_diagonal_host_network.ml):                               *)
(* - Codecs are triples (dom, idx, val). The labels (words on the numbers    *)
(*   below tr_tensor_diagonal_host_span s) are the domain of                 *)
(*   tr_tensor_diagonal_host_label_codec s; the boxes, addresses and amounts *)
(*   are the domains of tr_tensor_diagonal_host_box_codec,                   *)
(*   tr_tensor_diagonal_host_addr_codec, tr_tensor_diagonal_host_amt_codec   *)
(*   (an address has the type bool#(num->bool) + num + (num->bool), an       *)
(*   amount is an integer, in the domain of                                  *)
(*   tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_host_span s)).      *)
(* - A letter is a pair (addr, amt): the set tr_tensor_diagonal_host_letter  *)
(*   s is the product of the addresses and the amounts, and                  *)
(*   tr_tensor_diagonal_host_letter_codec is the product codec. The address  *)
(*   and the amount of l are FST l, SND l.                                   *)
(* - The order of letters (lexicographic in the                              *)
(*   tr_tensor_diagonal_codec_enc_nat values of address and amount) is the   *)
(*   relation tr_tensor_diagonal_host_letter_le s, with ties broken by a     *)
(*   fixed well-order of the type (never used between letters,               *)
(*   TR_TENSOR_DIAGONAL_HOST_LETTER_LE_RANK), so that it is a linear order   *)
(*   on the whole type (TR_TENSOR_DIAGONAL_HOST_LETTER_LE_ORDER), as the     *)
(*   sorter lemmas of Tensor/tr_tensor_diagonal_host_network.ml require.     *)
(*   Min, max and monotone are with respect to it.                           *)
(* - Blocks and traces are functions on numbers                              *)
(*   (Tensor/tr_tensor_diagonal_host_network.ml):                            *)
(*   tr_tensor_diagonal_host_fits sums over the pids and the positions       *)
(*   below 2 EXP tr_tensor_diagonal_host_ch s, and quantifies over addresses *)
(*   in the domain of tr_tensor_diagonal_host_addr_codec. The cargo blocks   *)
(*   and the certificates are the sets                                       *)
(*   tr_tensor_diagonal_host_cargo_cargo_block s and                         *)
(*   tr_tensor_diagonal_host_cargo_Cert s (capital C;                        *)
(*   tr_tensor_diagonal_host_cargo_cert s x p is the certificate of the      *)
(*   blocks x at the pid p); certificates are triples (sort trace,           *)
(*   accumulator block, shift trace). Accumulators and bundles are integers  *)
(*   and (letter, integer) pairs, with codecs                                *)
(*   tr_tensor_diagonal_host_cargo_acc_codec,                                *)
(*   tr_tensor_diagonal_host_cargo_bundle_codec.                             *)
(* - tr_tensor_diagonal_host_cargo_running and                               *)
(*   tr_tensor_diagonal_host_cargo_totals are integers (the bound of the     *)
(*   accumulators is TR_TENSOR_DIAGONAL_HOST_CARGO_RUNNING_BOUND);           *)
(*   tr_tensor_diagonal_host_cargo_totals and the traces are RESTRICTION-ed  *)
(*   to the typed positions, so that tr_tensor_diagonal_host_cargo_cert      *)
(*   lies in the certificate codec domain                                    *)
(*   (TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_IN).                                *)
(* - TR_TENSOR_DIAGONAL_HOST_CARGO_STEPS_IFF and                             *)
(*   TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_IFF assume the typing of the blocks *)
(*   (letters) and of the certificates (members of                           *)
(*   tr_tensor_diagonal_host_cargo_Cert s at the pids); equalities of        *)
(*   functions on positions and on pids are pointwise on the typed           *)
(*   arguments.                                                              *)
(* - TR_TENSOR_DIAGONAL_HOST_SUM_FLATTEN is stated for integer sums.         *)
(* - The complexity bounds have the hypothesis tr_tensor_diagonal_scale s.   *)
(*   Tests take an explicit situation carrier U (tr_tensor_diagonal_bit w U  *)
(*   S k P) and the typing of the decoded values on U.                       *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_host_network.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Labels, boxes, addresses, amounts, letters.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_span = new_definition
 `tr_tensor_diagonal_host_span s = tr_tensor_diagonal_scale_B s (10 EXP 610)`;;

let tr_tensor_diagonal_host_ch = new_definition
 `tr_tensor_diagonal_host_ch s =
    (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 20) * tr_tensor_diagonal_scale_T s`;;

let TR_TENSOR_DIAGONAL_HOST_POW_CH = prove
 (`!s. 2 EXP tr_tensor_diagonal_host_ch s =
       tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 20)`,
  REWRITE_TAC[tr_tensor_diagonal_host_ch; tr_tensor_diagonal_scale_B]);;

let tr_tensor_diagonal_host_label_codec = new_definition
 `tr_tensor_diagonal_host_label_codec s =
    tr_tensor_diagonal_codec_word {i:num | i < tr_tensor_diagonal_host_span s}`;;

let tr_tensor_diagonal_host_box_codec = new_definition
 `tr_tensor_diagonal_host_box_codec s =
    tr_tensor_diagonal_codec_prod tr_tensor_diagonal_codec_bool (tr_tensor_diagonal_host_label_codec s)`;;

let tr_tensor_diagonal_host_addr_codec = new_definition
 `tr_tensor_diagonal_host_addr_codec s =
    tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_host_box_codec s)
      (tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_codec_fin 3) (tr_tensor_diagonal_scale_pid_codec s))`;;

let tr_tensor_diagonal_host_amt_codec = new_definition
 `tr_tensor_diagonal_host_amt_codec s = tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_host_span s)`;;

let tr_tensor_diagonal_host_letter = new_definition
 `tr_tensor_diagonal_host_letter s =
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) CROSS
    tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s)`;;

let tr_tensor_diagonal_host_letter_codec = new_definition
 `tr_tensor_diagonal_host_letter_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_addr_codec s) (tr_tensor_diagonal_host_amt_codec s)`;;

let TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_addr_codec s)`,
  SIMP_TAC[tr_tensor_diagonal_host_addr_codec; tr_tensor_diagonal_host_box_codec;
           tr_tensor_diagonal_host_label_codec; tr_tensor_diagonal_scale_pid_codec;
           TR_TENSOR_DIAGONAL_CODEC_SUM; TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_BOOL;
           TR_TENSOR_DIAGONAL_CODEC_WORD; TR_TENSOR_DIAGONAL_CODEC_FIN; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_amt_codec s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_amt_codec; TR_TENSOR_DIAGONAL_CODEC_SIGNED]);;

let TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_letter_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_letter_codec s) = tr_tensor_diagonal_host_letter s`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_letter_codec; tr_tensor_diagonal_host_letter;
    TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK;
    TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK; tr_tensor_diagonal_codec_prod;
    tr_tensor_diagonal_codec_dom]);;

let tr_tensor_diagonal_host_threshold = new_definition
 `tr_tensor_diagonal_host_threshold (d:bool#(num->bool)+num+(num->bool)) =
    tr_tensor_diagonal_sum_elim FST (\u:num+(num->bool). F) d`;;

let tr_tensor_diagonal_host_limit = new_definition
 `tr_tensor_diagonal_host_limit (d:bool#(num->bool)+num+(num->bool)) =
    if tr_tensor_diagonal_host_threshold d then &1 else &0:int`;;

let TR_TENSOR_DIAGONAL_HOST_LIMIT_NONNEG = prove
 (`!d:bool#(num->bool)+num+(num->bool). &0 <= tr_tensor_diagonal_host_limit d`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_limit] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_POS]);;

let TR_TENSOR_DIAGONAL_HOST_LIMIT_SMALL = prove
 (`!d:bool#(num->bool)+num+(num->bool). abs (tr_tensor_diagonal_host_limit d) <= &1`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_limit]);;

let tr_tensor_diagonal_host_charge = new_definition
 `tr_tensor_diagonal_host_charge (l:(bool#(num->bool)+num+(num->bool))#int) d =
    tr_tensor_diagonal_post_at (FST l) (SND l) d`;;

let TR_TENSOR_DIAGONAL_HOST_CHARGE_SELF = prove
 (`!l:(bool#(num->bool)+num+(num->bool))#int. tr_tensor_diagonal_host_charge l (FST l) = SND l`,
  REWRITE_TAC[tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY]);;

let TR_TENSOR_DIAGONAL_HOST_CHARGE_EQ_ZERO = prove
 (`!(l:(bool#(num->bool)+num+(num->bool))#int) d. ~(d = FST l) ==> tr_tensor_diagonal_host_charge l d = &0`,
  SIMP_TAC[tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY]);;

let tr_tensor_diagonal_host_fits = new_definition
 `tr_tensor_diagonal_host_fits s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) <=>
    !d. d IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s)
        ==> isum (tr_tensor_diagonal_scale_pid s)
              (\p. isum {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                     (\i. tr_tensor_diagonal_host_charge (x p i) d)) <=
            tr_tensor_diagonal_host_limit d`;;

(* The order of letters: lexicographic in the                                *)
(* tr_tensor_diagonal_codec_enc_nat values of address and amount, ties       *)
(* broken by a fixed well-order of the type, so that the relation is a       *)
(* linear order on the whole type (the hypotheses of the sorter lemmas of    *)
(* Tensor/tr_tensor_diagonal_host_network.ml); ties never occur between      *)
(* letters (TR_TENSOR_DIAGONAL_HOST_LETTER_LE_RANK).                         *)
let tr_tensor_diagonal_host_letter_tiebreak = new_definition
 `tr_tensor_diagonal_host_letter_tiebreak =
    @w:(bool#(num->bool)+num+(num->bool))#int->(bool#(num->bool)+num+(num->bool))#int->bool.
       woset w /\ fld w = UNIV`;;

let tr_tensor_diagonal_host_letter_le = new_definition
 `tr_tensor_diagonal_host_letter_le s (l:(bool#(num->bool)+num+(num->bool))#int) m <=>
    tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST l) <
    tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST m) \/
    (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST l) =
     tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST m) /\
     (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND l) <
      tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND m) \/
      (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND l) =
       tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND m) /\
       tr_tensor_diagonal_host_letter_tiebreak l m)))`;;

let TR_TENSOR_DIAGONAL_HOST_TIEBREAK = prove
 (`(!l. tr_tensor_diagonal_host_letter_tiebreak l l) /\
   (!l m n. tr_tensor_diagonal_host_letter_tiebreak l m /\ tr_tensor_diagonal_host_letter_tiebreak m n
            ==> tr_tensor_diagonal_host_letter_tiebreak l n) /\
   (!l m. tr_tensor_diagonal_host_letter_tiebreak l m /\ tr_tensor_diagonal_host_letter_tiebreak m l ==> l = m) /\
   (!l m. tr_tensor_diagonal_host_letter_tiebreak l m \/ tr_tensor_diagonal_host_letter_tiebreak m l)`,
  MP_TAC(ISPEC `(:(bool#(num->bool)+num+(num->bool))#int)` WO) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_letter_tiebreak; woset]);;

let TR_TENSOR_DIAGONAL_HOST_LEX3 = prove
 (`!(ea:A->num) (em:A->num) (tb:A->A->bool).
     (!l m n. tb l m /\ tb m n ==> tb l n) /\ (!l m. tb l m /\ tb m l ==> l = m) /\
     (!l m. tb l m \/ tb m l)
     ==> (!l m. (ea l < ea m \/ (ea l = ea m /\ (em l < em m \/ (em l = em m /\ tb l m)))) \/
                (ea m < ea l \/ (ea m = ea l /\ (em m < em l \/ (em m = em l /\ tb m l))))) /\
         (!l m n. (ea l < ea m \/ (ea l = ea m /\ (em l < em m \/ (em l = em m /\ tb l m)))) /\
                  (ea m < ea n \/ (ea m = ea n /\ (em m < em n \/ (em m = em n /\ tb m n))))
                  ==> (ea l < ea n \/ (ea l = ea n /\ (em l < em n \/ (em l = em n /\ tb l n))))) /\
         (!l m. (ea l < ea m \/ (ea l = ea m /\ (em l < em m \/ (em l = em m /\ tb l m)))) /\
                (ea m < ea l \/ (ea m = ea l /\ (em m < em l \/ (em m = em l /\ tb m l))))
                ==> l = m)`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_LETTER_LE_ORDER = prove
 (`!s. (!l m. tr_tensor_diagonal_host_letter_le s l m \/ tr_tensor_diagonal_host_letter_le s m l) /\
       (!l m n. tr_tensor_diagonal_host_letter_le s l m /\ tr_tensor_diagonal_host_letter_le s m n
                ==> tr_tensor_diagonal_host_letter_le s l n) /\
       (!l m. tr_tensor_diagonal_host_letter_le s l m /\ tr_tensor_diagonal_host_letter_le s m l ==> l = m)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_letter_le] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_LEX3 THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_TIEBREAK]);;

let TR_TENSOR_DIAGONAL_HOST_ENC_INJ = prove
 (`!s. (!a b. a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) /\
              b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) /\
              tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) a =
              tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) b ==> a = b) /\
       (!a b. a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s) /\
              b IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_amt_codec s) /\
              tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) a =
              tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) b ==> a = b)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_ENC_NAT; TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK;
    TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK]);;

let TR_TENSOR_DIAGONAL_HOST_LETTER_LE_RANK = prove
 (`!s l m.
     l IN tr_tensor_diagonal_host_letter s /\ m IN tr_tensor_diagonal_host_letter s
     ==> (tr_tensor_diagonal_host_letter_le s l m <=>
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST l) <
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST m) \/
          (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST l) =
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST m) /\
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND l) <=
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND m)))`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_host_letter; IN_CROSS; tr_tensor_diagonal_host_letter_le] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_TIEBREAK;
    TR_TENSOR_DIAGONAL_HOST_ENC_INJ]);;

let TR_TENSOR_DIAGONAL_HOST_LETTER_ADDR_MIDDLE = prove
 (`!s l m n.
     l IN tr_tensor_diagonal_host_letter s /\ m IN tr_tensor_diagonal_host_letter s /\
     n IN tr_tensor_diagonal_host_letter s /\
     tr_tensor_diagonal_host_letter_le s l m /\ tr_tensor_diagonal_host_letter_le s m n /\ FST l = FST n
     ==> FST l = FST m`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_LE_RANK; tr_tensor_diagonal_host_letter;
    IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_HOST_ENC_INJ]);;

let TR_TENSOR_DIAGONAL_HOST_PID_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_pid s)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (tr_tensor_diagonal_host_unsite s) {n:num | n < 2 EXP tr_tensor_diagonal_scale_L s}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE]);;

let TR_TENSOR_DIAGONAL_HOST_SUM_FLATTEN = prove
 (`!s h (x:(num->bool)->num->A) (f:A->int).
     isum {j:num | j < 2 EXP (tr_tensor_diagonal_scale_L s + h)} (\j. f (tr_tensor_diagonal_host_flatten s h x j)) =
     isum (tr_tensor_diagonal_scale_pid s) (\p. isum {i:num | i < 2 EXP h} (\i. f (x p i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `{i:num | i < 2 EXP h}`;
                 `\z:(num->bool)#num. (f:A->int) ((x:(num->bool)->num->A) (FST z) (SND z))`]
    TR_TENSOR_DIAGONAL_HOST_ISUM_CROSS) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PID_FINITE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_EQ_GENERAL THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SLOT; BIJ; INJ; SURJ; IN_CROSS;
    TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT]);;

(* ------------------------------------------------------------------------- *)
(* Accumulators, segments and the running sums.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_cargo_b = new_definition
 `tr_tensor_diagonal_host_cargo_b s = tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_ch s`;;

let tr_tensor_diagonal_host_cargo_acc_bits = new_definition
 `tr_tensor_diagonal_host_cargo_acc_bits s = tr_tensor_diagonal_host_cargo_b s + tr_tensor_diagonal_host_span s`;;

let tr_tensor_diagonal_host_cargo_acc_codec = new_definition
 `tr_tensor_diagonal_host_cargo_acc_codec s = tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`;;

let tr_tensor_diagonal_host_cargo_bundle_codec = new_definition
 `tr_tensor_diagonal_host_cargo_bundle_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_letter_codec s) (tr_tensor_diagonal_host_cargo_acc_codec s)`;;

let tr_tensor_diagonal_host_cargo_cut = new_definition
 `tr_tensor_diagonal_host_cargo_cut (i:num) (l:(bool#(num->bool)+num+(num->bool))#int)
     (m:(bool#(num->bool)+num+(num->bool))#int) <=>
    i = 0 \/ ~(FST l = FST m)`;;

let tr_tensor_diagonal_host_cargo_step = new_definition
 `tr_tensor_diagonal_host_cargo_step (i:num) (cr:((bool#(num->bool)+num+(num->bool))#int)#int)
     (bf:((bool#(num->bool)+num+(num->bool))#int)#int) <=>
    SND cr = SND (FST cr) + (if tr_tensor_diagonal_host_cargo_cut i (FST cr) (FST bf) then &0 else SND bf) /\
    (tr_tensor_diagonal_host_cargo_cut i (FST cr) (FST bf)
     ==> SND bf <= tr_tensor_diagonal_host_limit (FST (FST bf)))`;;

let tr_tensor_diagonal_host_cargo_running = new_definition
 `tr_tensor_diagonal_host_cargo_running s (a:num->(bool#(num->bool)+num+(num->bool))#int) i =
    isum {j:num | j < 2 EXP tr_tensor_diagonal_host_cargo_b s}
      (\j. if j <= i then tr_tensor_diagonal_host_charge (a j) (FST (a i)) else &0)`;;

let TR_TENSOR_DIAGONAL_HOST_CARGO_RUNNING_BOUND = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) i.
     (!j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> a j IN tr_tensor_diagonal_host_letter s)
     ==> tr_tensor_diagonal_host_cargo_running s a i IN
         tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_running; tr_tensor_diagonal_signed; IN_ELIM_THM;
              tr_tensor_diagonal_host_cargo_acc_bits] THEN
  TRANS_TAC INT_LE_TRANS `(&(CARD {j:num | j < 2 EXP tr_tensor_diagonal_host_cargo_b s}) * &2 pow
    tr_tensor_diagonal_host_span s):int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_ABS_BOUND THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_charge; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
    REPEAT COND_CASES_TAC THEN
    SIMP_TAC[INT_ABS_NUM; INT_POW_LE; INT_POS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_letter;
      IN_CROSS_FST_SND; tr_tensor_diagonal_host_amt_codec; tr_tensor_diagonal_codec_signed;
      tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_signed; IN_ELIM_THM];
    REWRITE_TAC[CARD_NUMSEG_LT; INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_LE; EXP_ADD; LE_REFL]]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_PREV = prove
 (`!n i. 0 < n /\ i < n
         ==> tr_tensor_diagonal_host_prev n i < n /\
             (~(i = 0) ==> tr_tensor_diagonal_host_prev n i = i - 1) /\
             (i = 0 ==> tr_tensor_diagonal_host_prev n i = n - 1)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_prev]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_RESET_LEFT = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) i j.
     (!j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> a j IN tr_tensor_diagonal_host_letter s) /\
     (!i j. i <= j /\ j < 2 EXP tr_tensor_diagonal_host_cargo_b s
            ==> tr_tensor_diagonal_host_letter_le s (a i) (a j)) /\
     i < 2 EXP tr_tensor_diagonal_host_cargo_b s /\
     tr_tensor_diagonal_host_cargo_cut i (a i) (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i)) /\
     j < i
     ==> ~(FST (a i) = FST (a j))`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_cut; tr_tensor_diagonal_host_prev] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_ADDR_MIDDLE]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_RECURRENCE = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) i.
     (!j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> a j IN tr_tensor_diagonal_host_letter s) /\
     (!i j. i <= j /\ j < 2 EXP tr_tensor_diagonal_host_cargo_b s
            ==> tr_tensor_diagonal_host_letter_le s (a i) (a j)) /\
     i < 2 EXP tr_tensor_diagonal_host_cargo_b s
     ==> tr_tensor_diagonal_host_cargo_running s a i =
         SND (a i) +
         (if tr_tensor_diagonal_host_cargo_cut i (a i) (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))
          then &0 else tr_tensor_diagonal_host_cargo_running s a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2 EXP tr_tensor_diagonal_host_cargo_b s`; `i:num`] TR_TENSOR_DIAGONAL_HOST_CARGO_PREV) THEN
  ASM_REWRITE_TAC[EXP_LT_0; ARITH_EQ] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [tr_tensor_diagonal_host_cargo_running] THEN
  SUBGOAL_THEN
   `!j. (if j <= i then tr_tensor_diagonal_host_charge ((a:num->(bool#(num->bool)+num+(num->bool))#int) j) (FST (a i)) else &0) =
        (if j = i then tr_tensor_diagonal_host_charge (a i) (FST (a i)) else &0) +
        (if j < i then tr_tensor_diagonal_host_charge (a j) (FST (a i)) else &0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_ADD; FINITE_NUMSEG_LT; ISUM_DELTA; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_HOST_CHARGE_SELF] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[ISUM_EQ_0; TR_TENSOR_DIAGONAL_HOST_CHARGE_EQ_ZERO;
    TR_TENSOR_DIAGONAL_HOST_CARGO_RESET_LEFT; tr_tensor_diagonal_host_cargo_cut;
    tr_tensor_diagonal_host_cargo_running; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TOTAL_AT_CUT = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) i.
     (!j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> a j IN tr_tensor_diagonal_host_letter s) /\
     (!i j. i <= j /\ j < 2 EXP tr_tensor_diagonal_host_cargo_b s
            ==> tr_tensor_diagonal_host_letter_le s (a i) (a j)) /\
     i < 2 EXP tr_tensor_diagonal_host_cargo_b s /\
     tr_tensor_diagonal_host_cargo_cut i (a i) (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))
     ==> tr_tensor_diagonal_host_cargo_running s a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i) =
         isum {j:num | j < 2 EXP tr_tensor_diagonal_host_cargo_b s}
           (\j. tr_tensor_diagonal_host_charge (a j)
                  (FST (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_cargo_running] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CHARGE_EQ_ZERO THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `(a:num->(bool#(num->bool)+num+(num->bool))#int) (i -
    1)`;
                `(a:num->(bool#(num->bool)+num+(num->bool))#int) i`;
                `(a:num->(bool#(num->bool)+num+(num->bool))#int) j`]
    TR_TENSOR_DIAGONAL_HOST_LETTER_ADDR_MIDDLE) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_cargo_cut; tr_tensor_diagonal_host_prev]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_EXISTS_CUT = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) d j0.
     j0 < 2 EXP tr_tensor_diagonal_host_cargo_b s /\ d = FST (a j0)
     ==> ?i. i < 2 EXP tr_tensor_diagonal_host_cargo_b s /\
             tr_tensor_diagonal_host_cargo_cut i (a i) (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i)) /\
             d = FST (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `\j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s /\
                    FST ((a:num->(bool#(num->bool)+num+(num->bool))#int) j0) = FST (a j)` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (r ==> s) ==> ((p /\ q <=> r) ==> s)`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jm:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  ASM_CASES_TAC `jm + 1 < 2 EXP tr_tensor_diagonal_host_cargo_b s` THENL
   [EXISTS_TAC `jm + 1` THEN
    ASM_SMT_TAC[tr_tensor_diagonal_host_prev; tr_tensor_diagonal_host_cargo_cut];
    EXISTS_TAC `0` THEN
    ASM_SMT_TAC[tr_tensor_diagonal_host_prev; tr_tensor_diagonal_host_cargo_cut]]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_STEPS_IFF = prove
 (`!s (a:num->(bool#(num->bool)+num+(num->bool))#int) z.
     (!j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> a j IN tr_tensor_diagonal_host_letter s) /\
     (!i j. i <= j /\ j < 2 EXP tr_tensor_diagonal_host_cargo_b s
            ==> tr_tensor_diagonal_host_letter_le s (a i) (a j))
     ==> ((!i. i < 2 EXP tr_tensor_diagonal_host_cargo_b s
               ==> tr_tensor_diagonal_host_cargo_step i (a i,z i)
                     (a (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i),
                      z (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) i))) <=>
          (!i. i < 2 EXP tr_tensor_diagonal_host_cargo_b s ==> z i = tr_tensor_diagonal_host_cargo_running s a i) /\
          (!d. d IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s)
               ==> isum {i:num | i < 2 EXP tr_tensor_diagonal_host_cargo_b s}
                     (\i. tr_tensor_diagonal_host_charge (a i) d) <= tr_tensor_diagonal_host_limit d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_step] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "st") THEN
    SUBGOAL_THEN `!i. i < (2 EXP tr_tensor_diagonal_host_cargo_b s) ==> (z:num->int) i = tr_tensor_diagonal_host_cargo_running s a i`
      (LABEL_TAC "z") THENL
     [MATCH_MP_TAC num_WF THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_RECURRENCE;
       tr_tensor_diagonal_host_cargo_cut; TR_TENSOR_DIAGONAL_HOST_CARGO_PREV];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `d:bool#(num->bool)+num+(num->bool)` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?j. j < (2 EXP tr_tensor_diagonal_host_cargo_b s) /\ d = FST ((a:num->(bool#(num->bool)+num+(num->bool))#int) j)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `a:num->(bool#(num->bool)+num+(num->bool))#int`;
        `FST ((a:num->(bool#(num->bool)+num+(num->bool))#int) j0)`; `j0:num`]
        TR_TENSOR_DIAGONAL_HOST_CARGO_EXISTS_CUT) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_TOTAL_AT_CUT; TR_TENSOR_DIAGONAL_HOST_CARGO_PREV];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LIMIT_NONNEG; ISUM_EQ_0;
        TR_TENSOR_DIAGONAL_HOST_CHARGE_EQ_ZERO]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_RECURRENCE;
      TR_TENSOR_DIAGONAL_HOST_CARGO_TOTAL_AT_CUT; tr_tensor_diagonal_host_letter;
      IN_CROSS_FST_SND; TR_TENSOR_DIAGONAL_HOST_CARGO_PREV]]);;

(* ------------------------------------------------------------------------- *)
(* The certificate.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_cargo_sort_net = new_definition
 `tr_tensor_diagonal_host_cargo_sort_net s =
    tr_tensor_diagonal_host_sorter (tr_tensor_diagonal_host_letter_le s) (tr_tensor_diagonal_host_cargo_b s)`;;

let tr_tensor_diagonal_host_cargo_shift_net = new_definition
 `tr_tensor_diagonal_host_cargo_shift_net s =
    (tr_tensor_diagonal_host_shift (tr_tensor_diagonal_host_cargo_b s)
     :(((bool#(num->bool)+num+(num->bool))#int)#int)tr_tensor_diagonal_host_net)`;;

let tr_tensor_diagonal_host_cargo_cargo_block = new_definition
 `tr_tensor_diagonal_host_cargo_cargo_block s =
    cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s} (\i. tr_tensor_diagonal_host_letter s)`;;

let tr_tensor_diagonal_host_cargo_cert_codec = new_definition
 `tr_tensor_diagonal_host_cargo_cert_codec s =
    tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_ch s)
         (tr_tensor_diagonal_host_cargo_sort_net s) (tr_tensor_diagonal_host_letter_codec s))
      (tr_tensor_diagonal_codec_prod
         (tr_tensor_diagonal_host_block_codec (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_acc_codec s))
         (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_ch s)
            (tr_tensor_diagonal_host_cargo_shift_net s) (tr_tensor_diagonal_host_cargo_bundle_codec s)))`;;

let tr_tensor_diagonal_host_cargo_Cert = new_definition
 `tr_tensor_diagonal_host_cargo_Cert s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_cert_codec s)`;;

let tr_tensor_diagonal_host_cargo_bundle = new_definition
 `tr_tensor_diagonal_host_cargo_bundle s (t:num->num->(bool#(num->bool)+num+(num->bool))#int) (z:num->int) =
    \i. (tr_tensor_diagonal_host_net_last (tr_tensor_diagonal_host_cargo_sort_net s) t i, z i)`;;

let tr_tensor_diagonal_host_cargo_check = new_definition
 `tr_tensor_diagonal_host_cargo_check s p (x:num->(bool#(num->bool)+num+(num->bool))#int)
     (v:num option->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                    (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) <=>
    tr_tensor_diagonal_host_net_check s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s)
      p x (\d. FST (v d)) /\
    tr_tensor_diagonal_host_net_check s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_shift_net s)
      p (tr_tensor_diagonal_host_cargo_bundle s (FST (v NONE)) (FST (SND (v NONE)))) (\d. SND (SND (v d))) /\
    (!i. i < 2 EXP tr_tensor_diagonal_host_ch s
         ==> tr_tensor_diagonal_host_cargo_step (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i))
               (tr_tensor_diagonal_host_cargo_bundle s (FST (v NONE)) (FST (SND (v NONE))) i)
               (tr_tensor_diagonal_host_net_last (tr_tensor_diagonal_host_cargo_shift_net s) (SND (SND (v NONE))) i))`;;

let tr_tensor_diagonal_host_cargo_sorted = new_definition
 `tr_tensor_diagonal_host_cargo_sorted s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) =
    tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_cargo_sort_net s)
      (tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) x)`;;

let tr_tensor_diagonal_host_cargo_totals = new_definition
 `tr_tensor_diagonal_host_cargo_totals s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) p =
    RESTRICTION {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
      (\i. tr_tensor_diagonal_host_cargo_running s (tr_tensor_diagonal_host_cargo_sorted s x)
             (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i)))`;;

let tr_tensor_diagonal_host_cargo_message = new_definition
 `tr_tensor_diagonal_host_cargo_message s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int)
     (z:(num->bool)->num->int) p =
    tr_tensor_diagonal_host_cargo_bundle s
      (tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s) x p)
      (z p)`;;

let tr_tensor_diagonal_host_cargo_cert = new_definition
 `tr_tensor_diagonal_host_cargo_cert s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) p =
    (tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s) x p,
     tr_tensor_diagonal_host_cargo_totals s x p,
     tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_shift_net s)
       (tr_tensor_diagonal_host_cargo_message s x (tr_tensor_diagonal_host_cargo_totals s x)) p)`;;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FITS_SORTED = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int).
     (!d. d IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s)
          ==> isum {i:num | i < 2 EXP tr_tensor_diagonal_host_cargo_b s}
                (\i. tr_tensor_diagonal_host_charge (tr_tensor_diagonal_host_cargo_sorted s x i) d) <=
              tr_tensor_diagonal_host_limit d) <=>
     tr_tensor_diagonal_host_fits s x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_fits] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_sorted; tr_tensor_diagonal_host_cargo_sort_net] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_letter_le s`; `tr_tensor_diagonal_host_cargo_b s`;
    `tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s)
       (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int)`;
    `\l:(bool#(num->bool)+num+(num->bool))#int. tr_tensor_diagonal_host_charge l d`]
    TR_TENSOR_DIAGONAL_HOST_SORTER_SUM) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_LE_ORDER] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_ch s`;
    `x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int`;
    `\l:(bool#(num->bool)+num+(num->bool))#int. tr_tensor_diagonal_host_charge l d`]
    TR_TENSOR_DIAGONAL_HOST_SUM_FLATTEN) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_b]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_cargo_acc_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_acc_codec s) =
       tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_host_cargo_bundle_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_bundle_codec s) =
       tr_tensor_diagonal_host_letter s CROSS tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_cargo_acc_codec; tr_tensor_diagonal_host_cargo_bundle_codec;
    TR_TENSOR_DIAGONAL_CODEC_SIGNED; tr_tensor_diagonal_codec_signed; tr_tensor_diagonal_codec_dom;
    TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC;
    tr_tensor_diagonal_codec_prod]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_PROD_DOM = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(D->bool)#(C->D->bool)).
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c d) =
     tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d`,
  REWRITE_TAC[tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_dom]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_NET_RUN_IN = prove
 (`!b (N:(A)tr_tensor_diagonal_host_net) (X:A->bool) x.
     tr_tensor_diagonal_host_net b N /\
     (!t i u v. tr_tensor_diagonal_host_net_upd N t i u v = u \/ tr_tensor_diagonal_host_net_upd N t i u v = v) /\
     (!i. i < 2 EXP b ==> x i IN X)
     ==> !t i. t <= tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP b
               ==> tr_tensor_diagonal_host_net_run N x t i IN X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_net] THEN STRIP_TAC THEN
  INDUCT_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_BATCHER_PARTNER_LT]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FLATTEN_IN = prove
 (`!s h (x:(num->bool)->num->A) X.
     (!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP h ==> x p i IN X)
     ==> !j. tr_tensor_diagonal_host_flatten s h x j IN X`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_flatten; TR_TENSOR_DIAGONAL_HOST_SITE; MOD_LT_EQ; EXP_EQ_0;
    ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SORTED_IN = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int).
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s)
     ==> !j. j < 2 EXP tr_tensor_diagonal_host_cargo_b s
             ==> tr_tensor_diagonal_host_cargo_sorted s x j IN tr_tensor_diagonal_host_letter s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_sorted; tr_tensor_diagonal_host_net_output] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_cargo_b s`; `tr_tensor_diagonal_host_cargo_sort_net s`;
    `tr_tensor_diagonal_host_letter s`;
    `tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s)
       (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int)`]
    TR_TENSOR_DIAGONAL_HOST_CARGO_NET_RUN_IN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_sort_net; TR_TENSOR_DIAGONAL_HOST_SORTER_NET;
                TR_TENSOR_DIAGONAL_HOST_SORTER_UPD] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_FLATTEN_IN; tr_tensor_diagonal_host_cargo_cargo_block;
      IN_CARTESIAN_PRODUCT];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_MESSAGE_IN = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) p i.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP tr_tensor_diagonal_host_ch s
     ==> tr_tensor_diagonal_host_cargo_message s x (tr_tensor_diagonal_host_cargo_totals s x) p i IN
         tr_tensor_diagonal_host_letter s CROSS tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_CARGO_SORTED_IN) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_cargo_message; tr_tensor_diagonal_host_cargo_bundle;
    IN_CROSS; TR_TENSOR_DIAGONAL_HOST_NET_LAST_TRACE; GSYM tr_tensor_diagonal_host_cargo_sorted;
    tr_tensor_diagonal_host_cargo_b; TR_TENSOR_DIAGONAL_HOST_SLOT_LT;
    tr_tensor_diagonal_host_cargo_totals; RESTRICTION; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_HOST_CARGO_RUNNING_BOUND]);;

(* The trace of a network whose update keeps one of its arguments is typed  *)
(* as its input blocks are.                                                  *)

let TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_IN = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) (X:A->bool) x p.
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N /\
     (!t i u v. tr_tensor_diagonal_host_net_upd N t i u v = u \/
                tr_tensor_diagonal_host_net_upd N t i u v = v) /\
     (!q j. q IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP h ==> x q j IN X)
     ==> tr_tensor_diagonal_host_net_trace s h N x p IN
         cartesian_product {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
           (\t. cartesian_product {i:num | i < 2 EXP h} (\i. X))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_trace; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_diagonal_scale_L s + h`; `N:(A)tr_tensor_diagonal_host_net`; `X:A->bool`;
    `tr_tensor_diagonal_host_flatten s h (x:(num->bool)->num->A)`]
   TR_TENSOR_DIAGONAL_HOST_CARGO_NET_RUN_IN) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_FLATTEN_IN; TR_TENSOR_DIAGONAL_HOST_SLOT_LT;
               ARITH_RULE `t < d + 1 ==> t <= d`]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK = prove
 (`!s. tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_ch s)
         (tr_tensor_diagonal_host_cargo_sort_net s) /\
       tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_ch s)
         (tr_tensor_diagonal_host_cargo_shift_net s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_sort_net; tr_tensor_diagonal_host_cargo_shift_net;
              tr_tensor_diagonal_host_cargo_b; TR_TENSOR_DIAGONAL_HOST_SORTER_NET;
              TR_TENSOR_DIAGONAL_HOST_SHIFT_NET]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_IN = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) p.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_cargo_cert s x p IN tr_tensor_diagonal_host_cargo_Cert s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_CARGO_SORTED_IN) THEN
  SIMP_TAC[tr_tensor_diagonal_host_cargo_Cert; tr_tensor_diagonal_host_cargo_cert_codec;
    tr_tensor_diagonal_host_cargo_cert; TR_TENSOR_DIAGONAL_HOST_CARGO_PROD_DOM; IN_CROSS;
    TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
    TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_IN THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK; tr_tensor_diagonal_host_cargo_sort_net;
      TR_TENSOR_DIAGONAL_HOST_SORTER_UPD; tr_tensor_diagonal_host_cargo_cargo_block;
      IN_CARTESIAN_PRODUCT];
    REWRITE_TAC[tr_tensor_diagonal_host_cargo_totals; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_RUNNING_BOUND THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_IN; TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK;
      tr_tensor_diagonal_host_cargo_shift_net; TR_TENSOR_DIAGONAL_HOST_SHIFT_UPD;
      TR_TENSOR_DIAGONAL_HOST_CARGO_MESSAGE_IN]]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_UNSITE = prove
 (`!s h k. k < 2 EXP (tr_tensor_diagonal_scale_L s + h)
           ==> tr_tensor_diagonal_host_slot s h
                 (tr_tensor_diagonal_host_unsite s (k DIV 2 EXP h), k MOD 2 EXP h) = k`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_slot; RDIV_LT_EQ; EXP_ADD;
    TR_TENSOR_DIAGONAL_HOST_SITE]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_FORALL = prove
 (`!s h P. (!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP h ==> P (tr_tensor_diagonal_host_slot s h (p,i))) <=>
           (!k. k < 2 EXP (tr_tensor_diagonal_scale_L s + h) ==> P k)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE; EXP_EQ_0; TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_UNSITE;
    TR_TENSOR_DIAGONAL_HOST_SLOT_LT]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_MESSAGE_APPLY = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) z p i.
     i < 2 EXP tr_tensor_diagonal_host_ch s
     ==> tr_tensor_diagonal_host_cargo_message s x z p i =
         (tr_tensor_diagonal_host_cargo_sorted s x
            (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i)), z p i)`,
  SIMP_TAC[tr_tensor_diagonal_host_cargo_message; tr_tensor_diagonal_host_cargo_bundle;
           TR_TENSOR_DIAGONAL_HOST_NET_LAST_TRACE; tr_tensor_diagonal_host_cargo_sorted]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FLATTEN_MESSAGE = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) z k.
     k < 2 EXP tr_tensor_diagonal_host_cargo_b s
     ==> tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_message s x z) k =
         (tr_tensor_diagonal_host_cargo_sorted s x k,
          tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) z k)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_flatten; TR_TENSOR_DIAGONAL_HOST_CARGO_MESSAGE_APPLY;
    MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_UNSITE;
    tr_tensor_diagonal_host_cargo_b]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_PASS_IFF = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) (z:(num->bool)->num->int).
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     (!p. p IN tr_tensor_diagonal_scale_pid s
          ==> z p IN cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                       (\i. tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)))
     ==> ((!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP tr_tensor_diagonal_host_ch s
                 ==> tr_tensor_diagonal_host_cargo_step
                       (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i))
                       (tr_tensor_diagonal_host_cargo_message s x z p i)
                       (tr_tensor_diagonal_host_net_last (tr_tensor_diagonal_host_cargo_shift_net s)
                          (tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s)
                             (tr_tensor_diagonal_host_cargo_shift_net s)
                             (tr_tensor_diagonal_host_cargo_message s x z) p) i)) <=>
          (!p. p IN tr_tensor_diagonal_scale_pid s ==> z p = tr_tensor_diagonal_host_cargo_totals s x p) /\
          tr_tensor_diagonal_host_fits s x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_CARGO_SORTED_IN) THEN
  SUBGOAL_THEN
   `!i j. i <= j /\ j < 2 EXP tr_tensor_diagonal_host_cargo_b s
          ==> tr_tensor_diagonal_host_letter_le s (tr_tensor_diagonal_host_cargo_sorted s x i)
                (tr_tensor_diagonal_host_cargo_sorted s x j)` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_sorted; tr_tensor_diagonal_host_cargo_sort_net] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SORTER_MONOTONE THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_LE_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP tr_tensor_diagonal_host_ch s
           ==> tr_tensor_diagonal_host_cargo_step
                 (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i))
                 (tr_tensor_diagonal_host_cargo_message s x z p i)
                 (tr_tensor_diagonal_host_net_last (tr_tensor_diagonal_host_cargo_shift_net s)
                    (tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s)
                       (tr_tensor_diagonal_host_cargo_shift_net s)
                       (tr_tensor_diagonal_host_cargo_message s x z) p) i)) <=>
    (!k. k < 2 EXP tr_tensor_diagonal_host_cargo_b s
         ==> tr_tensor_diagonal_host_cargo_step k
               (tr_tensor_diagonal_host_cargo_sorted s x k,
                tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) z k)
               (tr_tensor_diagonal_host_cargo_sorted s x
                  (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) k),
                tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) z
                  (tr_tensor_diagonal_host_prev (2 EXP tr_tensor_diagonal_host_cargo_b s) k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_b; GSYM TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_FORALL] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT;
      TR_TENSOR_DIAGONAL_HOST_NET_LAST_TRACE; tr_tensor_diagonal_host_cargo_shift_net;
      tr_tensor_diagonal_host_cargo_b; TR_TENSOR_DIAGONAL_HOST_SHIFT_OUTPUT;
        TR_TENSOR_DIAGONAL_HOST_SLOT_LT;
      TR_TENSOR_DIAGONAL_HOST_CARGO_FLATTEN_MESSAGE; TR_TENSOR_DIAGONAL_HOST_CARGO_PREV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_cargo_sorted s
      (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int)`;
    `tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) (z:(num->bool)->num->int)`]
    TR_TENSOR_DIAGONAL_HOST_CARGO_STEPS_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_FITS_SORTED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_b; GSYM TR_TENSOR_DIAGONAL_HOST_CARGO_SLOT_FORALL] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC [`{i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}`;
                          `\i:num. tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_host_cargo_totals; RESTRICTION_IN_CARTESIAN_PRODUCT;
       TR_TENSOR_DIAGONAL_HOST_CARGO_RUNNING_BOUND];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_host_cargo_totals; RESTRICTION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT]];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT; tr_tensor_diagonal_host_cargo_totals;
      RESTRICTION; IN_ELIM_THM]]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS = prove
 (`!s v. v IN tr_tensor_diagonal_host_cargo_Cert s <=>
         FST v IN cartesian_product
           {t:num | t < tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_sort_net s) + 1}
           (\t. cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                  (\i. tr_tensor_diagonal_host_letter s)) /\
         FST (SND v) IN cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
           (\i. tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)) /\
         SND (SND v) IN cartesian_product
           {t:num | t < tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_shift_net s) + 1}
           (\t. cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                  (\i. tr_tensor_diagonal_host_letter s CROSS
                       tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_cargo_Cert; tr_tensor_diagonal_host_cargo_cert_codec;
    TR_TENSOR_DIAGONAL_HOST_CARGO_PROD_DOM; IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
    TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_EQ = prove
 (`!d h (X:A->bool) u w.
     u IN cartesian_product {t:num | t < d + 1} (\t. cartesian_product {i:num | i < 2 EXP h} (\i. X)) /\
     w IN cartesian_product {t:num | t < d + 1} (\t. cartesian_product {i:num | i < 2 EXP h} (\i. X)) /\
     (!t i. t <= d /\ i < 2 EXP h ==> u t i = w t i)
     ==> u = w`,
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_CONG = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) y y' p.
     (!q. q IN tr_tensor_diagonal_scale_pid s ==> y q = y' q)
     ==> tr_tensor_diagonal_host_net_trace s h N y p = tr_tensor_diagonal_host_net_trace s h N y' p`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_net_trace; tr_tensor_diagonal_host_flatten;
    TR_TENSOR_DIAGONAL_HOST_SITE]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SORT_TRACE_IN = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) p.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s) x p IN
         cartesian_product
           {t:num | t < tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_sort_net s) + 1}
           (\t. cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                  (\i. tr_tensor_diagonal_host_letter s))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_IN; TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS;
    tr_tensor_diagonal_host_cargo_cert]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SHIFT_TRACE_IN = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) z p.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     (!p. p IN tr_tensor_diagonal_scale_pid s
          ==> z p IN cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                       (\i. tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s))) /\
     p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_shift_net s)
           (tr_tensor_diagonal_host_cargo_message s x z) p IN
         cartesian_product
           {t:num | t < tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_shift_net s) + 1}
           (\t. cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                  (\i. tr_tensor_diagonal_host_letter s CROSS
                       tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_SORTED_IN; TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_IN;
    TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK; tr_tensor_diagonal_host_cargo_shift_net;
    TR_TENSOR_DIAGONAL_HOST_SHIFT_UPD; TR_TENSOR_DIAGONAL_HOST_CARGO_MESSAGE_APPLY; IN_CROSS;
    tr_tensor_diagonal_host_cargo_b; TR_TENSOR_DIAGONAL_HOST_SLOT_LT; IN_CARTESIAN_PRODUCT;
    IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_STAR = prove
 (`!s p (y:num->(bool#(num->bool)+num+(num->bool))#int)
     (v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                     (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)).
     tr_tensor_diagonal_host_cargo_check s p y (tr_tensor_diagonal_host_star s v p) <=>
     tr_tensor_diagonal_host_net_check s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s)
       p y (tr_tensor_diagonal_host_star s (\q. FST (v q)) p) /\
     tr_tensor_diagonal_host_net_check s (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_shift_net s)
       p (tr_tensor_diagonal_host_cargo_bundle s (FST (v p)) (FST (SND (v p))))
       (tr_tensor_diagonal_host_star s (\q. SND (SND (v q))) p) /\
     (!i. i < 2 EXP tr_tensor_diagonal_host_ch s
          ==> tr_tensor_diagonal_host_cargo_step (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p,i))
                (tr_tensor_diagonal_host_cargo_bundle s (FST (v p)) (FST (SND (v p))) i)
                (tr_tensor_diagonal_host_net_last (tr_tensor_diagonal_host_cargo_shift_net s) (SND (SND (v p))) i))`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_check; tr_tensor_diagonal_host_star;
              TR_TENSOR_DIAGONAL_HOST_LOOK_NONE]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TRIPLE_EQ = prove
 (`!(p:A#B#C) a b c. p = (a,b,c) <=> FST p = a /\ FST (SND p) = b /\ SND (SND p) = c`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_IFF = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) v.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> x p IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> v p IN tr_tensor_diagonal_host_cargo_Cert s)
     ==> ((!p. p IN tr_tensor_diagonal_scale_pid s
               ==> tr_tensor_diagonal_host_cargo_check s p (x p) (tr_tensor_diagonal_host_star s v p)) <=>
          (!p. p IN tr_tensor_diagonal_scale_pid s ==> v p = tr_tensor_diagonal_host_cargo_cert s x p) /\
          tr_tensor_diagonal_host_fits s x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_STAR;
    TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`; FORALL_AND_THM] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_ch s`;
    `tr_tensor_diagonal_host_cargo_sort_net s`; `x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int`;
    `\q. FST ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                     (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) q)`]
    TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2") (LABEL_TAC "h3"))) THEN
    SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
                      ==> FST ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                                (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) p) =
                          tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s)
                            (tr_tensor_diagonal_host_cargo_sort_net s) x p` (LABEL_TAC "s1") THENL
     [X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_EQ THEN
      MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_sort_net s)`;
                            `tr_tensor_diagonal_host_ch s`; `tr_tensor_diagonal_host_letter s`] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_SORT_TRACE_IN;
        TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS];
      ALL_TAC] THEN
    ABBREV_TAC `z = \q. FST (SND ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                                    (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) q))` THEN
    SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
                      ==> tr_tensor_diagonal_host_cargo_bundle s (FST ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                                (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) p)) (FST (SND (v p))) =
                          tr_tensor_diagonal_host_cargo_message s x z p` (LABEL_TAC "s2") THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_host_cargo_message];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
                      ==> SND (SND ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                                (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) p)) =
                          tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_ch s)
                            (tr_tensor_diagonal_host_cargo_shift_net s) (tr_tensor_diagonal_host_cargo_message s x z) p`
      (LABEL_TAC "s3") THENL
     [MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_ch s`;
        `tr_tensor_diagonal_host_cargo_shift_net s`; `tr_tensor_diagonal_host_cargo_message s x z`;
        `\q. SND (SND ((v:(num->bool)->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                         (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) q))`]
        TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF) THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK] THEN
      MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> ((a <=> b) ==> c)`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_TAC THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_EQ THEN
        MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_shift_net s)`;
                              `tr_tensor_diagonal_host_ch s`;
                              `tr_tensor_diagonal_host_letter s CROSS
                               tr_tensor_diagonal_signed (tr_tensor_diagonal_host_cargo_acc_bits s)`] THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_SHIFT_TRACE_IN;
          TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS]];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_PASS_IFF; tr_tensor_diagonal_host_cargo_cert;
      TR_TENSOR_DIAGONAL_HOST_CARGO_TRIPLE_EQ; TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_CONG;
      tr_tensor_diagonal_host_cargo_message; TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS];
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "v" th THEN LABEL_TAC "vc"
      (REWRITE_RULE[tr_tensor_diagonal_host_cargo_cert; TR_TENSOR_DIAGONAL_HOST_CARGO_TRIPLE_EQ]
        th))
      ASSUME_TAC) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF; TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK;
      tr_tensor_diagonal_host_cargo_message; TR_TENSOR_DIAGONAL_HOST_CARGO_PASS_IFF;
      TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS]]);;

(* ------------------------------------------------------------------------- *)
(* Complexity.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_FAST_WORD_FIN = prove
 (`!w n. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_word {i:num | i < n}) w n`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_WORD; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_LABEL = prove
 (`!s w. tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_label_codec s) w (tr_tensor_diagonal_host_span s)`,
  REWRITE_TAC[tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_HOST_FAST_WORD_FIN]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_BOX = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_box_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 611))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `1 + tr_tensor_diagonal_host_span s + 1` THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_box_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL;
      TR_TENSOR_DIAGONAL_HOST_FAST_LABEL;
      tr_tensor_diagonal_host_label_codec; TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT];
    REWRITE_TAC[tr_tensor_diagonal_host_span] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_BOX_CODEC_OK = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_box_codec s) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_codec_fin 3)
                                   (tr_tensor_diagonal_scale_pid_codec s))`,
  SIMP_TAC[tr_tensor_diagonal_host_box_codec; tr_tensor_diagonal_host_label_codec; tr_tensor_diagonal_scale_pid_codec;
           TR_TENSOR_DIAGONAL_CODEC_SUM; TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_BOOL;
           TR_TENSOR_DIAGONAL_CODEC_WORD; TR_TENSOR_DIAGONAL_CODEC_FIN; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_CLOG2_3 = prove
 (`tr_tensor_diagonal_clog2 3 <= 2`,
  MATCH_MP_TAC(CONJUNCT2(SPEC `3` TR_TENSOR_DIAGONAL_DSL_CLOG2)) THEN CONV_TAC NUM_REDUCE_CONV);;

let TR_TENSOR_DIAGONAL_HOST_FAST_ADDR = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_addr_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 612))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `3 * (tr_tensor_diagonal_scale_B s (10 EXP 611) +
                   (3 * ((tr_tensor_diagonal_clog2 3 + 3) * 3 + tr_tensor_diagonal_scale_L s) + 5)) + 5` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_addr_codec] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_SUM; TR_TENSOR_DIAGONAL_HOST_BOX_CODEC_OK;
      TR_TENSOR_DIAGONAL_HOST_FAST_BOX; TR_TENSOR_DIAGONAL_CODEC_FIN;
      TR_TENSOR_DIAGONAL_CODEC_FAST_FIN; tr_tensor_diagonal_scale_pid_codec;
      TR_TENSOR_DIAGONAL_HOST_FAST_WORD_FIN; TR_TENSOR_DIAGONAL_CODEC_WORD; FINITE_NUMSEG_LT];
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [TR_TENSOR_DIAGONAL_HOST_CLOG2_3] []]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_AMT = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_amt_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 612))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `7 * tr_tensor_diagonal_host_span s + 37` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_amt_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_SIGNED;
    tr_tensor_diagonal_host_span] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []);;

let TR_TENSOR_DIAGONAL_HOST_FAST_LETTER = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_letter_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 613))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 612) + tr_tensor_diagonal_scale_B s (10 EXP 612) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_letter_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK; TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK;
                 TR_TENSOR_DIAGONAL_HOST_FAST_ADDR; TR_TENSOR_DIAGONAL_HOST_FAST_AMT];
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_ACC = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_cargo_acc_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 613))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `7 * tr_tensor_diagonal_host_cargo_acc_bits s + 37` THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_acc_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_SIGNED;
    tr_tensor_diagonal_host_cargo_acc_bits; tr_tensor_diagonal_host_cargo_b;
    tr_tensor_diagonal_host_ch; tr_tensor_diagonal_host_span] THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_BUNDLE = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_cargo_bundle_codec s) w
               (tr_tensor_diagonal_scale_B s (10 EXP 614))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 613) + tr_tensor_diagonal_scale_B s (10 EXP 613) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_bundle_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC; TR_TENSOR_DIAGONAL_HOST_FAST_LETTER;
      TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_ACC; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS];
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SORT_DEPTH = prove
 (`!s. tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_sort_net s) <=
       tr_tensor_diagonal_host_cargo_b s EXP 2`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_sort_net; TR_TENSOR_DIAGONAL_HOST_SORTER_DEPTH]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_SH_DEPTH = prove
 (`!s. tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_shift_net s) <=
       tr_tensor_diagonal_host_cargo_b s`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_shift_net; TR_TENSOR_DIAGONAL_HOST_SHIFT_DEPTH; LE_REFL]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_CERT = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_cargo_cert_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 30))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC
   `(tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_sort_net s) + 1) *
    (2 EXP tr_tensor_diagonal_host_ch s * (tr_tensor_diagonal_scale_B s (10 EXP 613) + 1) + 1) +
    (2 EXP tr_tensor_diagonal_host_ch s * (tr_tensor_diagonal_scale_B s (10 EXP 613) + 1) +
     (tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_cargo_shift_net s) + 1) *
     (2 EXP tr_tensor_diagonal_host_ch s * (tr_tensor_diagonal_scale_B s (10 EXP 614) + 1) + 1) + 1) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_cert_codec] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_CODEC_PROD;
             TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC;
             TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_NET_FAST_TRACE THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC; TR_TENSOR_DIAGONAL_HOST_FAST_LETTER];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
             TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_block_codec] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS; TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_ACC];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_NET_FAST_TRACE THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS; TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_BUNDLE]];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_POW_CH] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [SPEC_ALL TR_TENSOR_DIAGONAL_HOST_CARGO_SORT_DEPTH;
       SPEC_ALL TR_TENSOR_DIAGONAL_HOST_CARGO_SH_DEPTH;
       tr_tensor_diagonal_host_cargo_b; tr_tensor_diagonal_host_ch] []]);;

let TR_TENSOR_DIAGONAL_HOST_THRESHOLD_VAL = prove
 (`!s d. tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_addr_codec s) d (INL (INR (INL one))) =
         tr_tensor_diagonal_host_threshold d /\
       INL (INR (INL one)) IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_addr_codec s)`,
  GEN_TAC THEN MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[tr_tensor_diagonal_host_addr_codec; tr_tensor_diagonal_host_box_codec; tr_tensor_diagonal_codec_sum;
    tr_tensor_diagonal_codec_restrict; tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_option;
    tr_tensor_diagonal_codec_bool; tr_tensor_diagonal_codec_val; tr_tensor_diagonal_codec_idx;
    tr_tensor_diagonal_host_threshold; tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_option_elim;
    IN_UNION; IN_IMAGE; IN_INSERT; injectivity "sum"; distinctness "sum"] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_BIT_THRESHOLD = prove
 (`!s w (U:X->bool) S k d.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_addr_codec s) w U S k d
     ==> tr_tensor_diagonal_bit w U S k (\a. tr_tensor_diagonal_host_threshold (d a))`,
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `INL (INR (INL one)):(1+(1+num))+(1+((1+num)+(1+num)))`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_THRESHOLD_VAL]);;

let TR_TENSOR_DIAGONAL_HOST_DIGITS_LIMIT = prove
 (`!s w (U:X->bool) S k d.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_addr_codec s) w U S k d
     ==> tr_tensor_diagonal_digits w U S (k + 1) (\a. tr_tensor_diagonal_host_limit (d a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_digits] THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`;
    `\a:X. tr_tensor_diagonal_host_threshold ((d:X->bool#(num->bool)+num+(num->bool)) a)`;
    `\t. tr_tensor_diagonal_int_testbit (if t then &1 else &0) i`] TR_TENSOR_DIAGONAL_BIT_MAP) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_BIT_THRESHOLD; tr_tensor_diagonal_host_limit]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_LETTER_IFF = prove
 (`!s w (U:X->bool) S k f.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_letter_codec s) w U S k f <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_addr_codec s) w U S k (\a. FST (f a)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_amt_codec s) w U S k (\a. SND (f a))`,
  REWRITE_TAC[tr_tensor_diagonal_host_letter_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_LEN_LE = prove
 (`!(c:diagonal_codec) w k.
     tr_tensor_diagonal_codec_fast c w k ==> tr_tensor_diagonal_codec_len c <= k`,
  SIMP_TAC[tr_tensor_diagonal_codec_fast]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TEST_LETTER_LE = prove
 (`!s w (U:X->bool) S f g.
     tr_tensor_diagonal_scale s /\
     (!a. a IN U ==> f a IN tr_tensor_diagonal_host_letter s /\ g a IN tr_tensor_diagonal_host_letter s) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_letter_codec s) w U S 1 f /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_letter_codec s) w U S 1 g
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_scale_B s (10 EXP 615))
           (\a. tr_tensor_diagonal_host_letter_le s (f a) (g a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_EASY_LETTER_IFF] THEN STRIP_TAC THEN
  ABBREV_TAC `la = tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_addr_codec s)` THEN
  ABBREV_TAC `lm = tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_amt_codec s)` THEN
  SUBGOAL_THEN `la <= tr_tensor_diagonal_scale_B s (10 EXP 612) /\ lm <= tr_tensor_diagonal_scale_B s (10 EXP 612)`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["la"; "lm"] THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_LEN_LE;
      TR_TENSOR_DIAGONAL_HOST_FAST_ADDR; TR_TENSOR_DIAGONAL_HOST_FAST_AMT];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT
    (SPEC_ALL TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK))) THEN
  MP_TAC(CONJUNCT1(MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT
    (SPEC_ALL TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(fun th -> try MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EASY_ENC_NAT
    (CONJ (if can (find_term ((=) `tr_tensor_diagonal_host_addr_codec s`)) (concl th)
           then SPEC `s:tr_tensor_diagonal_scale` TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK
           else SPEC `s:tr_tensor_diagonal_scale` TR_TENSOR_DIAGONAL_HOST_AMT_CODEC_OK) th)
    with Failure _ -> th) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_addr_codec s) = la`;
                              ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_amt_codec s) = lm`]) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC
   `(tr_tensor_diagonal_clog2 (2 EXP la) + 3) * (1 + 1 + 3) +
    ((((tr_tensor_diagonal_clog2 (2 EXP la) + 3) * (1 + 1 + 3) + 1) +
      ((tr_tensor_diagonal_clog2 (2 EXP la) + 3) * (1 + 1 + 3) + 1) + 1) +
     ((tr_tensor_diagonal_clog2 (2 EXP lm) + 3) * (1 + 1 + 3) + 1) + 1) + 1` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[TR_TENSOR_DIAGONAL_DSL_ARITH_CLOG2_EXP] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `la <= tr_tensor_diagonal_scale_B s (10 EXP 612)`;
       ASSUME `lm <= tr_tensor_diagonal_scale_B s (10 EXP 612)`] []] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC
   `\a:X. tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s)
             (FST ((f:X->(bool#(num->bool)+num+(num->bool))#int) a)) <
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST ((g:X->(bool#(num->bool)+num+(num->bool))#int) a)) \/
          (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST (f a)) <=
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST (g a)) /\
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST (g a)) <=
           tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_addr_codec s) (FST (f a))) /\
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND (f a)) <=
          tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_amt_codec s) (SND (g a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_OR THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_LT;
      TR_TENSOR_DIAGONAL_BIT_AND; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_LE];
    X_GEN_TAC `a:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `(f:X->(bool#(num->bool)+num+(num->bool))#int) a`;
                   `(g:X->(bool#(num->bool)+num+(num->bool))#int) a`] TR_TENSOR_DIAGONAL_HOST_LETTER_LE_RANK) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONV_TAC TAUT]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TEST_STEP = prove
 (`!s w (U:X->bool) S p x y i.
     tr_tensor_diagonal_scale s /\ i < 2 EXP tr_tensor_diagonal_host_ch s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S 1 p /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_bundle_codec s) w U S 1 x /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_bundle_codec s) w U S 1 y /\
     (!a. a IN U
          ==> x a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_bundle_codec s) /\
              y a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_bundle_codec s))
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_scale_B s (10 EXP 620))
           (\a. tr_tensor_diagonal_host_cargo_step
                  (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p a,i)) (x a) (y a))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS; IN_CROSS_FST_SND;
              tr_tensor_diagonal_host_letter] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_bundle_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              TR_TENSOR_DIAGONAL_HOST_EASY_LETTER_IFF] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "ty" (REWRITE_RULE[tr_tensor_diagonal_host_amt_codec; tr_tensor_diagonal_codec_signed;
                                 TR_TENSOR_DIAGONAL_CODEC_COMPONENTS] (last(CONJUNCTS th)))) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_addr_codec s) <=
                tr_tensor_diagonal_scale_B s (10 EXP 612)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_LEN_LE; TR_TENSOR_DIAGONAL_HOST_FAST_ADDR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tr_tensor_diagonal_host_cargo_acc_bits s) <= tr_tensor_diagonal_scale_B s (10 EXP 611)` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_acc_bits; tr_tensor_diagonal_host_cargo_b;
                tr_tensor_diagonal_host_ch; tr_tensor_diagonal_host_span] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] [];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_span s <= (tr_tensor_diagonal_host_cargo_acc_bits s)` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_cargo_acc_bits] THEN ARITH_TAC; ALL_TAC] THEN
  (* digits of the three amounts *)
  SUBGOAL_THEN
   `tr_tensor_diagonal_digits w U S 1 (\a:X. SND (FST ((x:X->((bool#(num->bool)+num+(num->bool))#int)#int) a))) /\
    tr_tensor_diagonal_digits w U S 1 (\a:X. SND (x a)) /\
    tr_tensor_diagonal_digits w U S 1 (\a:X. SND ((y:X->((bool#(num->bool)+num+(num->bool))#int)#int) a))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_SIGNED_VAL THENL
     [EXISTS_TAC `tr_tensor_diagonal_host_span s`;
      EXISTS_TAC `tr_tensor_diagonal_host_cargo_acc_bits s`;
      EXISTS_TAC `tr_tensor_diagonal_host_cargo_acc_bits s`] THEN
    ASM_SIMP_TAC[GSYM tr_tensor_diagonal_host_amt_codec; GSYM
      tr_tensor_diagonal_host_cargo_acc_codec];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:X. a IN U
          ==> abs (SND (FST ((x:X->((bool#(num->bool)+num+(num->bool))#int)#int) a))) <= &2 pow (tr_tensor_diagonal_host_cargo_acc_bits s) /\
              abs (SND (x a)) <= &2 pow (tr_tensor_diagonal_host_cargo_acc_bits s) /\
              abs (SND ((y:X->((bool#(num->bool)+num+(num->bool))#int)#int) a)) <= &2 pow (tr_tensor_diagonal_host_cargo_acc_bits s) /\
              FST (FST (x a)) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s) /\
              FST (FST (y a)) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_addr_codec s)`
  (LABEL_TAC "ab") THENL
   [X_GEN_TAC `a:X` THEN DISCH_TAC THEN REMOVE_THEN "ty" (MP_TAC o SPEC `a:X`) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_signed; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      THEN
    MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow tr_tensor_diagonal_host_span s` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the cut test *)
  SUBGOAL_THEN
   `tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_scale_B s (10 EXP 614))
      (\a:X. tr_tensor_diagonal_host_cargo_cut (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p a,i))
               (FST ((x:X->((bool#(num->bool)+num+(num->bool))#int)#int) a)) (FST ((y:X->((bool#(num->bool)+num+(num->bool))#int)#int) a)))`
  (LABEL_TAC "hc") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_ch s) * (1 + 2) +
                (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_addr_codec s) * (1 + 1 + 2) + 1) + 1` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_cargo_cut] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_OR THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_SLOT_ZERO THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_NOT THEN
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_ADDR_CODEC_OK]];
      REWRITE_TAC[tr_tensor_diagonal_host_ch] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_addr_codec s) <=
                 tr_tensor_diagonal_scale_B s (10 EXP 612)`] []];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 618) +
              (tr_tensor_diagonal_scale_B s (10 EXP 614) + tr_tensor_diagonal_scale_B s (10 EXP 614) + 1) + 1` THEN
  CONJ_TAC THENL [ALL_TAC; DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_step] THEN
  (* the recurrence test, then the limit test *)
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `tr_tensor_diagonal_digits w U S (tr_tensor_diagonal_scale_B s (10 EXP 614) + 0 + 1 + 1)
        (\a:X. if tr_tensor_diagonal_host_cargo_cut (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p a,i))
                   (FST ((x:X->((bool#(num->bool)+num+(num->bool))#int)#int) a)) (FST ((y:X->((bool#(num->bool)+num+(num->bool))#int)#int) a))
               then &0 else SND (y a))` ASSUME_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `(((tr_tensor_diagonal_host_cargo_acc_bits s) + 1) + 2) * (1 + (((tr_tensor_diagonal_host_cargo_acc_bits s) + 1) + 2) * (1 + (tr_tensor_diagonal_scale_B s (10 EXP 614) + 0 + 1 + 1) + 2) + 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_EQ THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!a:X. a IN U
              ==> abs (SND (FST ((x:X->((bool#(num->bool)+num+(num->bool))#int)#int) a)) +
                       (if tr_tensor_diagonal_host_cargo_cut (tr_tensor_diagonal_host_slot s (tr_tensor_diagonal_host_ch s) (p a,i))
                             (FST (x a)) (FST ((y:X->((bool#(num->bool)+num+(num->bool))#int)#int) a))
                        then &0 else SND (y a))) <= &2 pow ((tr_tensor_diagonal_host_cargo_acc_bits s) + 1)`
      ASSUME_TAC THENL
       [X_GEN_TAC `a:X` THEN DISCH_TAC THEN
        REMOVE_THEN "ab" (MP_TAC o SPEC `a:X`) THEN
        ASM_REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ADD THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `a:X` THEN DISCH_TAC THEN
        REMOVE_THEN "ab" (MP_TAC o SPEC `a:X`) THEN
        ASM_REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN
        MP_TAC(SPECL [`&2:int`; `tr_tensor_diagonal_host_cargo_acc_bits s`] INT_POW_LE) THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[]];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [ASSUME `(tr_tensor_diagonal_host_cargo_acc_bits s) <= tr_tensor_diagonal_scale_B s (10 EXP 611)`] []];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_IMP THEN USE_THEN "hc" (fun th -> REWRITE_TAC[th])] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `((tr_tensor_diagonal_host_cargo_acc_bits s) + 3) * (1 + (1 + 1) + 3) + 1` THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_LE THEN
     ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_DIGITS_LIMIT] THEN
    X_GEN_TAC `a:X` THEN DISCH_TAC THEN MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `&1:int` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_LIMIT_SMALL] THEN
    MATCH_MP_TAC INT_POW_LE_1 THEN INT_ARITH_TAC;
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [ASSUME
      `(tr_tensor_diagonal_host_cargo_acc_bits s) <= tr_tensor_diagonal_scale_B s (10 EXP 611)`]
      []]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_NET_CHECK_RESTRICT = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) p y w.
     tr_tensor_diagonal_host_net_check s h N p (RESTRICTION {i:num | i < 2 EXP h} y) w <=>
     tr_tensor_diagonal_host_net_check s h N p y w`,
  SIMP_TAC[tr_tensor_diagonal_host_net_check; RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_EASY = prove
 (`!s w (U:X->bool) S k z.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_cert_codec s) w U S k z <=>
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_ch s)
          (tr_tensor_diagonal_host_cargo_sort_net s) (tr_tensor_diagonal_host_letter_codec s)) w U S k (\a. FST (z a)) /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_host_block_codec (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_acc_codec s))
       w U S k (\a. FST (SND (z a))) /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_ch s)
          (tr_tensor_diagonal_host_cargo_shift_net s) (tr_tensor_diagonal_host_cargo_bundle_codec s))
       w U S k (\a. SND (SND (z a)))`,
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_cert_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_CARGO_TEST = prove
 (`!s w (U:X->bool) S p x v.
     tr_tensor_diagonal_scale s /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S 1 p /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_host_block_codec (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_letter_codec s))
       w U S 1 x /\
     (!d. d IN tr_tensor_diagonal_host_dir s
          ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_cert_codec s) w U S 1 (\a. v a d)) /\
     (!a. a IN U ==> x a IN tr_tensor_diagonal_host_cargo_cargo_block s) /\
     (!a d. a IN U /\ d IN tr_tensor_diagonal_host_dir s ==> v a d IN tr_tensor_diagonal_host_cargo_Cert s)
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_scale_B s (10 EXP 1020))
           (\a. tr_tensor_diagonal_host_cargo_check s (p a) (x a) (v a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_EASY; TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_PARTS]) THEN
  ASSUME_TAC(SPEC `s:tr_tensor_diagonal_scale` TR_TENSOR_DIAGONAL_HNET_NONE_DIR) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_letter_codec s) <= tr_tensor_diagonal_scale_B s (10 EXP 613) /\
                tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_cargo_bundle_codec s) <= tr_tensor_diagonal_scale_B s (10 EXP 614)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_LEN_LE; TR_TENSOR_DIAGONAL_HOST_FAST_LETTER;
     TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_BUNDLE];
    ALL_TAC] THEN
  ABBREV_TAC `y = \a:X. RESTRICTION {i:num | i < 2 EXP tr_tensor_diagonal_host_ch s}
                   (tr_tensor_diagonal_host_cargo_bundle s (FST ((v:X->num option->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                       (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) a NONE)) (FST (SND (v a NONE))))` THEN
  SUBGOAL_THEN
   `!i. i < 2 EXP tr_tensor_diagonal_host_ch s
        ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_bundle_codec s) w U S 1
              (\a:X. tr_tensor_diagonal_host_cargo_bundle s (FST ((v:X->num option->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#
                       (num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) a NONE)) (FST (SND (v a NONE))) i) /\
            (!a. a IN U ==> tr_tensor_diagonal_host_cargo_bundle s (FST (v a NONE)) (FST (SND (v a NONE))) i IN
                            tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_cargo_bundle_codec s))`
  (LABEL_TAC "bun") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_cargo_bundle; tr_tensor_diagonal_host_net_last] THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_cargo_bundle_codec] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY THEN
        MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_host_ch s`; `tr_tensor_diagonal_host_cargo_sort_net s`] THEN
        ASM_SIMP_TAC[LE_REFL];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_HNET_BLOCK_ENTRY THEN
        EXISTS_TAC `tr_tensor_diagonal_host_ch s` THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS; IN_CROSS] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[ARITH_RULE `d < d + 1`]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC
   `tr_tensor_diagonal_host_net_test_cost (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_sort_net s)
       (tr_tensor_diagonal_host_letter_codec s) 1 (4 * 1 + tr_tensor_diagonal_scale_B s (10 EXP 615) + 3) +
    (tr_tensor_diagonal_host_net_test_cost (tr_tensor_diagonal_host_ch s) (tr_tensor_diagonal_host_cargo_shift_net s)
       (tr_tensor_diagonal_host_cargo_bundle_codec s) 1
       ((tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_ch s) * (1 + 2) + 1 + 1 + 1) +
     2 EXP tr_tensor_diagonal_host_ch s * (tr_tensor_diagonal_scale_B s (10 EXP 620) + 1) + 1) + 1` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[tr_tensor_diagonal_host_net_test_cost; TR_TENSOR_DIAGONAL_HOST_POW_CH] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [SPEC_ALL TR_TENSOR_DIAGONAL_HOST_CARGO_SORT_DEPTH;
       SPEC_ALL TR_TENSOR_DIAGONAL_HOST_CARGO_SH_DEPTH;
       ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_letter_codec s) <= tr_tensor_diagonal_scale_B s (10 EXP 613)`;
       ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_cargo_bundle_codec s) <= tr_tensor_diagonal_scale_B s (10 EXP 614)`;
       tr_tensor_diagonal_host_cargo_b; tr_tensor_diagonal_host_ch] []] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_cargo_check] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_NET_TEST THEN REWRITE_TAC[] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK; TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC] THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC;
             TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_host_cargo_cargo_block]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_cargo_sort_net] THEN
      MESON_TAC[TR_TENSOR_DIAGONAL_HOST_SORTER_UPD];
      REWRITE_TAC[tr_tensor_diagonal_host_cargo_sort_net; tr_tensor_diagonal_host_cargo_b] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SORTER_QUICK THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TEST_LETTER_LE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
    EXISTS_TAC `\a:X. tr_tensor_diagonal_host_net_check s (tr_tensor_diagonal_host_ch s)
               (tr_tensor_diagonal_host_cargo_shift_net s) (p a) ((y:X->num->((bool#(num->bool)+num+(num->bool))#int)#int) a)
               (\d. SND (SND ((v:X->num option->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#(num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) a d)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `a:X` THEN DISCH_TAC THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NET_CHECK_RESTRICT]] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_NET_TEST THEN REWRITE_TAC[] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC;
             TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_cargo_shift_net] THEN
      MESON_TAC[TR_TENSOR_DIAGONAL_HOST_SHIFT_UPD];
      REWRITE_TAC[tr_tensor_diagonal_host_cargo_shift_net; tr_tensor_diagonal_host_cargo_b] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SHIFT_QUICK THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[tr_tensor_diagonal_host_block_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
      EXISTS_TAC `\a:X. tr_tensor_diagonal_host_cargo_bundle s (FST ((v:X->num option->(num->num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#(num->num->((bool#(num->bool)+num+(num->bool))#int)#int)) a NONE)) (FST (SND (v a NONE))) i` THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "y" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:X` THEN DISCH_TAC THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "bun" (fun th -> MP_TAC(SPEC `a:X` (CONJUNCT2(MATCH_MP th
        (ASSUME `i < 2 EXP tr_tensor_diagonal_host_ch s`))))) THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN THEN REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TEST_STEP THEN
  USE_THEN "bun" (MP_TAC o C MATCH_MP (ASSUME `i < 2 EXP tr_tensor_diagonal_host_ch s`)) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_net_last] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY THEN
    MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_host_ch s`; `tr_tensor_diagonal_host_cargo_shift_net
      s`] THEN
    ASM_SIMP_TAC[LE_REFL];
    REWRITE_TAC[tr_tensor_diagonal_host_net_last; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[ARITH_RULE `d < d + 1`]]);;

