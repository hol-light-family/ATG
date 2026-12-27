(* ------------------------------------------------------------------------- *)
(* A host for the score: the local state of a site is its plan, the trace    *)
(* of the packet sorting network and the cargo certificate; a site passes    *)
(* when its star of states is sorted and certified, its sign is then the     *)
(* weight of its plan. Summing products of signs over all state families     *)
(* gives the score (TR_TENSOR_DIAGONAL_HOST_STATE_COUNT). Star states are    *)
(* packed onto the cables (each cable carries the owner state and, from the  *)
(* other end, the neighbour state); the all-true cable value is reserved     *)
(* for a unit count at pin 0. The resulting host                             *)
(* (tr_tensor_diagonal_host_verifier) is fast and its pin counts are the     *)
(* score plus the indicator of pin 0                                         *)
(* (TR_TENSOR_DIAGONAL_HOST_VERIFIER_COUNT).                                 *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_diagonal_host_packet.ml,                 *)
(* Tensor/tr_tensor_diagonal_host_cargo.ml and                               *)
(* Tensor/tr_tensor_diagonal_host_network.ml):                               *)
(* - tr_tensor_diagonal_host_queue_net s is the sorter                       *)
(*   tr_tensor_diagonal_host_sorter for the packet order                     *)
(*   tr_tensor_diagonal_host_packet_le s, a linear order on the whole        *)
(*   packet type (rank tie-break, TR_TENSOR_DIAGONAL_HOST_PACKET_LE_ORDER    *)
(*   and _HOST_PACKET_LE_RANK); the trace codec of the queue has block       *)
(*   exponent tr_tensor_diagonal_host_qh s.                                  *)
(* - The states and the sites are the sets tr_tensor_diagonal_host_state s   *)
(*   and tr_tensor_diagonal_host_Site s (codec domains), the stars and the   *)
(*   state families the sets tr_tensor_diagonal_host_Star s and              *)
(*   tr_tensor_diagonal_host_states s (cartesian products over               *)
(*   tr_tensor_diagonal_host_dir s and over the pids). Capital S in Star     *)
(*   and Site: tr_tensor_diagonal_host_star and tr_tensor_diagonal_host_site *)
(*   are functions of Tensor/tr_tensor_diagonal_host_network.ml. A state is  *)
(*   a triple (plan, trace, certificate), a star a function                  *)
(*   num option -> state, a site a pair (header, star).                      *)
(* - The positions of the bits of the state codec are given by the chosen    *)
(*   enumeration tr_tensor_diagonal_host_state_index s (BIJ:                 *)
(*   TR_TENSOR_DIAGONAL_HOST_STATE_INDEX); tr_tensor_diagonal_host_index is  *)
(*   its inverse. The reversal of j < n is n - 1 - j.                        *)
(* - Cable values are RESTRICTION-ed to the cable carriers                   *)
(*   (tr_tensor_diagonal_host_pack, tr_tensor_diagonal_host_hot) and         *)
(*   wirings to the pids (tr_tensor_diagonal_host_hot_wire,                  *)
(*   tr_tensor_diagonal_host_wire), so that equalities of cables and         *)
(*   wirings are equalities of functions in the carriers.                    *)
(*   tr_tensor_diagonal_host_certify is RESTRICTION-ed to the pids.          *)
(* - tr_tensor_diagonal_host_table: the extension of the sign by 0 along     *)
(*   tr_tensor_diagonal_host_encode is the Hilbert choice of the preimage    *)
(*   among the sites (the form of                                            *)
(*   TR_TENSOR_DIAGONAL_CODEC_FAST_DIGITS_EXTEND).                           *)
(* - TR_TENSOR_DIAGONAL_HOST_TRANSPORT: X and Y are finite sets; e maps X    *)
(*   into Y, injective on X; the support condition is on Y. The sums are     *)
(*   isum.                                                                   *)
(* - The scale s carries its validity as the hypothesis                      *)
(*   tr_tensor_diagonal_scale s where sizes matter; typing hypotheses        *)
(*   (sites, states, pins, wirings) are explicit.                            *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_disk_cable.ml";;
needs "Tensor/tr_tensor_diagonal_host_packet.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local states and sites.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_queue_net = new_definition
 `tr_tensor_diagonal_host_queue_net s =
    tr_tensor_diagonal_host_sorter (tr_tensor_diagonal_host_packet_le s)
      (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)`;;

let tr_tensor_diagonal_host_state_codec = new_definition
 `tr_tensor_diagonal_host_state_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_host_plan_codec s)
      (tr_tensor_diagonal_codec_prod
         (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_qh s)
            (tr_tensor_diagonal_host_queue_net s) (tr_tensor_diagonal_host_packet_codec s))
         (tr_tensor_diagonal_host_cargo_cert_codec s))`;;

let tr_tensor_diagonal_host_state = new_definition
 `tr_tensor_diagonal_host_state s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_state_codec s)`;;

let tr_tensor_diagonal_host_Star = new_definition
 `tr_tensor_diagonal_host_Star s =
    cartesian_product (tr_tensor_diagonal_host_dir s) (\d:num option. tr_tensor_diagonal_host_state s)`;;

let tr_tensor_diagonal_host_site_codec = new_definition
 `tr_tensor_diagonal_host_site_codec s =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_scale_header_codec s)
      (tr_tensor_diagonal_codec_pi (tr_tensor_diagonal_host_dir s)
         (\d:num option. tr_tensor_diagonal_host_state_codec s))`;;

let tr_tensor_diagonal_host_Site = new_definition
 `tr_tensor_diagonal_host_Site s = tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_site_codec s)`;;

(* Validity and domains of the state and site codecs.                        *)

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CERT_CODEC = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_cargo_cert_codec s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_cargo_cert_codec; TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC;
    TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
    TR_TENSOR_DIAGONAL_HOST_LETTER_CODEC; TR_TENSOR_DIAGONAL_HOST_CARGO_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_STATE_CODEC = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_state_codec s) /\
       tr_tensor_diagonal_host_state s =
       tr_tensor_diagonal_host_plan s CROSS
       (tr_tensor_diagonal_codec_dom
          (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_qh s)
             (tr_tensor_diagonal_host_queue_net s) (tr_tensor_diagonal_host_packet_codec s)) CROSS
        tr_tensor_diagonal_host_cargo_Cert s) /\
       FINITE (tr_tensor_diagonal_host_state s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_state_codec; TR_TENSOR_DIAGONAL_CODEC_PROD;
    TR_TENSOR_DIAGONAL_HOST_PLAN_CODEC; TR_TENSOR_DIAGONAL_HOST_VERIFY_CERT_CODEC;
    TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS;
    tr_tensor_diagonal_host_state; TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM;
      TR_TENSOR_DIAGONAL_HOST_CARGO_PROD_DOM;
    tr_tensor_diagonal_host_cargo_Cert]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_DIR_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_host_dir s)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_dir; FINITE_INSERT; FINITE_IMAGE; FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_SITE_CODEC = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_host_site_codec s) /\
       tr_tensor_diagonal_host_Site s = tr_tensor_diagonal_scale_header s CROSS tr_tensor_diagonal_host_Star s /\
       FINITE (tr_tensor_diagonal_host_Site s)`,
  GEN_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_Site; TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM;
    tr_tensor_diagonal_host_site_codec; TR_TENSOR_DIAGONAL_CODEC_PROD;
    TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_CODEC_PI;
    TR_TENSOR_DIAGONAL_HOST_VERIFY_DIR_FINITE; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_PROD_DOM;
              TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; tr_tensor_diagonal_host_Star] THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_dom; tr_tensor_diagonal_host_state]);;

(* Site compatibility.                                                       *)

(* The type of a certificate of the host check.                              *)
new_type_abbrev("host_cert",
  `:(num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool))#
    (num->num->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool))#(num->
    num->(bool#(num->bool)+num+(num->bool))#int)#(num->int)#(num->num->((bool#(num->
    bool)+num+(num->bool))#int)#int)`);;

let tr_tensor_diagonal_host_check = new_definition
 `tr_tensor_diagonal_host_check s (h:(num->bool)#bool#num) (z:num option->host_cert) <=>
    tr_tensor_diagonal_host_check_sorted s (tr_tensor_diagonal_host_qh s) (tr_tensor_diagonal_host_packet_le s)
      (FST h) (tr_tensor_diagonal_host_ordinary (FST (z NONE))) (\d. FST (SND (z d))) /\
    tr_tensor_diagonal_host_cargo_check s (FST h) (tr_tensor_diagonal_host_letters s h (FST (z NONE)))
      (\d. SND (SND (z d)))`;;

let tr_tensor_diagonal_host_sign = new_definition
 `tr_tensor_diagonal_host_sign s (a:((num->bool)#bool#num)#(num option->host_cert)) =
    if tr_tensor_diagonal_host_check s (FST a) (SND a)
    then tr_tensor_diagonal_host_weight s (FST (SND a NONE)) else &0`;;

let TR_TENSOR_DIAGONAL_HOST_SIGN_ABS = prove
 (`!s a. a IN tr_tensor_diagonal_host_Site s ==> abs (tr_tensor_diagonal_host_sign s a) <= &1`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; IN_CROSS_FST_SND; tr_tensor_diagonal_host_Star;
    IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_sign; TR_TENSOR_DIAGONAL_HOST_WEIGHT_ABS;
    TR_TENSOR_DIAGONAL_HNET_NONE_DIR; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC]);;

let tr_tensor_diagonal_host_states = new_definition
 `tr_tensor_diagonal_host_states s =
    cartesian_product (tr_tensor_diagonal_scale_pid s) (\p:num->bool. tr_tensor_diagonal_host_state s)`;;

(* ------------------------------------------------------------------------- *)
(* Computing the score by a local check with state.                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_state_term = new_definition
 `tr_tensor_diagonal_host_state_term s (x:(num->bool)->bool) (i:num) (z:(num->bool)->host_cert) =
    iproduct (tr_tensor_diagonal_scale_pid s)
      (\p. tr_tensor_diagonal_host_sign s
             (tr_tensor_diagonal_host_header x i p,tr_tensor_diagonal_host_star s z p))`;;

let tr_tensor_diagonal_host_passed = new_definition
 `tr_tensor_diagonal_host_passed s (x:(num->bool)->bool) (i:num) (z:(num->bool)->host_cert) <=>
    !p. p IN tr_tensor_diagonal_scale_pid s
        ==> tr_tensor_diagonal_host_check s (tr_tensor_diagonal_host_header x i p)
              (tr_tensor_diagonal_host_star s z p)`;;

let tr_tensor_diagonal_host_certify = new_definition
 `tr_tensor_diagonal_host_certify s (x:(num->bool)->bool) (i:num) (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) =
    RESTRICTION (tr_tensor_diagonal_scale_pid s)
      (\p. v p,
           tr_tensor_diagonal_host_net_trace s (tr_tensor_diagonal_host_qh s) (tr_tensor_diagonal_host_queue_net s)
             (\q. tr_tensor_diagonal_host_ordinary (v q)) p,
           tr_tensor_diagonal_host_cargo_cert s (tr_tensor_diagonal_host_cargo s x i v) p)`;;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_TRACE_IFF = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) (X:A->bool) x p u.
     u IN cartesian_product {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
            (\t. cartesian_product {i:num | i < 2 EXP h} (\i. X))
     ==> (u = tr_tensor_diagonal_host_net_trace s h N x p <=>
          !t i. t <= tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h
                ==> u t i = tr_tensor_diagonal_host_net_trace s h N x p t i)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_host_net_depth (N:(A)tr_tensor_diagonal_host_net)`; `h:num`; `(:A)`]
    TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_EQ) THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_net_trace;
    RESTRICTION_IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_HOST_PASSED_IFF = prove
 (`!s x i z.
     tr_tensor_diagonal_scale s /\ i IN tr_tensor_diagonal_scale_pin s /\
     z IN tr_tensor_diagonal_host_states s
     ==> (tr_tensor_diagonal_host_passed s x i z <=>
          tr_tensor_diagonal_host_admissible s x i (\p. FST (z p)) /\
          z = tr_tensor_diagonal_host_certify s x i (\p. FST (z p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zin"))) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_ADMISSIBLE_IFF; tr_tensor_diagonal_host_passed; tr_tensor_diagonal_host_check;
               tr_tensor_diagonal_host_header; tr_tensor_diagonal_host_queue;
               TAUT `(p ==> a /\ b) <=> (p ==> a) /\ (p ==> b)`; FORALL_AND_THM] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_qh s`; `tr_tensor_diagonal_host_packet_le s`;
                 `\q:num->bool. tr_tensor_diagonal_host_ordinary (FST ((z:(num->bool)->host_cert) q))`;
                 `\q:num->bool. FST (SND ((z:(num->bool)->host_cert) q))`]
    TR_TENSOR_DIAGONAL_HOST_CHECK_SORTED_IFF) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_LE_ORDER; tr_tensor_diagonal_host_star;
    TR_TENSOR_DIAGONAL_HOST_LOOK_NONE] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "zin" (CONJUNCTS_THEN2 (LABEL_TAC "zex") (LABEL_TAC "ztyp") o REWRITE_RULE
   [tr_tensor_diagonal_host_states; IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC;
    IN_CROSS_FST_SND]) THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
                 `tr_tensor_diagonal_host_cargo s x i (\p. FST ((z:(num->bool)->host_cert) p))`;
                 `\q:num->bool. SND (SND ((z:(num->bool)->host_cert) q))`]
    TR_TENSOR_DIAGONAL_HOST_CARGO_CHECK_IFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_host_cargo; TR_TENSOR_DIAGONAL_HOST_LETTERS_IN;
      tr_tensor_diagonal_host_header; tr_tensor_diagonal_scale_header; IN_CROSS; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_star; tr_tensor_diagonal_host_cargo; tr_tensor_diagonal_host_header] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(TAUT `(e <=> a /\ c) ==> ((a /\ b) /\ c /\ d <=> (b /\ d) /\ e)`) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_certify; RESTRICTION_UNIQUE_ALT] THEN
  USE_THEN "zex" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_TRIPLE_EQ; TAUT `(p ==> a /\ b) <=> (p ==> a) /\ (p ==> b)`;
              FORALL_AND_THM; tr_tensor_diagonal_host_queue_net] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_host_qh s`;
                   `tr_tensor_diagonal_host_sorter (tr_tensor_diagonal_host_packet_le s)
                      (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s)`;
                   `tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_packet_codec s)`;
                   `\q:num->bool. tr_tensor_diagonal_host_ordinary (FST ((z:(num->bool)->host_cert) q))`;
                   `p:num->bool`; `FST (SND ((z:(num->bool)->host_cert) p))`] TR_TENSOR_DIAGONAL_HOST_VERIFY_TRACE_IFF) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS;
      tr_tensor_diagonal_host_queue_net]]);;

let TR_TENSOR_DIAGONAL_HOST_TRANSPORT = prove
 (`!(X:A->bool) (Y:B->bool) (f:A->int) (g:B->int) e.
     FINITE X /\ FINITE Y /\ (!a. a IN X ==> e a IN Y) /\
     (!a a'. a IN X /\ a' IN X /\ e a = e a' ==> a = a') /\
     (!a. a IN X ==> g (e a) = f a) /\
     (!b. b IN Y /\ ~(g b = &0) ==> ?a. a IN X /\ e a = b)
     ==> isum Y g = isum X f`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `isum (IMAGE (e:A->B) X) g` THEN ASM_SMT_TAC[ISUM_SUPERSET; IN_IMAGE;
    ISUM_IMAGE; ISUM_EQ; o_THM]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_FLATTEN_CONG = prove
 (`!s h (x:(num->bool)->num->A) y.
     (!q. q IN tr_tensor_diagonal_scale_pid s ==> x q = y q)
     ==> tr_tensor_diagonal_host_flatten s h x = tr_tensor_diagonal_host_flatten s h y`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_flatten; FUN_EQ_THM; TR_TENSOR_DIAGONAL_HOST_SITE]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CERT_CONG = prove
 (`!s (x:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int) y p.
     (!q. q IN tr_tensor_diagonal_scale_pid s ==> x q = y q)
     ==> tr_tensor_diagonal_host_cargo_cert s x p = tr_tensor_diagonal_host_cargo_cert s y p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s) x =
                tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_ch s)
                  (y:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_FLATTEN_CONG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_cargo_message s x (tr_tensor_diagonal_host_cargo_totals s x) =
                tr_tensor_diagonal_host_cargo_message s y
                  (tr_tensor_diagonal_host_cargo_totals s (y:(num->bool)->num->(bool#(num->bool)+num+(num->bool))#int))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_host_cargo_message;
      tr_tensor_diagonal_host_cargo_totals; tr_tensor_diagonal_host_cargo_sorted;
      tr_tensor_diagonal_host_net_trace];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_cargo_cert; tr_tensor_diagonal_host_cargo_totals;
    tr_tensor_diagonal_host_cargo_sorted; tr_tensor_diagonal_host_net_trace]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_CONG = prove
 (`!s x i (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) v'.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> v p = v' p)
     ==> tr_tensor_diagonal_host_certify s x i v = tr_tensor_diagonal_host_certify s x i v'`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_certify; RESTRICTION_EXTENSION; PAIR_EQ;
    TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_CONG; TR_TENSOR_DIAGONAL_HOST_VERIFY_CERT_CONG;
    tr_tensor_diagonal_host_cargo]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_ADMISSIBLE_CONG = prove
 (`!s x i (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) v'.
     (!p. p IN tr_tensor_diagonal_scale_pid s ==> v p = v' p)
     ==> (tr_tensor_diagonal_host_admissible s x i v <=> tr_tensor_diagonal_host_admissible s x i v')`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_admissible; tr_tensor_diagonal_host_permitted;
    tr_tensor_diagonal_host_queue] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_qh s)
                  (\p. tr_tensor_diagonal_host_ordinary ((v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) p)) =
                tr_tensor_diagonal_host_flatten s (tr_tensor_diagonal_host_qh s)
                  (\p. tr_tensor_diagonal_host_ordinary (v' p))` SUBST1_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_FLATTEN_CONG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_TRACE_IN = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) (X:A->bool) x p.
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N /\
     (!t i u v. tr_tensor_diagonal_host_net_upd N t i u v = u \/ tr_tensor_diagonal_host_net_upd N t i u v = v) /\
     (!q j. q IN tr_tensor_diagonal_scale_pid s /\ j < 2 EXP h ==> x q j IN X)
     ==> tr_tensor_diagonal_host_net_trace s h N x p IN
         cartesian_product {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
           (\t. cartesian_product {i:num | i < 2 EXP h} (\i. X))`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TRACE_IN);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_IN = prove
 (`!s x i v.
     tr_tensor_diagonal_scale s /\ i IN tr_tensor_diagonal_scale_pin s /\ v IN tr_tensor_diagonal_host_plans s
     ==> tr_tensor_diagonal_host_certify s x i v IN tr_tensor_diagonal_host_states s`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT2
    (REWRITE_RULE[tr_tensor_diagonal_host_plans; IN_CARTESIAN_PRODUCT] (CONJUNCT2(CONJUNCT2 th)))))
      THEN
  REWRITE_TAC[tr_tensor_diagonal_host_certify; tr_tensor_diagonal_host_states; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_STATE_CODEC; IN_CROSS] THEN CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_TRACE_IN THEN
    REWRITE_TAC[tr_tensor_diagonal_host_queue_net; TR_TENSOR_DIAGONAL_HOST_SORTER_NET;
                TR_TENSOR_DIAGONAL_HOST_SORTER_UPD] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_host_ordinary] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_host_plan; IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_packet;
      tr_tensor_diagonal_host_seat; IN_IMAGE];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_CARGO_CERT_IN; tr_tensor_diagonal_host_cargo;
      TR_TENSOR_DIAGONAL_HOST_LETTERS_IN; tr_tensor_diagonal_host_header;
      tr_tensor_diagonal_scale_header; IN_CROSS; IN_UNIV]]);;

let TR_TENSOR_DIAGONAL_HOST_STATE_COUNT = prove
 (`!s x i.
     tr_tensor_diagonal_scale s /\ i IN tr_tensor_diagonal_scale_pin s
     ==> isum (tr_tensor_diagonal_host_states s) (tr_tensor_diagonal_host_state_term s x i) =
         tr_tensor_diagonal_host_score s x i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_score] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TRANSPORT THEN
  EXISTS_TAC `tr_tensor_diagonal_host_certify s x i` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PLAN_CODEC];
    REWRITE_TAC[tr_tensor_diagonal_host_states] THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PID_FINITE; CONJUNCT2(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_STATE_CODEC))];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_IN THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)`; `v':(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `\p:num->bool. tr_tensor_diagonal_host_plan s`]
      CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_host_plans]) THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `p:num->bool`) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_host_certify; RESTRICTION; PAIR_EQ];
    X_GEN_TAC `v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)` THEN STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_host_passed s x i (tr_tensor_diagonal_host_certify s x i v)` MP_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PASSED_IFF; TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_IN]
       THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `x:(num->bool)->bool`; `i:num`;
                       `\p:num->bool. FST (tr_tensor_diagonal_host_certify s x i (v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)) p)`;
                       `v:(num->bool)->num option->((num->bool)#int#(num->int)#(num->(bool#(num->bool))#int))#(num->num->bool)`] TR_TENSOR_DIAGONAL_HOST_VERIFY_ADMISSIBLE_CONG) THEN
        ASM_SIMP_TAC[tr_tensor_diagonal_host_certify; RESTRICTION];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_CONG THEN
        SIMP_TAC[tr_tensor_diagonal_host_certify; RESTRICTION]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_host_passed; tr_tensor_diagonal_host_state_term;
      tr_tensor_diagonal_host_weights; tr_tensor_diagonal_host_sign;
      tr_tensor_diagonal_host_star; TR_TENSOR_DIAGONAL_HOST_LOOK_NONE;
      tr_tensor_diagonal_host_certify; RESTRICTION];
    X_GEN_TAC `z:(num->bool)->host_cert` THEN STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_host_passed s x i z` MP_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_host_passed; tr_tensor_diagonal_host_state_term; IPRODUCT_EQ_0;
       TR_TENSOR_DIAGONAL_HOST_PID_FINITE; tr_tensor_diagonal_host_sign];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PASSED_IFF] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. FST ((z:(num->bool)->host_cert) p))` THEN
    ASM_SMT_TAC[RESTRICTION; tr_tensor_diagonal_host_plans; RESTRICTION_IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_host_states; IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC;
      IN_CROSS_FST_SND; TR_TENSOR_DIAGONAL_HOST_VERIFY_ADMISSIBLE_CONG;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_CERTIFY_CONG]]);;

(* ------------------------------------------------------------------------- *)
(* Complexity of the local check.                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_QUEUE_DEPTH = prove
 (`!s. tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_queue_net s) <=
       (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s) EXP 2`,
  REWRITE_TAC[tr_tensor_diagonal_host_queue_net; TR_TENSOR_DIAGONAL_HOST_SORTER_DEPTH]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_STATE = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_state_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 40))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC
   `tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 15) +
    ((tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_queue_net s) + 1) *
     (2 EXP tr_tensor_diagonal_host_qh s * (tr_tensor_diagonal_scale_B s (10 EXP 710) + 1) + 1) +
     tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 30) + 1) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_state_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PLAN_CODEC; TR_TENSOR_DIAGONAL_HOST_FAST_PLAN;
      TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC;
      TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_VERIFY_CERT_CODEC;
      TR_TENSOR_DIAGONAL_CODEC_FAST_PROD; TR_TENSOR_DIAGONAL_HOST_CARGO_FAST_CERT;
      TR_TENSOR_DIAGONAL_HOST_NET_FAST_TRACE; TR_TENSOR_DIAGONAL_HOST_FAST_PACKET];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_POW_QH] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [SPEC_ALL TR_TENSOR_DIAGONAL_HOST_QUEUE_DEPTH; tr_tensor_diagonal_host_qh] []]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_DIR_CARD = prove
 (`!s. CARD (tr_tensor_diagonal_host_dir s) = tr_tensor_diagonal_scale_L s + 1`,
  GEN_TAC THEN SIMP_TAC[tr_tensor_diagonal_host_dir; CARD_CLAUSES; FINITE_IMAGE; FINITE_NUMSEG_LT;
    IN_IMAGE; distinctness "option"; CARD_IMAGE_INJ; injectivity "option"; CARD_NUMSEG_LT] THEN
  ARITH_TAC);;

let TR_TENSOR_DIAGONAL_HOST_FAST_SITE = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_site_codec s) w
               (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 50))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC
   `tr_tensor_diagonal_scale_B s (10 EXP 9) +
    CARD (tr_tensor_diagonal_host_dir s) *
    (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 40) + 1) + 1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_site_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD;
     TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC;
       TR_TENSOR_DIAGONAL_CODEC_PI;
     TR_TENSOR_DIAGONAL_HOST_VERIFY_DIR_FINITE; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC;
       TR_TENSOR_DIAGONAL_CODEC_FAST_PI;
     TR_TENSOR_DIAGONAL_HOST_FAST_STATE];
    REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_DIR_CARD] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_HOST_LENGTH_OK = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> 2 * tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s) < tr_tensor_diagonal_scale_n s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_state_codec s`; `0`;
                 `tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 40)`]
    TR_TENSOR_DIAGONAL_HOST_LEN_LE) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_FAST_STATE] THEN DISCH_TAC THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s) <=
             tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 40)`] []);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_EASY = prove
 (`!s w (U:X->bool) S k (a:X->((num->bool)#bool#num)#(num option->host_cert)).
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_site_codec s) w U S k a <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k (\x. FST (a x)) /\
     (!d. d IN tr_tensor_diagonal_host_dir s
          ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_state_codec s) w U S k (\x. SND (a x) d))`,
  REWRITE_TAC[tr_tensor_diagonal_host_site_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_EASY = prove
 (`!s w (U:X->bool) S k (u:X->host_cert).
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_state_codec s) w U S k u <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_plan_codec s) w U S k (\x. FST (u x)) /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_qh s)
          (tr_tensor_diagonal_host_queue_net s) (tr_tensor_diagonal_host_packet_codec s)) w U S k
       (\x. FST (SND (u x))) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_cargo_cert_codec s) w U S k (\x. SND (SND (u x)))`,
  REWRITE_TAC[tr_tensor_diagonal_host_state_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_HEADER_EASY = prove
 (`!s w (U:X->bool) S k (h:X->(num->bool)#bool#num).
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k h <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k (\x. FST (h x)) /\
     tr_tensor_diagonal_codec_easy tr_tensor_diagonal_codec_bool w U S k (\x. FST (SND (h x))) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pin_codec s) w U S k (\x. SND (SND (h x)))`,
  REWRITE_TAC[tr_tensor_diagonal_scale_header_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_ORDINARY_IN = prove
 (`!s u. u IN tr_tensor_diagonal_host_plan s
         ==> tr_tensor_diagonal_host_ordinary u IN
             cartesian_product {i:num | i < 2 EXP tr_tensor_diagonal_host_qh s}
               (\i. tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_packet_codec s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_plan; IN_CARTESIAN_PRODUCT;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
              tr_tensor_diagonal_host_ordinary; tr_tensor_diagonal_host_seat; IN_INSERT; IN_IMAGE; IN_ELIM_THM;
              GSYM tr_tensor_diagonal_host_packet] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN = prove
 (`!s a. a IN tr_tensor_diagonal_host_Site s
         ==> FST a IN tr_tensor_diagonal_scale_header s /\
             (!d. d IN tr_tensor_diagonal_host_dir s
                  ==> FST (SND a d) IN tr_tensor_diagonal_host_plan s /\
                      FST (SND (SND a d)) IN
                      tr_tensor_diagonal_codec_dom
                        (tr_tensor_diagonal_host_net_trace_codec (tr_tensor_diagonal_host_qh s)
                           (tr_tensor_diagonal_host_queue_net s) (tr_tensor_diagonal_host_packet_codec s)) /\
                      SND (SND (SND a d)) IN tr_tensor_diagonal_host_cargo_Cert s)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; IN_CROSS_FST_SND; tr_tensor_diagonal_host_Star;
    IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC]);;

let TR_TENSOR_DIAGONAL_HOST_TEST_PASS = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_bit w (tr_tensor_diagonal_host_Site s)
               (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_site_codec s))
               (tr_tensor_diagonal_scale_B s (10 EXP 1030))
               (\a. tr_tensor_diagonal_host_check s (FST a) (SND a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_site_codec s`; `w:num`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_host_Site] THEN
  ABBREV_TAC `S = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_site_codec s)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_EASY; TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_EASY;
              ETA_AX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "eh" th THEN LABEL_TAC "ep"
    (CONJUNCT1(REWRITE_RULE[TR_TENSOR_DIAGONAL_HOST_VERIFY_HEADER_EASY] th))) (LABEL_TAC "es")) THEN
  USE_THEN "es" (LABEL_TAC "eu" o CONJUNCT1 o REWRITE_RULE[TR_TENSOR_DIAGONAL_HNET_NONE_DIR] o
                 SPEC `NONE:num option`) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_check] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC
   `(tr_tensor_diagonal_host_net_test_cost (tr_tensor_diagonal_host_qh s)
       (tr_tensor_diagonal_host_sorter (tr_tensor_diagonal_host_packet_le s)
          (tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s))
       (tr_tensor_diagonal_host_packet_codec s) 0
       (4 * 0 + ((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_packet_codec s) + 3) * (0 + 0 + 3) + 1) + 3) +
     2 EXP tr_tensor_diagonal_host_qh s *
     (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_packet_codec s) * (0 + 0 + 2) + 1) + 1) +
    tr_tensor_diagonal_scale_B s (10 EXP 1020) + 1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_SORTED THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SORTER_QUICK THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
          EXISTS_TAC `\a:((num->bool)#bool#num)#(num option->host_cert).
                        tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) (x a) <=
                        tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_host_packet_codec s) (y a)` THEN
          ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_ORDER_LE;
            TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS; TR_TENSOR_DIAGONAL_HOST_PACKET_LE_RANK;
            tr_tensor_diagonal_host_packet]];
        MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_EASY_ORDINARY THEN USE_THEN "eu" ACCEPT_TAC;
        ASM_SMT_TAC[tr_tensor_diagonal_host_queue_net];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; TR_TENSOR_DIAGONAL_HOST_PACKET_CODECS;
          TR_TENSOR_DIAGONAL_HOST_VERIFY_ORDINARY_IN; TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN;
          TR_TENSOR_DIAGONAL_HNET_NONE_DIR];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN; tr_tensor_diagonal_host_queue_net]];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_CARGO_TEST THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC
        THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO];
        MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES] (INST [`0`,`k:num`]
          (SPEC_ALL TR_TENSOR_DIAGONAL_HOST_EASY_LETTERS))) THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_MONO];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LETTERS_IN; TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN;
          TR_TENSOR_DIAGONAL_HNET_NONE_DIR];
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN]]];
    REWRITE_TAC[tr_tensor_diagonal_host_net_test_cost; TR_TENSOR_DIAGONAL_HOST_POW_QH] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_host_packet_codec s`; `0`; `tr_tensor_diagonal_scale_B s (10 EXP 710)`]
      TR_TENSOR_DIAGONAL_HOST_LEN_LE) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_FAST_PACKET] THEN DISCH_TAC THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_packet_codec s) <=
               tr_tensor_diagonal_scale_B s (10 EXP 710)`;
       ISPECL [`tr_tensor_diagonal_host_packet_le s`; `tr_tensor_diagonal_scale_L s + tr_tensor_diagonal_host_qh s`]
         TR_TENSOR_DIAGONAL_HOST_SORTER_DEPTH;
       tr_tensor_diagonal_host_qh] []]);;

let TR_TENSOR_DIAGONAL_HOST_DIGITS_SIGN = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_digits w (tr_tensor_diagonal_host_Site s)
               (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_site_codec s))
               (tr_tensor_diagonal_scale_B s (10 EXP 1100)) (tr_tensor_diagonal_host_sign s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 1030) + tr_tensor_diagonal_scale_B s (10 EXP 1020) + 0 + 1` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[tr_tensor_diagonal_host_sign] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_TEST_PASS; TR_TENSOR_DIAGONAL_DIGITS_CONST] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_DIGITS_WEIGHT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`tr_tensor_diagonal_host_site_codec s`; `w:num`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
      ASM_SMT_TAC[tr_tensor_diagonal_host_Site; TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_EASY;
        TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_EASY; TR_TENSOR_DIAGONAL_HNET_NONE_DIR];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN; TR_TENSOR_DIAGONAL_HNET_NONE_DIR]];
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

(* ------------------------------------------------------------------------- *)
(* Cable packing.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_state_index = new_definition
 `tr_tensor_diagonal_host_state_index s =
    @e. BIJ e {j:num | j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)}
            (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s))`;;

let TR_TENSOR_DIAGONAL_HOST_STATE_INDEX = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> BIJ (tr_tensor_diagonal_host_state_index s)
             {j:num | j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)}
             (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_state_index] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)`;
                 `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)`] HAS_SIZE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE; tr_tensor_diagonal_codec_len; TR_TENSOR_DIAGONAL_HOST_STATE_CODEC;
     tr_tensor_diagonal_codec];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN MESON_TAC[]);;

let tr_tensor_diagonal_host_pair = new_definition
 `tr_tensor_diagonal_host_pair s (a:host_cert) (b:host_cert) j <=>
    if j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)
    then tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) a
           (tr_tensor_diagonal_host_state_index s j)
    else if tr_tensor_diagonal_scale_n s - 1 - j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)
    then tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) b
           (tr_tensor_diagonal_host_state_index s (tr_tensor_diagonal_scale_n s - 1 - j))
    else F`;;

let TR_TENSOR_DIAGONAL_HOST_PAIR_REV = prove
 (`!s a b j.
     tr_tensor_diagonal_scale s /\ j < tr_tensor_diagonal_scale_n s
     ==> (tr_tensor_diagonal_host_pair s a b j <=>
          tr_tensor_diagonal_host_pair s b a (tr_tensor_diagonal_scale_n s - 1 - j))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LENGTH_OK; tr_tensor_diagonal_host_pair]);;

let tr_tensor_diagonal_host_index = new_definition
 `tr_tensor_diagonal_host_index s k =
    @j. j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s) /\
        tr_tensor_diagonal_host_state_index s j = k`;;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_INDEX = prove
 (`!s k. tr_tensor_diagonal_scale s /\ k IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)
         ==> tr_tensor_diagonal_host_index s k < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s) /\
             tr_tensor_diagonal_host_state_index s (tr_tensor_diagonal_host_index s k) = k`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_index; TR_TENSOR_DIAGONAL_HOST_STATE_INDEX; BIJ; SURJ]);;

let TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX = prove
 (`!s a b k.
     tr_tensor_diagonal_scale s /\ k IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)
     ==> tr_tensor_diagonal_host_index s k < tr_tensor_diagonal_scale_n s /\
         (tr_tensor_diagonal_host_pair s a b (tr_tensor_diagonal_host_index s k) <=>
          tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) a k)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_INDEX; TR_TENSOR_DIAGONAL_HOST_LENGTH_OK;
    tr_tensor_diagonal_host_pair]);;

let TR_TENSOR_DIAGONAL_HOST_PAIR_REV_INDEX = prove
 (`!s a b k.
     tr_tensor_diagonal_scale s /\ k IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)
     ==> (tr_tensor_diagonal_host_pair s a b
            (tr_tensor_diagonal_scale_n s - 1 - tr_tensor_diagonal_host_index s k) <=>
          tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) b k)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX; TR_TENSOR_DIAGONAL_HOST_PAIR_REV]);;

let tr_tensor_diagonal_host_middle = new_definition
 `tr_tensor_diagonal_host_middle s = tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)`;;

let TR_TENSOR_DIAGONAL_HOST_PAIR_MIDDLE = prove
 (`!s a b. tr_tensor_diagonal_scale s
           ==> tr_tensor_diagonal_host_middle s < tr_tensor_diagonal_scale_n s /\
               ~tr_tensor_diagonal_host_pair s a b (tr_tensor_diagonal_host_middle s)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_LENGTH_OK; tr_tensor_diagonal_host_middle;
    tr_tensor_diagonal_host_pair]);;

let tr_tensor_diagonal_host_pack = new_definition
 `tr_tensor_diagonal_host_pack s (z:num option->host_cert) =
    RESTRICTION {d:num | d < tr_tensor_diagonal_scale_L s}
      (\d. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s}
             (\j. tr_tensor_diagonal_host_pair s (z NONE) (z (SOME d)) j))`;;

let tr_tensor_diagonal_host_encode = new_definition
 `tr_tensor_diagonal_host_encode s (a:((num->bool)#bool#num)#(num option->host_cert)) = (FST a,tr_tensor_diagonal_host_pack s (SND a))`;;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY = prove
 (`!s (z:num option->host_cert) d j.
     d < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> tr_tensor_diagonal_host_pack s z d j = tr_tensor_diagonal_host_pair s (z NONE) (z (SOME d)) j`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_pack; RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_ENCODE = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_invoc_codec s) w
               (tr_tensor_diagonal_host_Site s) (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_site_codec s)) 0
               (tr_tensor_diagonal_host_encode s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_host_site_codec s`; `w:num`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_host_Site] THEN
  ABBREV_TAC `S = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_host_site_codec s)` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_EASY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eh") (LABEL_TAC "es")) THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_invoc_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              tr_tensor_diagonal_host_encode] THEN
  CONJ_TAC THENL [USE_THEN "eh" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_cables_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\a:((num->bool)#bool#num)#(num option->host_cert).
                tr_tensor_diagonal_host_pair s (SND a NONE) (SND a (SOME d)) j` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY; tr_tensor_diagonal_host_pair] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_STATE_INDEX) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; IN_ELIM_THM]) THEN
  ASM_CASES_TAC `j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_NONE_DIR; tr_tensor_diagonal_codec_easy];
    ASM_CASES_TAC `tr_tensor_diagonal_scale_n s - 1 - j < tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_state_codec s)` THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_host_dir; IN_IMAGE; tr_tensor_diagonal_codec_easy]]);;

let TR_TENSOR_DIAGONAL_HOST_EASY_DECODE = prove
 (`!s w. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_site_codec s) w
               (tr_tensor_diagonal_host_Site s)
               (tr_tensor_diagonal_codec_of_fn (tr_tensor_diagonal_scale_invoc_codec s) (tr_tensor_diagonal_host_encode s))
               0 (\a. a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_invoc_codec s`; `w:num`; `tr_tensor_diagonal_host_Site s`; `0`;
                 `tr_tensor_diagonal_host_encode s`] TR_TENSOR_DIAGONAL_CODEC_EASY_FROM_INPUT) THEN
  ABBREV_TAC `S = tr_tensor_diagonal_codec_of_fn (tr_tensor_diagonal_scale_invoc_codec s) (tr_tensor_diagonal_host_encode s)` THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_invoc_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF;
              tr_tensor_diagonal_host_encode] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eh") (LABEL_TAC "ec")) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_EASY] THEN
  CONJ_TAC THENL [USE_THEN "eh" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ec" (MP_TAC o REWRITE_RULE[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] o
    REWRITE_RULE[tr_tensor_diagonal_scale_cables_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF; IN_ELIM_THM]) THEN
  DISCH_THEN(LABEL_TAC "ecw") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_HOST_LENGTH_OK) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_dir; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num option` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[tr_tensor_diagonal_codec_easy] THEN X_GEN_TAC `k:(num)option#((num+num+num#num+num#((1+num)+num))+num#num)+num#num#((num+num+num#num+num#((1+num)+num))+num#num)+num#num#(((1+1+num)+1+(1+num)+1+num)+num)+num#num+num#num#((((1+1+num)+1+(1+num)+1+num)+num)+num)` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX; TR_TENSOR_DIAGONAL_SCALE_L_POS;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY];
    SUBGOAL_THEN `tr_tensor_diagonal_scale_n s - 1 - tr_tensor_diagonal_host_index s k <
      tr_tensor_diagonal_scale_n s`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY;
      TR_TENSOR_DIAGONAL_HOST_PAIR_REV_INDEX]]);;

let tr_tensor_diagonal_host_hot = new_definition
 `tr_tensor_diagonal_host_hot s =
    RESTRICTION {d:num | d < tr_tensor_diagonal_scale_L s}
      (\d. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (\j. T))`;;

let TR_TENSOR_DIAGONAL_HOST_PACK_NE_HOT = prove
 (`!s z. tr_tensor_diagonal_scale s ==> ~(tr_tensor_diagonal_host_pack s z = tr_tensor_diagonal_host_hot s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `tr_tensor_diagonal_host_middle s` o C AP_THM `0`) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_pack; tr_tensor_diagonal_host_hot; RESTRICTION; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_SCALE_L_POS; TR_TENSOR_DIAGONAL_HOST_PAIR_MIDDLE]);;

let tr_tensor_diagonal_host_table = new_definition
 `tr_tensor_diagonal_host_table s (u:((num->bool)#bool#num)#(num->num->bool)) =
    if SND u = tr_tensor_diagonal_host_hot s
    then (if SND (SND (FST u)) = 0 then &1 else &0)
    else if ?a. a IN tr_tensor_diagonal_host_Site s /\ tr_tensor_diagonal_host_encode s a = u
    then tr_tensor_diagonal_host_sign s
           (@a. a IN tr_tensor_diagonal_host_Site s /\ tr_tensor_diagonal_host_encode s a = u)
    else &0`;;

let tr_tensor_diagonal_host_verifier = new_definition
 `tr_tensor_diagonal_host_verifier s (p:num->bool) (b:bool) (i:num) (c:num->num->bool) =
    tr_tensor_diagonal_host_table s ((p,b,i),c)`;;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_INJ = prove
 (`!s z z'. tr_tensor_diagonal_scale s /\ z IN tr_tensor_diagonal_host_Star s /\ z' IN tr_tensor_diagonal_host_Star s /\
            tr_tensor_diagonal_host_pack s z = tr_tensor_diagonal_host_pack s z' ==> z = z'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pk")))) THEN
  SUBGOAL_THEN `!d j. d < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
                      ==> (tr_tensor_diagonal_host_pair s ((z:num option->host_cert) NONE) (z (SOME d)) j <=>
                           tr_tensor_diagonal_host_pair s ((z':num option->host_cert) NONE) (z' (SOME d)) j)`
  (LABEL_TAC "pq") THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY]; ALL_TAC] THEN
  SUBGOAL_THEN `!u u'. u IN tr_tensor_diagonal_host_state s /\ u' IN tr_tensor_diagonal_host_state s /\
                       (!k. k IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)
                            ==> (tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) u k <=>
                                 tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) u' k))
                       ==> u = u'` (LABEL_TAC "inj") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_STATE_CODEC; tr_tensor_diagonal_codec;
     tr_tensor_diagonal_host_state];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_host_Star]) THEN
  MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_host_dir s`; `\d:num option. tr_tensor_diagonal_host_state s`]
    CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_host_dir s
                    ==> (z:num option->host_cert) d IN tr_tensor_diagonal_host_state s /\
                        (z':num option->host_cert) d IN tr_tensor_diagonal_host_state s` (LABEL_TAC "zt") THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_dir; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `d:num option` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_NONE_DIR; TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX;
     TR_TENSOR_DIAGONAL_SCALE_L_POS];
    USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "zt" (MP_TAC o SPEC `SOME e:num option`) THEN
    REWRITE_TAC[tr_tensor_diagonal_host_dir; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_PAIR_REV_INDEX; TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS]]);;

let TR_TENSOR_DIAGONAL_HOST_TABLE_PACK = prove
 (`!s h z.
     tr_tensor_diagonal_scale s /\ (h,z) IN tr_tensor_diagonal_host_Site s
     ==> tr_tensor_diagonal_host_table s (h,tr_tensor_diagonal_host_pack s z) =
         tr_tensor_diagonal_host_sign s (h,z)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_table; TR_TENSOR_DIAGONAL_HOST_PACK_NE_HOT;
    tr_tensor_diagonal_host_encode; TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; IN_CROSS_FST_SND;
    TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_INJ]);;

let TR_TENSOR_DIAGONAL_HOST_TABLE_HOT = prove
 (`!s h. tr_tensor_diagonal_host_table s (h,tr_tensor_diagonal_host_hot s) =
         if SND (SND h) = 0 then &1 else &0`,
  REWRITE_TAC[tr_tensor_diagonal_host_table]);;

let TR_TENSOR_DIAGONAL_HOST_IN_SUPPORT = prove
 (`!s h c.
     ~(tr_tensor_diagonal_host_table s (h,c) = &0)
     ==> c = tr_tensor_diagonal_host_hot s \/
         ?z. z IN tr_tensor_diagonal_host_Star s /\ tr_tensor_diagonal_host_pack s z = c`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_table; tr_tensor_diagonal_host_encode;
    TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; IN_CROSS_FST_SND]);;

let TR_TENSOR_DIAGONAL_HOST_TABLE_ABS = prove
 (`!s h c. abs (tr_tensor_diagonal_host_table s (h,c)) <= &1`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_table; TR_TENSOR_DIAGONAL_HOST_SIGN_ABS]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_INVOC_EASY = prove
 (`!s w (U:X->bool) S k (a:X->((num->bool)#bool#num)#(num->num->bool)).
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_invoc_codec s) w U S k a <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k (\x. FST (a x)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_cables_codec s) w U S k (\x. SND (a x))`,
  REWRITE_TAC[tr_tensor_diagonal_scale_invoc_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_INVOC_IN = prove
 (`!s u. u IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_invoc_codec s)
         ==> FST u IN tr_tensor_diagonal_scale_header s /\ SND u IN tr_tensor_diagonal_scale_cables s /\
             SND (SND (FST u)) IN tr_tensor_diagonal_scale_pin s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; tr_tensor_diagonal_scale_invoc;
    tr_tensor_diagonal_scale_header;
    IN_CROSS_FST_SND]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_SCALE_DOMS = prove
 (`!s. tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_cables_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_cables_codec s) = tr_tensor_diagonal_scale_cables s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_pin_codec s) /\
       tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_scale_pin_codec s) = tr_tensor_diagonal_scale_pin s /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_scale_invoc_codec s)`,
  MESON_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLE_IN = prove
 (`!s (f:num->num->bool).
     RESTRICTION {d:num | d < tr_tensor_diagonal_scale_L s}
       (\d. RESTRICTION {j:num | j < tr_tensor_diagonal_scale_n s} (f d)) IN tr_tensor_diagonal_scale_cables s`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_cables; RESTRICTION_IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFIER_FAST = prove
 (`!s. tr_tensor_diagonal_scale s ==> tr_tensor_diagonal_host_fast s (tr_tensor_diagonal_host_verifier s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_fast] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_verifier; TR_TENSOR_DIAGONAL_HOST_TABLE_ABS]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_run; tr_tensor_diagonal_host_verifier;
              tr_tensor_diagonal_host_table; tr_tensor_diagonal_host_Site] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_scale_invoc_codec s`; `tr_tensor_diagonal_scale_B s 50`; `0`]
    TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_INVOC_EASY; TR_TENSOR_DIAGONAL_HOST_VERIFY_HEADER_EASY;
              ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_VERIFY_SCALE_DOMS) THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC
   `(tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_cables_codec s) * (0 + 2)) +
    (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pin_codec s) * (0 + 2) + 0 + 0 + 1) +
    (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_site_codec s) * 0 +
     (tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 50) +
      tr_tensor_diagonal_scale_B s (10 EXP 1100) +
      tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_invoc_codec s) * (0 + 2) + 2)) + 1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST; TR_TENSOR_DIAGONAL_HOST_VERIFY_INVOC_IN;
        tr_tensor_diagonal_host_hot; TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLE_IN];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_INVOC_IN];
        REWRITE_TAC[tr_tensor_diagonal_scale_pin; IN_ELIM_THM] THEN ARITH_TAC];
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_DIGITS_EXTEND THEN
      ASM_SIMP_TAC[ETA_AX; TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; TR_TENSOR_DIAGONAL_HOST_FAST_SITE;
                   REWRITE_RULE[tr_tensor_diagonal_host_Site] TR_TENSOR_DIAGONAL_HOST_EASY_ENCODE;
                   REWRITE_RULE[tr_tensor_diagonal_host_Site] TR_TENSOR_DIAGONAL_HOST_EASY_DECODE;
                   REWRITE_RULE[tr_tensor_diagonal_host_Site] TR_TENSOR_DIAGONAL_HOST_DIGITS_SIGN] THEN
      REWRITE_TAC[GSYM tr_tensor_diagonal_host_Site] THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; tr_tensor_diagonal_scale_invoc;
        IN_CROSS_FST_SND; tr_tensor_diagonal_host_encode; TR_TENSOR_DIAGONAL_HOST_VERIFY_SITE_IN;
        tr_tensor_diagonal_host_pack; TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLE_IN]];
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; TR_TENSOR_DIAGONAL_SCALE_CABLES_LEN] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_scale_invoc_codec s`; `0`;
                   `tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 9)`] TR_TENSOR_DIAGONAL_HOST_LEN_LE) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_FAST_INVOC_CODEC] THEN DISCH_TAC THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_invoc_codec s) <=
               tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 9)`;
       SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_PIN_LEN] []]);;

(* ------------------------------------------------------------------------- *)
(* Global cable compatibility.                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_hot_wire = new_definition
 `tr_tensor_diagonal_host_hot_wire s =
    RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p:num->bool. tr_tensor_diagonal_host_hot s)`;;

let tr_tensor_diagonal_host_wire = new_definition
 `tr_tensor_diagonal_host_wire s (z:(num->bool)->host_cert) =
    RESTRICTION (tr_tensor_diagonal_scale_pid s)
      (\p. tr_tensor_diagonal_host_pack s (tr_tensor_diagonal_host_star s z p))`;;

(* The hot wiring and the packed wirings are wirings.                        *)

let TR_TENSOR_DIAGONAL_HOST_VERIFY_HOT_APPLY = prove
 (`!s d j. d < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
           ==> tr_tensor_diagonal_host_hot s d j`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_hot; RESTRICTION; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRE_APPLY = prove
 (`!s (z:(num->bool)->host_cert) p d j.
     p IN tr_tensor_diagonal_scale_pid s /\ d < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> tr_tensor_diagonal_host_wire s z p d j =
         tr_tensor_diagonal_host_pair s (z p) (z (tr_tensor_diagonal_scale_neighbor s p d)) j`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_wire; RESTRICTION; TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY;
    tr_tensor_diagonal_host_star; tr_tensor_diagonal_host_look; tr_tensor_diagonal_option_elim]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_CONG = prove
 (`!s (w:num option->host_cert) w'.
     (!d. d IN tr_tensor_diagonal_host_dir s ==> w d = w' d)
     ==> tr_tensor_diagonal_host_pack s w = tr_tensor_diagonal_host_pack s w'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_pack; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_host_dir; IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_HOST_WIRINGS = prove
 (`!s z. tr_tensor_diagonal_scale s
         ==> tr_tensor_diagonal_host_hot_wire s IN tr_tensor_diagonal_scale_wiring s /\
             tr_tensor_diagonal_host_wire s z IN tr_tensor_diagonal_scale_wiring s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_wiring; IN_ELIM_THM; tr_tensor_diagonal_scale_paired] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_host_hot_wire; RESTRICTION_IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_host_hot; TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLE_IN];
    ASM_SMT_TAC[tr_tensor_diagonal_host_hot_wire; RESTRICTION;
      TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_HOT_APPLY];
    REWRITE_TAC[tr_tensor_diagonal_host_wire; RESTRICTION_IN_CARTESIAN_PRODUCT;
      tr_tensor_diagonal_host_pack; TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLE_IN];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRE_APPLY; TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID;
      TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR; TR_TENSOR_DIAGONAL_HOST_PAIR_REV]]);;

let TR_TENSOR_DIAGONAL_HOST_WIRE_NE = prove
 (`!s z. tr_tensor_diagonal_scale s ==> ~(tr_tensor_diagonal_host_wire s z = tr_tensor_diagonal_host_hot_wire s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(MP_TAC o C AP_THM `\i:num. ARB:bool`) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_wire; tr_tensor_diagonal_host_hot_wire; RESTRICTION;
    tr_tensor_diagonal_scale_pid; IN_ELIM_THM; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL;
    TR_TENSOR_DIAGONAL_HOST_PACK_NE_HOT]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_INJ = prove
 (`!s u u'. u IN tr_tensor_diagonal_host_state s /\ u' IN tr_tensor_diagonal_host_state s /\
            (!k. k IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_host_state_codec s)
                 ==> (tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) u k <=>
                      tr_tensor_diagonal_codec_val (tr_tensor_diagonal_host_state_codec s) u' k))
            ==> u = u'`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_STATE_CODEC; tr_tensor_diagonal_codec;
    tr_tensor_diagonal_host_state]);;

let TR_TENSOR_DIAGONAL_HOST_WIRE_INJECTIVE = prove
 (`!s z z'.
     tr_tensor_diagonal_scale s /\ z IN tr_tensor_diagonal_host_states s /\ z' IN tr_tensor_diagonal_host_states s /\
     tr_tensor_diagonal_host_wire s z = tr_tensor_diagonal_host_wire s z'
     ==> z = z'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_host_states]) THEN
  MATCH_MP_TAC(ISPECL [`tr_tensor_diagonal_scale_pid s`; `\p:num->bool. tr_tensor_diagonal_host_state s`]
    CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_INJ; IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX; TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRE_APPLY;
    TR_TENSOR_DIAGONAL_SCALE_L_POS]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRING_EQ = prove
 (`!s (c:(num->bool)->num->num->bool) c'.
     c IN cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s) /\
     c' IN cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s) /\
     (!p d j. p IN tr_tensor_diagonal_scale_pid s /\ d < tr_tensor_diagonal_scale_L s /\
              j < tr_tensor_diagonal_scale_n s ==> c p d j = c' p d j)
     ==> c = c'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_scale_cables; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_WIRE_CASES = prove
 (`!s c.
     tr_tensor_diagonal_scale s /\ c IN tr_tensor_diagonal_scale_wiring s /\
     (!p. p IN tr_tensor_diagonal_scale_pid s
          ==> c p = tr_tensor_diagonal_host_hot s \/
              ?z. z IN tr_tensor_diagonal_host_Star s /\ tr_tensor_diagonal_host_pack s z = c p)
     ==> c = tr_tensor_diagonal_host_hot_wire s \/
         ?z. z IN tr_tensor_diagonal_host_states s /\ tr_tensor_diagonal_host_wire s z = c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "hc"))) THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_wiring; IN_ELIM_THM; tr_tensor_diagonal_scale_paired] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ccp") (LABEL_TAC "pr")) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_middle s < tr_tensor_diagonal_scale_n s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_PAIR_MIDDLE]; ALL_TAC] THEN
  ASM_CASES_TAC `?p. p IN tr_tensor_diagonal_scale_pid s /\
                     (c:(num->bool)->num->num->bool) p = tr_tensor_diagonal_host_hot s` THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `p0:num->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!q. q IN tr_tensor_diagonal_scale_pid s
                      ==> (c:(num->bool)->num->num->bool) q = tr_tensor_diagonal_host_hot s` ASSUME_TAC THENL
     [X_GEN_TAC `q:num->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
                     `\q:num->bool. (c:(num->bool)->num->num->bool) q = tr_tensor_diagonal_host_hot s`;
                     `p0:num->bool`; `q:num->bool`] TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_INDUCT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`r:num->bool`; `d:num`] THEN STRIP_TAC THEN
      USE_THEN "hc" (fun th -> MP_TAC(MATCH_MP th (MATCH_MP TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID
         (CONJ (ASSUME `(r:num->bool) IN tr_tensor_diagonal_scale_pid s`) (ASSUME `d < tr_tensor_diagonal_scale_L s`))))) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (X_CHOOSE_THEN `y:num option->host_cert` STRIP_ASSUME_TAC)) THEN
      USE_THEN "pr" (MP_TAC o SPECL [`r:num->bool`; `d:num`;
                                     `tr_tensor_diagonal_scale_n s - 1 - tr_tensor_diagonal_host_middle s`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `tr_tensor_diagonal_scale_n s - 1 - (tr_tensor_diagonal_scale_n s - 1 - tr_tensor_diagonal_host_middle s) =
                    tr_tensor_diagonal_host_middle s` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
         rand(concl th) = `(c:(num->bool)->num->num->bool) (tr_tensor_diagonal_scale_neighbor s r d)`)) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_HOT_APPLY;
        TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY;
        TR_TENSOR_DIAGONAL_HOST_PAIR_MIDDLE];
      ASM_SMT_TAC[tr_tensor_diagonal_host_hot_wire; RESTRICTION_UNIQUE_ALT; IN_CARTESIAN_PRODUCT]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `!p. ?y. p IN tr_tensor_diagonal_scale_pid s
                          ==> y IN tr_tensor_diagonal_host_Star s /\
                              tr_tensor_diagonal_host_pack s y = (c:(num->bool)->num->num->bool) p` MP_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `y:(num->bool)->num option->host_cert` (LABEL_TAC "y"))] THEN
    SUBGOAL_THEN `!p d. p IN tr_tensor_diagonal_scale_pid s /\ d IN tr_tensor_diagonal_host_dir s
                        ==> (y:(num->bool)->num option->host_cert) p d IN tr_tensor_diagonal_host_state s` (LABEL_TAC "yt") THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_host_Star; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. (y:(num->bool)->num option->host_cert) p NONE)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_host_states; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      REPEAT STRIP_TAC THEN USE_THEN "yt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_NONE_DIR];
      ALL_TAC] THEN
    MATCH_MP_TAC(SPEC `s:tr_tensor_diagonal_scale` TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRING_EQ) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`;
                     `RESTRICTION (tr_tensor_diagonal_scale_pid s) (\p. (y:(num->bool)->num option->host_cert) p NONE)`]
        TR_TENSOR_DIAGONAL_HOST_WIRINGS) THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_scale_wiring; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "ccp" ACCEPT_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_scale_neighbor s p d IN tr_tensor_diagonal_scale_pid s` ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:(num->bool)->num option->host_cert) (tr_tensor_diagonal_scale_neighbor s p d) NONE = y p (SOME d)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPEC `s:tr_tensor_diagonal_scale` TR_TENSOR_DIAGONAL_HOST_VERIFY_STATE_INJ) THEN
      CONJ_TAC THENL [USE_THEN "yt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_NONE_DIR]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_host_dir; IN_IMAGE];
        ALL_TAC] THEN
      X_GEN_TAC `k:(num)option#((num+num+num#num+num#((1+num)+num))+num#num)+num#num#((num+num+num#num+num#((1+num)+num))+num#num)+num#num#(((1+1+num)+1+(1+num)+1+num)+num)+num#num+num#num#((((1+1+num)+1+(1+num)+1+num)+num)+num)` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL(SPECL [`s:tr_tensor_diagonal_scale`;
                             `(y:(num->bool)->num option->host_cert) (tr_tensor_diagonal_scale_neighbor s p d) NONE`;
                             `(y:(num->bool)->num option->host_cert) (tr_tensor_diagonal_scale_neighbor s p d) (SOME d)`]
        TR_TENSOR_DIAGONAL_HOST_PAIR_INDEX)) THEN
      MP_TAC(SPEC_ALL(SPECL [`s:tr_tensor_diagonal_scale`;
                             `(y:(num->bool)->num option->host_cert) p NONE`; `(y:(num->bool)->num option->host_cert) p (SOME d)`]
        TR_TENSOR_DIAGONAL_HOST_PAIR_REV_INDEX)) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR;
        TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRE_APPLY; RESTRICTION;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_APPLY]]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_NET_CHECK_CONG = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) p x v v'.
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N /\
     (!d. d IN tr_tensor_diagonal_host_dir s ==> v d = v' d)
     ==> (tr_tensor_diagonal_host_net_check s h N p x v <=> tr_tensor_diagonal_host_net_check s h N p x v')`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HNET_PI; tr_tensor_diagonal_host_net;
    TR_TENSOR_DIAGONAL_HNET_NONE_DIR; tr_tensor_diagonal_host_net_check]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CHECK_CONG = prove
 (`!s h (z:num option->host_cert) z'.
     (!d. d IN tr_tensor_diagonal_host_dir s ==> z d = z' d)
     ==> (tr_tensor_diagonal_host_check s h z <=> tr_tensor_diagonal_host_check s h z')`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_check; tr_tensor_diagonal_host_check_sorted;
              tr_tensor_diagonal_host_cargo_check] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_VERIFY_NET_CHECK_CONG; TR_TENSOR_DIAGONAL_HOST_SORTER_NET;
    TR_TENSOR_DIAGONAL_HOST_CARGO_NETS_OK; TR_TENSOR_DIAGONAL_HNET_NONE_DIR]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_TABLE_STAR = prove
 (`!s x i (z:(num->bool)->host_cert) p.
     tr_tensor_diagonal_scale s /\ i IN tr_tensor_diagonal_scale_pin s /\
     z IN tr_tensor_diagonal_host_states s /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_table s ((p,x p,i),tr_tensor_diagonal_host_wire s z p) =
         tr_tensor_diagonal_host_sign s ((p,x p,i),tr_tensor_diagonal_host_star s z p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_host_dir s
                    ==> RESTRICTION (tr_tensor_diagonal_host_dir s) (tr_tensor_diagonal_host_star s (z:(num->bool)->host_cert) p) d =
                        tr_tensor_diagonal_host_star s z p d` ASSUME_TAC THENL
   [SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_host_wire s (z:(num->bool)->host_cert) p =
                tr_tensor_diagonal_host_pack s
                  (RESTRICTION (tr_tensor_diagonal_host_dir s) (tr_tensor_diagonal_host_star s z p))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_wire; RESTRICTION;
     TR_TENSOR_DIAGONAL_HOST_VERIFY_PACK_CONG];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_HOST_TABLE_PACK o lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE_CODEC; IN_CROSS; tr_tensor_diagonal_scale_header;
    tr_tensor_diagonal_host_Star; RESTRICTION_IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_host_star;
    tr_tensor_diagonal_host_states; IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_HOST_LOOK_PID;
    TR_TENSOR_DIAGONAL_HOST_VERIFY_CHECK_CONG; tr_tensor_diagonal_host_sign;
      TR_TENSOR_DIAGONAL_HNET_NONE_DIR]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_STATES_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_host_states s)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_states] THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HOST_PID_FINITE; CONJUNCT2(CONJUNCT2(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_STATE_CODEC))]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLES_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_cables s)`,
  MESON_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRING_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_wiring s)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_wiring; FINITE_RESTRICT; FINITE_CARTESIAN_PRODUCT_FINITE;
    TR_TENSOR_DIAGONAL_HOST_PID_FINITE; TR_TENSOR_DIAGONAL_HOST_VERIFY_CABLES_FINITE]);;

let TR_TENSOR_DIAGONAL_HOST_VERIFIER_COUNT = prove
 (`!s x i.
     tr_tensor_diagonal_scale s /\ i IN tr_tensor_diagonal_scale_pin s
     ==> tr_tensor_diagonal_host_pin_counts s (tr_tensor_diagonal_host_verifier s) x i =
         (if i = 0 then &1 else &0) + tr_tensor_diagonal_host_score s x i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_HOST_STATE_COUNT] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_pin_counts; tr_tensor_diagonal_host_verifier] THEN
  MP_TAC(ISPECL [`(NONE:((num->bool)->host_cert)option) INSERT IMAGE SOME (tr_tensor_diagonal_host_states s)`;
                 `tr_tensor_diagonal_scale_wiring s`;
                 `\w. iproduct (tr_tensor_diagonal_scale_pid s)
                        (\p. tr_tensor_diagonal_host_table s ((p,(x:(num->bool)->bool) p,i),
                               tr_tensor_diagonal_option_elim (tr_tensor_diagonal_host_hot_wire s)
                                 (tr_tensor_diagonal_host_wire s) (w:((num->bool)->host_cert)option) p))`;
                 `\c:(num->bool)->num->num->bool. iproduct (tr_tensor_diagonal_scale_pid s)
                        (\p. tr_tensor_diagonal_host_table s ((p,(x:(num->bool)->bool) p,i),c p))`;
                 `tr_tensor_diagonal_option_elim (tr_tensor_diagonal_host_hot_wire s)
                    (tr_tensor_diagonal_host_wire s:((num->bool)->host_cert)->(num->bool)->num->num->bool)`]
    TR_TENSOR_DIAGONAL_HOST_TRANSPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; tr_tensor_diagonal_option_elim;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_WIRING_FINITE; FINITE_INSERT; FINITE_IMAGE;
      TR_TENSOR_DIAGONAL_HOST_VERIFY_STATES_FINITE; TR_TENSOR_DIAGONAL_HOST_WIRINGS] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; tr_tensor_diagonal_option_elim;
        TR_TENSOR_DIAGONAL_HOST_WIRE_NE; TR_TENSOR_DIAGONAL_HOST_WIRE_INJECTIVE];
      X_GEN_TAC `c:(num->bool)->num->num->bool` THEN STRIP_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_WIRE_CASES) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_IN_SUPPORT; IPRODUCT_EQ_0;
          TR_TENSOR_DIAGONAL_HOST_PID_FINITE];
        DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `z:(num->bool)->host_cert` STRIP_ASSUME_TAC)) THENL
         [EXISTS_TAC `NONE:((num->bool)->host_cert)option` THEN REWRITE_TAC[IN_INSERT; tr_tensor_diagonal_option_elim];
          EXISTS_TAC `SOME (z:(num->bool)->host_cert)` THEN
          ASM_SMT_TAC[IN_IMAGE; tr_tensor_diagonal_option_elim]]]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_IMAGE; TR_TENSOR_DIAGONAL_HOST_VERIFY_STATES_FINITE; IN_IMAGE;
    distinctness "option"; ISUM_IMAGE; injectivity "option"] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_option_elim] THEN
    TRANS_TAC EQ_TRANS `iproduct (tr_tensor_diagonal_scale_pid s) (\p:num->bool. if i = 0 then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_host_hot_wire; RESTRICTION; TR_TENSOR_DIAGONAL_HOST_TABLE_HOT];
      COND_CASES_TAC THEN SIMP_TAC[IPRODUCT_ONE; IPRODUCT_EQ_0;
        TR_TENSOR_DIAGONAL_HOST_PID_FINITE] THEN EXISTS_TAC `\i:num. ARB:bool` THEN
      REWRITE_TAC[tr_tensor_diagonal_scale_pid; IN_ELIM_THM;
                  TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]];
    ASM_SMT_TAC[ISUM_EQ; o_THM; tr_tensor_diagonal_option_elim; tr_tensor_diagonal_host_state_term;
      tr_tensor_diagonal_host_header; IPRODUCT_EQ; TR_TENSOR_DIAGONAL_HOST_VERIFY_TABLE_STAR]]);;
