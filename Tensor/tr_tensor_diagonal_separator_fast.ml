(* ------------------------------------------------------------------------- *)
(* The separator tests in the graded DSL: codecs of the separator labels     *)
(* (names, ports, sum rows, block headers, round labels, the alphabet        *)
(* tr_tensor_diagonal_separator_label M t), their recognition at grade 8     *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE), and the grades of the      *)
(* local tests: the tree and sum checks, the header statistics and checks of *)
(* a round, a round, and the whole separator test                            *)
(* (TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TEST), under generous room hypotheses  *)
(* on the budget.                                                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_separator_graded.ml,   *)
(* Tensor/tr_tensor_diagonal_separator_construction.ml,                      *)
(* Tensor/tr_tensor_diagonal_separator_round.ml and                          *)
(* Tensor/tr_tensor_diagonal_dsl.ml):                                        *)
(* - Codecs are the triples of Tensor/tr_tensor_diagonal_dsl.ml, built with  *)
(*   tr_tensor_diagonal_codec_fin, tr_tensor_diagonal_codec_prod and         *)
(*   tr_tensor_diagonal_codec_pi (bit types are sums and pairs; rename the   *)
(*   bits with tr_tensor_diagonal_codec_rebit for num bits, as               *)
(*   tr_tensor_diagonal_meso_scheme needs). The codecs of this file are      *)
(*   tr_tensor_diagonal_separator_fast_port (which is                        *)
(*   tr_tensor_diagonal_codec_fin 4), _label, _sum_row, _header, _round,     *)
(*   _round_input, _alphabet and _input.                                     *)
(*   TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS gives their validity and their *)
(*   domains (tr_tensor_diagonal_port,                                       *)
(*   tr_tensor_diagonal_separator_parent_label M, the alphabet of            *)
(*   tr_tensor_diagonal_separator_round_sums M,                              *)
(*   tr_tensor_diagonal_separator_round_header M,                            *)
(*   tr_tensor_diagonal_separator_round_label M,                             *)
(*   tr_tensor_diagonal_separator_label M t).                                *)
(* - Ports are numbers i < 4, trials numbers k < 1024, statistics members of *)
(*   tr_tensor_diagonal_separator_round_stat, dart statistics members of     *)
(*   tr_tensor_diagonal_separator_round_dart_stat; an index below t is a     *)
(*   number i < t (the next one is i + 1). The numbers of ports, trials and  *)
(*   statistics are CARD of the carriers.                                    *)
(* - Situations: as in Tensor/tr_tensor_diagonal_separator_graded.ml, the    *)
(*   carrier U : X->bool and a source S are explicit; environments are pairs *)
(*   (self, neighbours) with the neighbour of port i at SND e i (as in       *)
(*   Tensor/tr_tensor_diagonal_map.ml).                                      *)
(*   tr_tensor_diagonal_separator_fast_info U S n c e is a predicate (access *)
(*   to self, to the four neighbour labels and their ports).                 *)
(* - The numeric rules: TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE and      *)
(*   _PORT_CONST cite the first conjunct of                                  *)
(*   TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP; the other proofs use   *)
(*   TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL and                                *)
(*   TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE, _ADD, _LT, _LE, _EQ. All these  *)
(*   theorems are in Tensor/tr_tensor_diagonal_separator_numeric.ml. The     *)
(*   validity of budgets and sources is a hypothesis:                        *)
(*   tr_tensor_diagonal_graded_budget b and                                  *)
(*   tr_tensor_diagonal_graded_source S.                                     *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_separator_construction.ml";;
needs "Tensor/tr_tensor_diagonal_separator_graded.ml";;
needs "Tensor/tr_tensor_diagonal_separator_numeric.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ports and access to local environments.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_fast_port = new_definition
 `tr_tensor_diagonal_separator_fast_port = tr_tensor_diagonal_codec_fin 4`;;

let tr_tensor_diagonal_separator_fast_info = new_definition
 `tr_tensor_diagonal_separator_fast_info (U:X->bool) (S:(X)tr_tensor_diagonal_graded_source) n
      (c:diagonal_codec) (e:X->A#(num->A#num)) <=>
    tr_tensor_diagonal_graded_access U S n c (\s. FST (e s)) /\
    (!i. i < 4 ==> tr_tensor_diagonal_graded_access U S n c (\s. FST (SND (e s) i))) /\
    (!i. i < 4 ==> tr_tensor_diagonal_graded_access U S n tr_tensor_diagonal_separator_fast_port
                     (\s. SND (SND (e s) i)))`;;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG = prove
 (`!b n. tr_tensor_diagonal_graded_budget b ==> 4096 <= tr_tensor_diagonal_graded_budget_fuel b n`,
  SIMP_TAC[tr_tensor_diagonal_graded_budget]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORTS = prove
 (`!b. tr_tensor_diagonal_graded_budget b
       ==> CARD tr_tensor_diagonal_port <= tr_tensor_diagonal_graded_budget_fuel b 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG; tr_tensor_diagonal_port;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TRIALS = prove
 (`!b. tr_tensor_diagonal_graded_budget b
       ==> CARD tr_tensor_diagonal_separator_trial <= tr_tensor_diagonal_graded_budget_fuel b 0`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG) THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_trial; CARD_NUMSEG_LT] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STATS = prove
 (`!b. tr_tensor_diagonal_graded_budget b
       ==> CARD tr_tensor_diagonal_separator_round_stat <= tr_tensor_diagonal_graded_budget_fuel b 0`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG;
    TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_FOUR = prove
 (`!b. tr_tensor_diagonal_graded_budget b ==> 4 <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG) THEN
  DISCH_TAC THEN TRANS_TAC LE_TRANS `2 EXP 2` THEN CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Codecs of the separator labels.                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_separator_fast_label = new_definition
 `tr_tensor_diagonal_separator_fast_label M =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) tr_tensor_diagonal_separator_fast_port`;;

let tr_tensor_diagonal_separator_fast_sum_row = new_definition
 `tr_tensor_diagonal_separator_fast_sum_row M =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_separator_fast_label M)
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (M * 4 + 1))
         (tr_tensor_diagonal_codec_fin (M * 4 + 1)))`;;

let tr_tensor_diagonal_separator_fast_header = new_definition
 `tr_tensor_diagonal_separator_fast_header M =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M)
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (M + 1))
         (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (4 * M + 1))
            (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_trial
               (\k:num. tr_tensor_diagonal_codec_fin M))))`;;

let tr_tensor_diagonal_separator_fast_round = new_definition
 `tr_tensor_diagonal_separator_fast_round M =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_separator_fast_header M)
      (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_round_stat
         (\s:((num+num+num)option)option. tr_tensor_diagonal_separator_fast_sum_row M))`;;

let tr_tensor_diagonal_separator_fast_round_input = new_definition
 `tr_tensor_diagonal_separator_fast_round_input M =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M)
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_round M))`;;

let tr_tensor_diagonal_separator_fast_alphabet = new_definition
 `tr_tensor_diagonal_separator_fast_alphabet M t =
    tr_tensor_diagonal_codec_prod
      (tr_tensor_diagonal_codec_pi {i:num | i < t + 1} (\i:num. tr_tensor_diagonal_codec_fin M))
      (tr_tensor_diagonal_codec_pi {i:num | i < t} (\i:num. tr_tensor_diagonal_separator_fast_round M))`;;

let tr_tensor_diagonal_separator_fast_input = new_definition
 `tr_tensor_diagonal_separator_fast_input M t =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_alphabet M t)`;;

(* Validity and domains of the codecs.                                       *)

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS = prove
 (`!M t.
     tr_tensor_diagonal_codec tr_tensor_diagonal_separator_fast_port /\
     tr_tensor_diagonal_codec_dom tr_tensor_diagonal_separator_fast_port = tr_tensor_diagonal_port /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_label M) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_label M) =
     tr_tensor_diagonal_separator_parent_label M /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_sum_row M) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_sum_row M) =
     tr_tensor_diagonal_sum_scheme_alphabet (tr_tensor_diagonal_separator_round_sums M) /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_header M) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_header M) =
     tr_tensor_diagonal_separator_round_header M /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_round M) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_round M) =
     tr_tensor_diagonal_separator_round_label M /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_round_input M) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_round_input M) =
     {i:num | i < M} CROSS ({i:num | i < M} CROSS tr_tensor_diagonal_separator_round_label M) /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_alphabet M t) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_alphabet M t) =
     tr_tensor_diagonal_separator_label M t /\
     tr_tensor_diagonal_codec (tr_tensor_diagonal_separator_fast_input M t) /\
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_separator_fast_input M t) =
     {i:num | i < M} CROSS tr_tensor_diagonal_separator_label M t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_fast_input; tr_tensor_diagonal_separator_fast_round_input;
              tr_tensor_diagonal_separator_fast_alphabet; tr_tensor_diagonal_separator_fast_round;
              tr_tensor_diagonal_separator_fast_header; tr_tensor_diagonal_separator_fast_sum_row;
              tr_tensor_diagonal_separator_fast_label; tr_tensor_diagonal_separator_fast_port] THEN
  REPEAT CONJ_TAC THEN
  TRY(REPEAT(MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_CODEC_FIN ORELSE
             (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN CONJ_TAC) ORELSE
             (MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PI THEN
              REWRITE_TAC[tr_tensor_diagonal_separator_trial; FINITE_NUMSEG_LT;
                          TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD] THEN
              GEN_TAC THEN DISCH_TAC)) THEN NO_TAC) THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_label; tr_tensor_diagonal_separator_round_label;
    tr_tensor_diagonal_separator_block_label; tr_tensor_diagonal_separator_round_header;
    tr_tensor_diagonal_separator_round_sums; tr_tensor_diagonal_separator_parent_sum_scheme;
    tr_tensor_diagonal_sum_scheme_alphabet; TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_ROW_CROSS;
    TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_LABEL_CROSS; TR_TENSOR_DIAGONAL_SEPARATOR_GRADED_DOM_PROD;
    tr_tensor_diagonal_codec_pi; tr_tensor_diagonal_codec_fin; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
    tr_tensor_diagonal_port]);;

(* The alphabet is recognized at grade 8.                                    *)

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE_TAC : tactic =
  fun (asl,w) ->
    let b = rand(rator(rator w)) in
    let fuel0 = mk_comb(mk_comb(`tr_tensor_diagonal_graded_budget_fuel`,b),`0`) in
    let bud = ASSUME (mk_comb(`tr_tensor_diagonal_graded_budget`,b)) in
    let n1 = find (fun th -> is_forall(concl th) &&
                     (try fst(dest_const(fst(strip_comb(rand(snd(strip_forall(concl th))))))) =
                          "tr_tensor_diagonal_graded_recognize" with Failure _ -> false))
                  (map snd asl) in
    let norm th = CONV_RULE(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) th in
    let rec rc tm =
      let f,args = strip_comb tm in
      let nm = fst(dest_const f) in
      if nm = "tr_tensor_diagonal_codec_fin" then
        let k = hd args in
        (SPEC k TR_TENSOR_DIAGONAL_CODEC_FIN,
         MP (SPEC k n1) (ASSUME (mk_binop `(<=):num->num->bool` k (mk_binop `(EXP):num->num->num` `2` fuel0))))
      else if nm = "tr_tensor_diagonal_codec_prod" then
        let (cv1,r1) = rc (el 0 args) and (cv2,r2) = rc (el 1 args) in
        (MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cv1 cv2),
         norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_RECOGNIZE_PROD (CONJ bud (CONJ cv1 (CONJ cv2 (CONJ r1 r2))))))
      else if nm = "tr_tensor_diagonal_codec_pi" then
        let ix = el 0 args and lam = el 1 args in
        let v,body = dest_abs lam in
        let (cv,r) = rc body in
        let fin = ASSUME (mk_comb(mk_const("FINITE",[type_of v,aty]),ix)) in
        let card = ASSUME (mk_binop `(<=):num->num->bool` (mk_comb(mk_const("CARD",[type_of v,aty]),ix)) fuel0) in
        let cpi = CONV_RULE(ONCE_DEPTH_CONV BETA_CONV) (ISPECL [ix; lam] TR_TENSOR_DIAGONAL_CODEC_PI) in
        (MP cpi (CONJ fin (GEN v (DISCH (mk_comb(mk_comb(mk_const("IN",[type_of v,aty]),v),ix)) cv))),
         norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_RECOGNIZE_ARRAY (CONJ bud (CONJ cv (CONJ fin (CONJ r card))))))
      else failwith "rc" in
    let c = rand w in
    ACCEPT_TAC (snd (rc c)) (asl,w);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE = prove
 (`!b M t.
     tr_tensor_diagonal_graded_budget b /\
     4 * M + 1 <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
     t + 1 <= tr_tensor_diagonal_graded_budget_fuel b 0
     ==> tr_tensor_diagonal_graded_recognize b 8 (tr_tensor_diagonal_separator_fast_alphabet M t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_FOUR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TRIALS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STATS) THEN
  MP_TAC(CONJUNCT1 TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP) THEN
  DISCH_THEN(MP_TAC o SPEC `b:tr_tensor_diagonal_graded_budget`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `M <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
    M + 1 <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
    M * 4 + 1 <= 2 EXP tr_tensor_diagonal_graded_budget_fuel b 0 /\
    FINITE {i:num | i < t + 1} /\ CARD {i:num | i < t + 1} <= tr_tensor_diagonal_graded_budget_fuel b 0 /\
    FINITE {i:num | i < t} /\ CARD {i:num | i < t} <= tr_tensor_diagonal_graded_budget_fuel b 0 /\
    FINITE tr_tensor_diagonal_separator_trial /\ FINITE tr_tensor_diagonal_separator_round_stat`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD;
                tr_tensor_diagonal_separator_trial] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_fast_alphabet; tr_tensor_diagonal_separator_fast_round;
              tr_tensor_diagonal_separator_fast_header; tr_tensor_diagonal_separator_fast_sum_row;
              tr_tensor_diagonal_separator_fast_label; tr_tensor_diagonal_separator_fast_port] THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_FAST_RECOGNIZE_TAC);;

let sfast_norm th =
  let th1 = BETA_RULE th in
  let c = concl th1 in
  let f,args = strip_comb c in
  let nm = fst(dest_const f) in
  if nm = "tr_tensor_diagonal_graded_access" then
    CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV))) th1
  else CONV_RULE(RATOR_CONV(RAND_CONV NUM_REDUCE_CONV)) th1;;

let sfast_add src a1 a2 =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_ADD
               (CONJ src (CONJ a1 a2)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_NSUM4 = prove
 (`!f. nsum {i:num | i < 4} f = ((f 0 + f 1) + f 2) + f 3`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_PARENT_NSUM4; ADD_AC]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ADD4 = prove
 (`!(U:X->bool) S n (x:num->X->num).
     tr_tensor_diagonal_graded_source S /\
     (!i. i < 4 ==> tr_tensor_diagonal_graded_amount U S n (x i))
     ==> tr_tensor_diagonal_graded_amount U S (n + 3) (\s. nsum {i:num | i < 4} (\i. x i s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_NSUM4] THEN
  (fun (asl,w) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let h = ASSUME `!i. i < 4 ==> tr_tensor_diagonal_graded_amount (U:X->bool) S n ((x:num->X->num) i)` in
     let hi k = MP (SPEC k h) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` k `4`))) in
     let a = sfast_add src (sfast_add src (sfast_add src (hi `0`) (hi `1`))
                                          (hi `2`)) (hi `3`) in
     let a' = MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_MONO
                (CONJ src (CONJ a (ARITH_RULE `MAX (MAX (MAX n n + 1) n + 1) n + 1 <= n + 3`))) in
     ACCEPT_TAC a' (asl,w)));;

(* ------------------------------------------------------------------------- *)
(* Tree checks.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET = prove
 (`!S:(X)tr_tensor_diagonal_graded_source.
     tr_tensor_diagonal_graded_source S ==> tr_tensor_diagonal_graded_budget (tr_tensor_diagonal_graded_source_b S)`,
  REWRITE_TAC[tr_tensor_diagonal_graded_source]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_CONST = prove
 (`!(U:X->bool) S i.
     tr_tensor_diagonal_graded_source S /\ i < 4
     ==> tr_tensor_diagonal_graded_access U S 1 tr_tensor_diagonal_separator_fast_port (\s. i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET) THEN
  REWRITE_TAC[tr_tensor_diagonal_graded_access; TR_TENSOR_DIAGONAL_CODEC_EASY_CONST] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_separator_fast_port; tr_tensor_diagonal_codec_fin;
      tr_tensor_diagonal_codec_dom; IN_ELIM_THM];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRADED_NUMERIC_ASSEMBLY_STEP;
      TR_TENSOR_DIAGONAL_SEPARATOR_FAST_FOUR;
      tr_tensor_diagonal_graded_recognize; tr_tensor_diagonal_codec_fast;
        tr_tensor_diagonal_separator_fast_port]]);;

let sfast_val src acc =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_VAL (CONJ src acc));;

let sfast_le src a1 a2 =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_LE
               (CONJ src (CONJ a1 a2)));;

let sfast_eq src a1 a2 =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_EQ
               (CONJ src (CONJ a1 a2)));;

let sfast_and src q1 q2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_QUERY_AND (CONJ src (CONJ q1 q2)));;

let sfast_imp src q1 q2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_QUERY_IMP (CONJ src (CONJ q1 q2)));;

let sfast_not src q = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_QUERY_NOT (CONJ src q));;

let sfast_aeqc src cv acc ain = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_EQ_CONST (CONJ src (CONJ cv (CONJ acc ain))));;

let sfast_fst cv1 cv2 acc = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_FST (CONJ cv1 (CONJ cv2 acc)));;

let sfast_snd cv1 cv2 acc = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_SND (CONJ cv1 (CONJ cv2 acc)));;

let sfast_tiny u src k =
  let th = ISPECL [u; rand(concl src); k] TR_TENSOR_DIAGONAL_GRADED_AMOUNT_TINY in
  MP th (CONJ src (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` k `4096`))));;

let sfast_mono src th m =
  let c = concl th in
  let f,args = strip_comb c in
  let nm = fst(dest_const f) in
  let n = if nm = "tr_tensor_diagonal_graded_access" then el 2 args else el 2 args in
  let le = EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` n m)) in
  let rule = if nm = "tr_tensor_diagonal_graded_query" then TR_TENSOR_DIAGONAL_GRADED_QUERY_MONO
             else if nm = "tr_tensor_diagonal_graded_amount" then TR_TENSOR_DIAGONAL_GRADED_AMOUNT_MONO
             else TR_TENSOR_DIAGONAL_GRADED_ACCESS_MONO in
  MATCH_MP rule (CONJ src (CONJ th le));;

let sfast_all src fin card fam =
  let i,body = dest_forall(concl fam) in
  let q = rand body in
  let f,args = strip_comb q in
  let u = el 0 args and s = el 1 args and n = el 2 args and p = el 3 args in
  let ix = rand(rand(rator body)) in
  let r = mk_abs(i,p) in
  let rule = ISPECL [u; s; n; r; ix] TR_TENSOR_DIAGONAL_GRADED_QUERY_ALL in
  let rule' = CONV_RULE(DEPTH_CONV BETA_CONV) rule in
  sfast_norm (MP rule' (CONJ src (CONJ fin (CONJ card fam))));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM = prove
 (`!i. i IN tr_tensor_diagonal_port <=> i < 4`,
  REWRITE_TAC[tr_tensor_diagonal_port; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS = prove
 (`FINITE tr_tensor_diagonal_port /\
   tr_tensor_diagonal_codec tr_tensor_diagonal_separator_fast_port /\
   tr_tensor_diagonal_codec_dom tr_tensor_diagonal_separator_fast_port = tr_tensor_diagonal_port`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS; tr_tensor_diagonal_port;
    FINITE_NUMSEG_LT]);;

let sfast_fam_port iv th =
  let mem = SPEC iv TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM in
  let hyp = UNDISCH(fst(EQ_IMP_RULE mem)) in
  GEN iv (DISCH (lhand(concl mem)) (PROVE_HYP hyp th));;

let sfast_port_in k =
  EQ_MP (SYM (AP_TERM (mk_comb(`(IN):num->(num->bool)->bool`,k))
                (CONJUNCT2(CONJUNCT2 TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS))))
        (EQ_MP (SYM(SPEC k TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM))
               (if is_var k then ASSUME (mk_binop `(<):num->num->bool` k `4`)
                else EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` k `4`))));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PARENT_TEST = prove
 (`!(U:X->bool) S M (e:X->(num#num)#(num->(num#num)#num)) r.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_separator_fast_info U S 14 (tr_tensor_diagonal_separator_fast_label M) e /\
     tr_tensor_diagonal_graded_query U S 14 (\s. r s)
     ==> tr_tensor_diagonal_graded_query U S 23 (\s. tr_tensor_diagonal_separator_parent_test (e s) (r s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,w) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_separator_fast_label]
       (ASSUME `tr_tensor_diagonal_separator_fast_info (U:X->bool) S 14 (tr_tensor_diagonal_separator_fast_label M)
                  (e:X->(num#num)#(num->(num#num)#num))`) in
     let self,rest = CONJ_PAIR info in
     let nbrs,_ = CONJ_PAIR rest in
     let hr = ASSUME `tr_tensor_diagonal_graded_query (U:X->bool) S 14 (\s. (r:X->bool) s)` in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let finp,cvrest = CONJ_PAIR TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS in
     let cvP = CONJUNCT1 cvrest in
     let ports = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORTS bud in
     let uu = `U:X->bool` and iv = `i:num` in
     let depth = sfast_val src (sfast_fst cvM cvP self) in
     let nbr = MP (SPEC iv nbrs) (ASSUME `i < 4`) in
     let up = sfast_add src (sfast_val src (sfast_fst cvM cvP nbr))
                (sfast_tiny uu src `1`) in
     let p = sfast_snd cvM cvP self in
     let all1 = sfast_all src finp ports
                  (sfast_fam_port iv (sfast_le src depth up)) in
     let atroot = sfast_imp src hr
                    (sfast_and src (sfast_eq src depth (sfast_tiny uu src `0`))
                                                (sfast_aeqc src cvP p (sfast_port_in `0`))) in
     let chosen = sfast_all src finp ports
                    (sfast_fam_port iv
                       (sfast_imp src (sfast_aeqc src cvP p (sfast_port_in iv))
                                      (sfast_eq src depth up))) in
     let pc = MP (ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; iv] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_CONST)
                 (CONJ src (ASSUME `i < 4`)) in
     let tie = sfast_all src finp ports
                 (sfast_fam_port iv (sfast_imp src (sfast_eq src depth up)
                   (sfast_le src
                     (sfast_val src (REWRITE_RULE
                        [tr_tensor_diagonal_separator_fast_port] p))
                     (sfast_val src (REWRITE_RULE
                        [tr_tensor_diagonal_separator_fast_port] pc))))) in
     let notroot = sfast_not src hr in
     let res = sfast_and src all1 (sfast_and src atroot (sfast_imp src notroot (sfast_and src chosen tie))) in
     let res23 = sfast_mono src res `23` in
     let ptyp = CONJUNCT1 (REWRITE_RULE[tr_tensor_diagonal_graded_access] p) in
     (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN
      EXISTS_TAC (rand(concl res23)) THEN CONJ_TAC THENL
       [ACCEPT_TAC res23;
        X_GEN_TAC `s:X` THEN DISCH_TAC THEN
        MP_TAC(MP (SPEC `s:X` ptyp) (ASSUME `(s:X) IN U`)) THEN
        ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS;
          TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM;
          tr_tensor_diagonal_separator_parent_test; tr_tensor_diagonal_separator_parent_depth]])
            (asl,w)));;

let sfast_aeq src cv a1 a2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_EQ (CONJ src (CONJ cv (CONJ a1 a2))));;

let sfast_ite src q a1 a2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_ITE (CONJ src (CONJ q (CONJ a1 a2))));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_INFO_MAP = prove
 (`!(U:X->bool) S n (c:diagonal_codec) (f:C->A) (e:X->C#(num->C#num)).
     tr_tensor_diagonal_graded_access U S n c (\s. f (FST (e s))) /\
     (!i. i < 4 ==> tr_tensor_diagonal_graded_access U S n c (\s. f (FST (SND (e s) i)))) /\
     (!i. i < 4 ==> tr_tensor_diagonal_graded_access U S n tr_tensor_diagonal_separator_fast_port
                      (\s. SND (SND (e s) i)))
     ==> tr_tensor_diagonal_separator_fast_info U S n c (\s. tr_tensor_diagonal_env_map f (e s))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_separator_fast_info; TR_TENSOR_DIAGONAL_ENV_SELF_MAP;
    TR_TENSOR_DIAGONAL_ENV_NBR_MAP]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SUM_TEST = prove
 (`!(U:X->bool) S M (e:X->((num#num)#num#num)#(num->((num#num)#num#num)#num)) r w.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_separator_fast_info U S 14 (tr_tensor_diagonal_separator_fast_sum_row M) e /\
     tr_tensor_diagonal_graded_query U S 14 (\s. r s) /\ tr_tensor_diagonal_graded_amount U S 24 w
     ==> tr_tensor_diagonal_graded_query U S 28
           (\s. tr_tensor_diagonal_sum_scheme_test (tr_tensor_diagonal_separator_round_sums M) (e s) (r s) (w s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_separator_fast_sum_row]
       (ASSUME `tr_tensor_diagonal_separator_fast_info (U:X->bool) S 14 (tr_tensor_diagonal_separator_fast_sum_row M)
                  (e:X->((num#num)#num#num)#(num->((num#num)#num#num)#num))`) in
     let self,rest = CONJ_PAIR info in
     let nbrs,sides = CONJ_PAIR rest in
     let hr = ASSUME `tr_tensor_diagonal_graded_query (U:X->bool) S 14 (\s. (r:X->bool) s)` in
     let hw = ASSUME `tr_tensor_diagonal_graded_amount (U:X->bool) S 24 (w:X->num)` in
     let codecs = SPECL [`M:num`; `0`] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS in
     let cvL = CONJUNCT1(CONJUNCT2(CONJUNCT2 codecs)) in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let cvT = SPEC `M * 4 + 1` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let cvTT = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvT cvT) in
     let finp,cvrest = CONJ_PAIR TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS in
     let cvP = CONJUNCT1 cvrest in
     let ports = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORTS bud in
     let uu = `U:X->bool` and iv = `i:num` in
     let ilt = ASSUME `i < 4` in
     let nb = MP (SPEC iv nbrs) ilt in
     let side = MP (SPEC iv sides) ilt in
     let labinfo = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_INFO_MAP
        (CONJ (sfast_fst cvL cvTT self)
          (CONJ (GEN iv (DISCH `i < 4` (sfast_fst cvL cvTT nb))) sides)) in
     let pt = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PARENT_TEST
                           (CONJ src (CONJ labinfo hr))) in
     let pl = REWRITE_RULE[tr_tensor_diagonal_separator_fast_label] (sfast_fst cvL cvTT nb) in
     let dep = sfast_val src (sfast_fst cvM cvP pl) in
     let sends = sfast_and src
                   (sfast_not src (sfast_eq src dep (sfast_tiny uu src `0`)))
                             (sfast_aeq src cvP side (sfast_snd cvM cvP pl)) in
     let sub_i = sfast_val src (sfast_fst cvT cvT (sfast_snd cvL cvTT nb)) in
     let rd = sfast_ite src sends sub_i (sfast_tiny uu src `0`) in
     let rdeq = prove(mk_eq(rand(concl rd),
                  `\s:X. tr_tensor_diagonal_separator_parent_read
                           ((e:X->((num#num)#num#num)#(num->((num#num)#num#num)#num)) s) i`),
                  REWRITE_TAC[tr_tensor_diagonal_separator_parent_read;
                              tr_tensor_diagonal_separator_parent_sends; tr_tensor_diagonal_separator_parent_depth]) in
     let rd' = GEN iv (DISCH `i < 4` (EQ_MP (AP_TERM (rator(concl rd)) rdeq) rd)) in
     let add4 = ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; `18`;
                        `\i s. tr_tensor_diagonal_separator_parent_read
                                 ((e:X->((num#num)#num#num)#(num->((num#num)#num#num)#num)) s) i`]
                       TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ADD4 in
     let sum = sfast_norm (MP (BETA_RULE add4) (CONJ src (BETA_RULE rd'))) in
     let subtree = sfast_fst cvT cvT (sfast_snd cvL cvTT self) in
     let total = sfast_snd cvT cvT (sfast_snd cvL cvTT self) in
     let eqq = sfast_eq src (sfast_val src subtree) (sfast_add src hw sum) in
     let base = sfast_imp src hr
                  (sfast_eq src (sfast_val src total)
                                (sfast_val src subtree)) in
     let agree = sfast_all src finp ports
                   (sfast_fam_port iv (sfast_aeq src cvT total (sfast_snd cvT cvT (sfast_snd cvL cvTT nb)))) in
     let res = sfast_and src (sfast_and src pt eqq) (sfast_and src base agree) in
     let res28 = sfast_mono src res `28` in
     (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN
      EXISTS_TAC (rand(concl res28)) THEN CONJ_TAC THENL
       [ACCEPT_TAC res28;
        X_GEN_TAC `s:X` THEN DISCH_TAC THEN
        REWRITE_TAC[tr_tensor_diagonal_separator_round_sums; tr_tensor_diagonal_separator_parent_sum_scheme;
                    tr_tensor_diagonal_sum_scheme_test; tr_tensor_diagonal_separator_parent_count_check;
                    tr_tensor_diagonal_separator_parent_check; TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM] THEN
        REWRITE_TAC[CONJ_ACI]]) (asl,gw)));;

let sfast_prod src cv1 cv2 a1 a2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_PROD (CONJ src (CONJ cv1 (CONJ cv2 (CONJ a1 a2)))));;

let sfast_aite src q a1 a2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_ITE (CONJ src (CONJ q (CONJ a1 a2))));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MASK = prove
 (`!(U:X->bool) S M (c:diagonal_codec) (e:X->(num#A)#(num->(num#A)#num)).
     tr_tensor_diagonal_graded_source S /\ tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_separator_fast_info U S 12 (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) c) e
     ==> tr_tensor_diagonal_separator_fast_info U S 14 c (\s. tr_tensor_diagonal_separator_block_mask (e s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_separator_block_mask;
    RESTRICTION; TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM] THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let cvc = ASSUME `tr_tensor_diagonal_codec (c:diagonal_codec)` in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info]
       (ASSUME `tr_tensor_diagonal_separator_fast_info (U:X->bool) S 12
                  (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (c:diagonal_codec))
                  (e:X->(num#A)#(num->(num#A)#num))`) in
     let self,rest = CONJ_PAIR info in
     let nbrs,sides = CONJ_PAIR rest in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let finp,cvrest = CONJ_PAIR TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS in
     let cvP = CONJUNCT1 cvrest in
     let cvCP = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvc cvP) in
     let uu = `U:X->bool` and iv = `i:num` in
     let ilt = ASSUME `i < 4` in
     let nb = MP (SPEC iv nbrs) ilt and side = MP (SPEC iv sides) ilt in
     let pc = MP (ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; iv] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_CONST)
                 (CONJ src ilt) in
     let next = sfast_aite src (sfast_aeq src cvM (sfast_fst cvM cvc nb) (sfast_fst cvM cvc self))
                  (sfast_prod src cvc cvP (sfast_snd cvM cvc nb) side)
                  (sfast_prod src cvc cvP (sfast_snd cvM cvc self) pc) in
     let selfc = sfast_mono src (sfast_snd cvM cvc self) `14` in
     let n1 = GEN iv (DISCH `i < 4` (sfast_fst cvc cvP next)) in
     let n2 = GEN iv (DISCH `i < 4` (sfast_snd cvc cvP next)) in
     (REPEAT CONJ_TAC THENL [ACCEPT_TAC selfc; ACCEPT_TAC n1; ACCEPT_TAC n2]) (asl,gw)));;

(* ------------------------------------------------------------------------- *)
(* Header statistics and checks.                                             *)
(* ------------------------------------------------------------------------- *)

let sfast_scale src a kle =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_SCALE
               (CONJ src (CONJ a kle)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HEADER_CODECS = prove
 (`!M. tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_trial
                                    (\k:num. tr_tensor_diagonal_codec_fin M)) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (4 * M + 1))
          (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_trial (\k:num. tr_tensor_diagonal_codec_fin M))) /\
       tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (M + 1))
          (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin (4 * M + 1))
             (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_trial (\k:num. tr_tensor_diagonal_codec_fin M)))) /\
       FINITE tr_tensor_diagonal_separator_trial`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PI; tr_tensor_diagonal_separator_trial; FINITE_NUMSEG_LT;
    TR_TENSOR_DIAGONAL_CODEC_FIN; TR_TENSOR_DIAGONAL_CODEC_PROD]);;

let sfast_header_parts mm h =
  let hc = SPEC mm TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HEADER_CODECS in
  let cvA,r1 = CONJ_PAIR hc in
  let cvDA,r2 = CONJ_PAIR r1 in
  let cvVDA,_ = CONJ_PAIR r2 in
  let cvM = SPEC mm TR_TENSOR_DIAGONAL_CODEC_FIN
  and cvM1 = SPEC (mk_binop `(+):num->num->num` mm `1`) TR_TENSOR_DIAGONAL_CODEC_FIN
  and cv4M = SPEC (mk_binop `(+):num->num->num` (mk_binop `( * ):num->num->num` `4` mm) `1`) TR_TENSOR_DIAGONAL_CODEC_FIN in
  let h' = REWRITE_RULE[tr_tensor_diagonal_separator_fast_header] h in
  let ha = sfast_fst cvM cvVDA h' in
  let hr1 = sfast_snd cvM cvVDA h' in
  let hv = sfast_fst cvM1 cvDA hr1 in
  let hr2 = sfast_snd cvM1 cvDA hr1 in
  let hd = sfast_fst cv4M cvA hr2 in
  let hq = sfast_snd cv4M cvA hr2 in
  (ha,hv,hd,hq);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_LOAD = prove
 (`!(U:X->bool) S M Q (a:X->num#num#num#(num->num)).
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_separator_fast_header M) a /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_amount U S 14 (\s. tr_tensor_diagonal_separator_round_load_of Q (a s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_round_load_of; tr_tensor_diagonal_separator_round_deg_of;
              tr_tensor_diagonal_separator_round_vol_of] THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let h = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_separator_fast_header M)
                       (a:X->num#num#num#(num->num))` in
     let (_,hv,hd,_) = sfast_header_parts `M:num` h in
     let qle = MATCH_MP (ARITH_RULE `1024 * Q <= x ==> Q <= x`)
                  (ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                        (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0`) in
     let res = sfast_add src (sfast_scale src (sfast_val src hd) qle)
                 (sfast_val src hv) in
     ACCEPT_TAC res (asl,gw)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_DART_STAT_CASES = prove
 (`!st. st IN tr_tensor_diagonal_separator_round_dart_stat <=>
        st = NONE \/
        (?k. k < 1024 /\ st = SOME (INL k)) \/ (?k. k < 1024 /\ st = SOME (INR (INL k))) \/
        (?k. k < 1024 /\ st = SOME (INR (INR k)))`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_dart_stat; IN_INSERT; IN_UNION; IN_IMAGE;
              tr_tensor_diagonal_separator_trial; IN_ELIM_THM; tr_tensor_diagonal_separator_round_less;
              tr_tensor_diagonal_separator_round_mass; tr_tensor_diagonal_separator_round_eligible] THEN
  MESON_TAC[]);;

let sfast_lt src a1 a2 =
  sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_AMOUNT_LT
               (CONJ src (CONJ a1 a2)));;

let sfast_or src q1 q2 = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_QUERY_OR (CONJ src (CONJ q1 q2)));;

let sfast_get fin cv acc iin = sfast_norm (MATCH_MP TR_TENSOR_DIAGONAL_GRADED_ACCESS_GET (CONJ fin (CONJ cv (CONJ acc iin))));;

let sfast_counts_tac : tactic =
  fun (asl,gw) ->
    let src = ASSUME `tr_tensor_diagonal_graded_source
                        (S:(X)tr_tensor_diagonal_graded_source)` in
    let hi = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_codec_fin M) (i:X->num)`
    and ha = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_separator_fast_header M)
                       (a:X->num#num#num#(num->num))`
    and hj = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_codec_fin M) (j:X->num)`
    and hb = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_separator_fast_header M)
                       (b:X->num#num#num#(num->num))`
    and room = ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                    (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
    let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
    let fint = CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HEADER_CODECS))) in
    let (_,_,_,hq) = sfast_header_parts `M:num` ha in
    let kin = EQ_MP (SYM(REWRITE_CONV[tr_tensor_diagonal_separator_trial; IN_ELIM_THM]
                         `(k:num) IN tr_tensor_diagonal_separator_trial`)) (ASSUME `k < 1024`) in
    let tget = sfast_get fint cvM hq kin in
    let la = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_LOAD
               (CONJ src (CONJ ha room))
    and lb = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_LOAD
               (CONJ src (CONJ hb room)) in
    let la = BETA_RULE la and lb = BETA_RULE lb in
    let (hbn,_,_,_) = sfast_header_parts `M:num` hb in
    let c1 = sfast_lt src (sfast_val src hj) (sfast_val src tget) in
    let c2 = sfast_aeq src cvM hj tget in
    let earlier = sfast_or src (sfast_lt src la lb)
                    (sfast_and src (sfast_eq src lb la)
                       (sfast_lt src (sfast_val src hj) (sfast_val src hi))) in
    let c3 = sfast_and src (sfast_aeq src cvM hj tget) (sfast_and src earlier (sfast_aeq src cvM hbn hj)) in
    let tryit th =
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN EXISTS_TAC (rand(concl (sfast_mono src th `19`))) THEN
      CONJ_TAC THENL [ACCEPT_TAC (sfast_mono src th `19`);
                      BETA_TAC THEN
                      REWRITE_TAC[tr_tensor_diagonal_separator_round_counts; tr_tensor_diagonal_separator_round_targets_of;
                                  tr_tensor_diagonal_separator_before] THEN
                      REWRITE_TAC[CONJ_ACI; DISJ_ACI] THEN NO_TAC] in
    FIRST [tryit c1; tryit c2; tryit c3] (asl,gw);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_COUNTS = prove
 (`!(U:X->bool) S M Q (i:X->num) (a:X->num#num#num#(num->num)) (j:X->num) (b:X->num#num#num#(num->num)) st.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_codec_fin M) i /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_separator_fast_header M) a /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_codec_fin M) j /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_separator_fast_header M) b /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 /\
     st IN tr_tensor_diagonal_separator_round_dart_stat
     ==> tr_tensor_diagonal_graded_query U S 19
           (\u. tr_tensor_diagonal_separator_round_counts Q (i u) (a u) (j u) (b u) st)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_DART_STAT_CASES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[tr_tensor_diagonal_separator_round_counts] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_MONO THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_GRADED_QUERY_CONST; LE_0];
    sfast_counts_tac; sfast_counts_tac; sfast_counts_tac]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STAT_CASES = prove
 (`!st. st IN tr_tensor_diagonal_separator_round_stat <=>
        st = NONE \/ (?s. s IN tr_tensor_diagonal_separator_round_dart_stat /\ st = SOME s)`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_stat; IN_INSERT; IN_IMAGE] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_WEIGHT = prove
 (`!(U:X->bool) S M Q (e:X->(num#num#num#num#(num->num))#(num->(num#num#num#num#(num->num))#num)) st.
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_separator_fast_info U S 12
       (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_header M)) e /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 /\
     st IN tr_tensor_diagonal_separator_round_stat
     ==> tr_tensor_diagonal_graded_amount U S 24 (\u. tr_tensor_diagonal_separator_round_weight Q (e u) st)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STAT_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_separator_round_weight] THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_AMOUNT_MONO THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRADED_AMOUNT_TINY; ARITH];
    ALL_TAC] THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info]
       (ASSUME `tr_tensor_diagonal_separator_fast_info (U:X->bool) S 12
                  (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_header M))
                  (e:X->(num#num#num#num#(num->num))#(num->(num#num#num#num#(num->num))#num))`) in
     let self,rest = CONJ_PAIR info in
     let nbrs,_ = CONJ_PAIR rest in
     let room = ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                    (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
     let sin = ASSUME `(s:(num+num+num)option) IN tr_tensor_diagonal_separator_round_dart_stat` in
     let codecs = SPECL [`M:num`; `0`] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS in
     let cvH = funpow 6 CONJUNCT2 codecs |> CONJUNCT1 in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let uu = `U:X->bool` and tv = `t:num` in
     let nb = MP (SPEC tv nbrs) (ASSUME `t < 4`) in
     let ia = sfast_fst cvM cvH self and aa = sfast_snd cvM cvH self in
     let ja = sfast_fst cvM cvH nb and ba = sfast_snd cvM cvH nb in
     let cnt = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_COUNTS
                 (CONJ src (CONJ ia (CONJ aa (CONJ ja
                    (CONJ ba (CONJ room sin))))))) in
     let chosen = sfast_and src (sfast_not src (sfast_aeq src cvM ia ja)) cnt in
     let it = sfast_ite src chosen (sfast_tiny uu src `1`) (sfast_tiny uu src `0`) in
     let fam = GEN tv (DISCH `t < 4` it) in
     let x = mk_abs(tv, rand(concl it)) in
     let add4 = ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; `21`; x] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ADD4 in
     let res = sfast_norm (MP (BETA_RULE add4) (CONJ src fam)) in
     ACCEPT_TAC res (asl,gw)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_EXP_1024 = prove
 (`!f. 4096 <= f ==> 1024 <= 2 EXP f`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `2 EXP 10` THEN CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HIT = prove
 (`!(U:X->bool) S M (i:X->num) k (d:X->num) (x:X->num) (lo:X->num) (ms:X->num).
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_codec_fin M) i /\ k < 1024 /\
     tr_tensor_diagonal_graded_amount U S 12 d /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_codec_fin M) x /\
     tr_tensor_diagonal_graded_amount U S 12 lo /\ tr_tensor_diagonal_graded_amount U S 12 ms
     ==> tr_tensor_diagonal_graded_query U S 18
           (\u. tr_tensor_diagonal_separator_hit (i u) k (d u) (x u) (lo u) (ms u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_separator_hit] THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let hi = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_codec_fin M) (i:X->num)`
     and hx = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_codec_fin M) (x:X->num)`
     and hd = ASSUME `tr_tensor_diagonal_graded_amount (U:X->bool) S 12 (d:X->num)`
     and hb = ASSUME `tr_tensor_diagonal_graded_amount (U:X->bool) S 12 (lo:X->num)`
     and hm = ASSUME `tr_tensor_diagonal_graded_amount (U:X->bool) S 12 (ms:X->num)` in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let uu = `U:X->bool` in
     let big = SPEC `0` (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_BUDGET_BIG bud) in
     let room = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_EXP_1024 big in
     let kroom = MATCH_MP (ARITH_RULE `k < 1024 /\ 1024 <= x ==> k <= x`) (CONJ (ASSUME `k < 1024`) room) in
     let idx = sfast_scale src hd kroom in
     let interval = sfast_and src (sfast_le src (sfast_scale src hb room) idx)
                      (sfast_lt src idx
                         (sfast_scale src (sfast_add src hb hm) room)) in
     let dz = sfast_eq src hd (sfast_tiny uu src `0`) in
     let res = sfast_and src (sfast_imp src dz (sfast_aeq src cvM hx hi)) (sfast_imp src (sfast_not src dz) interval) in
     ACCEPT_TAC res (asl,gw)));;

let sfast_ex src fin card fam =
  let i,body = dest_forall(concl fam) in
  let q = rand body in
  let f,args = strip_comb q in
  let u = el 0 args and s = el 1 args and n = el 2 args and p = el 3 args in
  let ix = rand(rand(rator body)) in
  let r = mk_abs(i,p) in
  let rule = ISPECL [u; s; n; r; ix] TR_TENSOR_DIAGONAL_GRADED_QUERY_EX in
  let rule' = CONV_RULE(DEPTH_CONV BETA_CONV) rule in
  sfast_norm (MP rule' (CONJ src (CONJ fin (CONJ card fam))));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STAT_MEMS = prove
 (`(NONE:((num+num+num)option)option) IN tr_tensor_diagonal_separator_round_stat /\
   SOME (NONE:(num+num+num)option) IN tr_tensor_diagonal_separator_round_stat /\
   (!k. k < 1024
        ==> SOME (tr_tensor_diagonal_separator_round_less k) IN tr_tensor_diagonal_separator_round_stat /\
            SOME (tr_tensor_diagonal_separator_round_mass k) IN tr_tensor_diagonal_separator_round_stat /\
            SOME (tr_tensor_diagonal_separator_round_eligible k) IN tr_tensor_diagonal_separator_round_stat)`,
  REWRITE_TAC[tr_tensor_diagonal_separator_round_stat; tr_tensor_diagonal_separator_round_dart_stat; IN_INSERT;
              IN_IMAGE; IN_UNION; option_INJ; option_DISTINCT; tr_tensor_diagonal_separator_trial; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHECK = prove
 (`!(U:X->bool) S M Q (i:X->num) (a:X->num#num#num#(num->num)) (z:X->((num+num+num)option)option->num).
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_codec_fin M) i /\
     tr_tensor_diagonal_graded_access U S 12 (tr_tensor_diagonal_separator_fast_header M) a /\
     (!st. st IN tr_tensor_diagonal_separator_round_stat ==> tr_tensor_diagonal_graded_amount U S 12 (\u. z u st)) /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_query U S 24 (\u. tr_tensor_diagonal_separator_round_check Q (i u) (a u) (z u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let hi = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_codec_fin M) (i:X->num)`
     and ha = ASSUME `tr_tensor_diagonal_graded_access (U:X->bool) S 12 (tr_tensor_diagonal_separator_fast_header M)
                       (a:X->num#num#num#(num->num))`
     and hz = ASSUME `!st. st IN tr_tensor_diagonal_separator_round_stat
                          ==> tr_tensor_diagonal_graded_amount (U:X->bool) S 12
                                (\u. (z:X->((num+num+num)option)option->num) u st)`
     and room = ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                    (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let fint = CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HEADER_CODECS))) in
     let trials = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TRIALS bud in
     let (hx,hv,hd,hq) = sfast_header_parts `M:num` ha in
     let mems = TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STAT_MEMS in
     let m0,mrest = CONJ_PAIR mems in
     let m1,mk = CONJ_PAIR mrest in
     let uu = `U:X->bool` and kv = `k:num` and lv = `l:num` in
     let hzz st mem = BETA_RULE (MP (SPEC st hz) mem) in
     let kin v = EQ_MP (SYM(REWRITE_CONV[tr_tensor_diagonal_separator_trial; IN_ELIM_THM]
                         (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,v),`tr_tensor_diagonal_separator_trial`))))
                       (ASSUME (mk_binop `(<):num->num->bool` v `1024`)) in
     let mks v = MP (SPEC v mk) (ASSUME (mk_binop `(<):num->num->bool` v `1024`)) in
     let tget v = sfast_get fint cvM hq (kin v) in
     let vol = sfast_val src hv and deg = sfast_val src hd in
     let lo_k = hzz `SOME (tr_tensor_diagonal_separator_round_less k)` (CONJUNCT1 (mks kv)) in
     let ms_k = hzz `SOME (tr_tensor_diagonal_separator_round_mass k)` (CONJUNCT1 (CONJUNCT2 (mks kv))) in
     let hitc = end_itlist CONJ
                  [src; hi; ASSUME `k < 1024`; deg; tget kv; lo_k; ms_k] in
     let hit = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_HIT hitc) in
     let famtrial v th =
       let mem = REWRITE_CONV[tr_tensor_diagonal_separator_trial; IN_ELIM_THM]
                   (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,v),`tr_tensor_diagonal_separator_trial`)) in
       GEN v (DISCH (lhand(concl mem)) (PROVE_HYP (UNDISCH(fst(EQ_IMP_RULE mem))) th)) in
     let quant = sfast_all src fint trials (famtrial kv hit) in
     let la = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_LOAD
                           (CONJ src (CONJ ha room))) in
     let ok v = sfast_lt src la (sfast_scale src
                   (hzz (mk_comb(`SOME:(num+num+num)option->((num+num+num)option)option`,
                                 mk_comb(`tr_tensor_diagonal_separator_round_eligible`,v)))
                        (CONJUNCT2(CONJUNCT2 (mks v)))) room) in
     let center = sfast_and src (sfast_all src fint trials (famtrial kv (sfast_not src (ok kv)))) (sfast_aeq src cvM hx hi) in
     let cst = ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; `k <= l`] TR_TENSOR_DIAGONAL_GRADED_QUERY_CONST in
     let inner = sfast_all src fint trials (famtrial lv (sfast_imp src (ok lv) cst)) in
     let first = sfast_ex src fint trials
                   (famtrial kv (sfast_and src (ok kv) (sfast_and src (sfast_aeq src cvM hx (tget kv)) inner))) in
     let res = sfast_and src (sfast_eq src vol
                                (hzz `NONE:((num+num+num)option)option` m0))
                 (sfast_and src (sfast_eq src deg
                                   (hzz `SOME (NONE:(num+num+num)option)` m1))
                    (sfast_and src quant (sfast_or src center first))) in
     (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN
      EXISTS_TAC (rand(concl res)) THEN CONJ_TAC THENL
       [ACCEPT_TAC res;
        ASM_SIMP_TAC[tr_tensor_diagonal_separator_round_check; tr_tensor_diagonal_separator_pick;
          tr_tensor_diagonal_separator_round_vol_of; tr_tensor_diagonal_separator_round_deg_of;
          tr_tensor_diagonal_separator_round_targets_of; tr_tensor_diagonal_separator_trial;
          IN_ELIM_THM; IMP_IMP]]) (asl,gw)));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ROUND_TEST = prove
 (`!(U:X->bool) S M Q
    (e:X->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
          (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num)).
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_separator_fast_info U S 11 (tr_tensor_diagonal_separator_fast_round_input M) e /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_query U S 31 (\u. tr_tensor_diagonal_separator_round_test M Q (e u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,gw) ->
     let src = ASSUME `tr_tensor_diagonal_graded_source
                         (S:(X)tr_tensor_diagonal_graded_source)` in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let room = ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                         (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_separator_fast_round_input;
                             tr_tensor_diagonal_separator_fast_round]
       (ASSUME `tr_tensor_diagonal_separator_fast_info (U:X->bool) S 11 (tr_tensor_diagonal_separator_fast_round_input M)
          (e:X->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
               (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num))`) in
     let self,rest = CONJ_PAIR info in
     let nbrs,sides = CONJ_PAIR rest in
     let codecs = SPECL [`M:num`; `0`] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS in
     let cvP = CONJUNCT1 codecs in
     let cvL = CONJUNCT1(funpow 2 CONJUNCT2 codecs) in
     let cvSR = CONJUNCT1(funpow 4 CONJUNCT2 codecs) in
     let cvH = CONJUNCT1(funpow 6 CONJUNCT2 codecs) in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let cvT = SPEC `M * 4 + 1` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let cvTT = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvT cvT) in
     let finst = CONJUNCT1 TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD in
     let cvPS = MP (CONV_RULE(ONCE_DEPTH_CONV BETA_CONV)
                     (ISPECL [`tr_tensor_diagonal_separator_round_stat`; `\s:((num+num+num)option)option. tr_tensor_diagonal_separator_fast_sum_row M`]
                        TR_TENSOR_DIAGONAL_CODEC_PI))
                   (CONJ finst (GEN `s:((num+num+num)option)option` (DISCH `(s:((num+num+num)option)option) IN tr_tensor_diagonal_separator_round_stat` cvSR))) in
     let cvR = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvH cvPS) in
     let cvMR = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvM cvR) in
     let cvMH = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvM cvH) in
     let cvMS = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvM cvSR) in
     let parts x =
       let k = sfast_fst cvM cvMR x and r = sfast_snd cvM cvMR x in
       let nm = sfast_fst cvM cvR r and rl = sfast_snd cvM cvR r in
       let hd = sfast_fst cvH cvPS rl and rows = sfast_snd cvH cvPS rl in
       (k,nm,hd,rows) in
     let (sk,snm,shd,srows) = parts self in
     let tv = `t:num` in
     let nb = MP (SPEC tv nbrs) (ASSUME `t < 4`) in
     let side = MP (SPEC tv sides) (ASSUME `t < 4`) in
     let (nk,nnm,nhd,nrows) = parts nb in
     let fh = `\r:num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num). FST (SND r),FST (SND (SND r))` in
     let uu = `U:X->bool` in
     let im = BETA_RULE (ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; `12`;
                         `tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_header M)`;
                         fh; `e:X->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
               (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num)`]
                         TR_TENSOR_DIAGONAL_SEPARATOR_FAST_INFO_MAP) in
     let heads = MP im (CONJ (sfast_prod src cvM cvH snm shd)
                         (CONJ (GEN tv (DISCH `t < 4` (sfast_prod src cvM cvH nnm nhd)))
                               (GEN tv (DISCH `t < 4` (sfast_mono src side `12`))))) in
     let hinfo = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info] heads in
     let hself,hrest = CONJ_PAIR hinfo in
     let hnbrs,_ = CONJ_PAIR hrest in
     let iacc = sfast_fst cvM cvH hself and aacc = sfast_snd cvM cvH hself in
     let hnb = MP (SPEC tv hnbrs) (ASSUME `t < 4`) in
     let agree = sfast_all src (CONJUNCT1 TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_FACTS)
                    (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORTS bud)
                    (sfast_fam_port tv (sfast_imp src (sfast_aeq src cvM (sfast_fst cvM cvH hnb) iacc)
                                                    (sfast_aeq src cvH aacc (sfast_snd cvM cvH hnb)))) in
     let root = sfast_mono src (sfast_aeq src cvM sk snm) `14` in
     let sv = `s:((num+num+num)option)option` in
     let sin = ASSUME `(s:((num+num+num)option)option) IN tr_tensor_diagonal_separator_round_stat` in
     let srow = sfast_get finst cvSR srows sin in
     let nrow = sfast_get finst cvSR nrows sin in
     let fs = `\r:num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num). FST (SND r),SND (SND (SND r)) s` in
     let imr = BETA_RULE (ISPECL [uu; `S:(X)tr_tensor_diagonal_graded_source`; `12`;
                         `tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_fin M) (tr_tensor_diagonal_separator_fast_sum_row M)`;
                         fs; `e:X->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
               (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num)`]
                         TR_TENSOR_DIAGONAL_SEPARATOR_FAST_INFO_MAP) in
     let rows = MP imr (CONJ (sfast_prod src cvM cvSR snm srow)
                         (CONJ (GEN tv (DISCH `t < 4` (sfast_prod src cvM cvSR nnm nrow)))
                               (GEN tv (DISCH `t < 4` (sfast_mono src side `12`))))) in
     let mrows = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_MASK
                   (CONJ src (CONJ cvSR rows)) in
     let wt = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_WEIGHT
                (CONJ src (CONJ heads (CONJ room sin))) in
     let st1 = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SUM_TEST
                            (CONJ src (CONJ mrows (CONJ root wt)))) in
     let stats = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_STATS bud in
     let sums = sfast_all src finst stats (GEN sv (DISCH (concl sin) st1)) in
     let zt = `\u:X. RESTRICTION tr_tensor_diagonal_separator_round_stat
                   (\s. tr_tensor_diagonal_sum_scheme_total (tr_tensor_diagonal_separator_round_sums M)
                          (SND (SND (SND (FST ((e:X->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#
               (num->(num#num#(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num))#num)) u)))) s))` in
     let tot_s = sfast_val src (sfast_snd cvT cvT (sfast_snd cvL cvTT
                   (REWRITE_RULE[tr_tensor_diagonal_separator_fast_sum_row]
                      srow))) in
     let tot_eq = MP (prove(mk_imp(concl sin, mk_eq(rand(concl tot_s), mk_abs(`u:X`, mk_comb(mk_comb(zt,`u:X`),sv)))),
        DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION;
          tr_tensor_diagonal_separator_round_sums; tr_tensor_diagonal_separator_parent_sum_scheme;
          tr_tensor_diagonal_sum_scheme_total])) sin in
     let tot_s12 = sfast_mono src tot_s `12` in
     let hzst = BETA_RULE (EQ_MP (AP_TERM (rator(concl tot_s12)) tot_eq) tot_s12) in
     let hz = GEN sv (DISCH (concl sin) hzst) in
     let chk = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CHECK
                  (CONJ src (CONJ iacc (CONJ aacc (CONJ hz room))))) in
     let res = sfast_and src agree (sfast_and src sums chk) in
     (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN
      EXISTS_TAC (rand(concl res)) THEN CONJ_TAC THENL
       [ACCEPT_TAC res;
        X_GEN_TAC `u:X` THEN DISCH_TAC THEN BETA_TAC THEN
        REWRITE_TAC[tr_tensor_diagonal_separator_round_test; tr_tensor_diagonal_separator_block_test;
                    tr_tensor_diagonal_separator_block_head; TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_WEIGHT;
                    TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_SYSTEM_CHECK; TR_TENSOR_DIAGONAL_SEPARATOR_FAST_PORT_MEM;
                    IMP_IMP; ETA_AX; TR_TENSOR_DIAGONAL_ENV_SELF_MAP]]) (asl,gw)));;

(* ------------------------------------------------------------------------- *)
(* Iteration: the separator test.                                            *)
(* ------------------------------------------------------------------------- *)

let sfast_find_asm nm asl =
  snd(find (fun (_,th) -> try fst(dest_const(fst(strip_comb(concl th)))) = nm with Failure _ -> false) asl);;

let sfast_fam_mem iv mem th =
  GEN iv (DISCH (lhand(concl mem)) (PROVE_HYP (UNDISCH(fst(EQ_IMP_RULE mem))) th));;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ROUND_CODECS = prove
 (`!M. tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_pi tr_tensor_diagonal_separator_round_stat
                                   (\s:((num+num+num)option)option. tr_tensor_diagonal_separator_fast_sum_row M))`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PI THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_ROUND_STAT_CARD; TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS]);;

let TR_TENSOR_DIAGONAL_SEPARATOR_FAST_TEST = prove
 (`!(U:X->bool) S M t Q
    (e:X->(num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)))#
          (num->(num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)))#num)).
     tr_tensor_diagonal_graded_source S /\
     tr_tensor_diagonal_separator_fast_info U S 9 (tr_tensor_diagonal_separator_fast_input M t) e /\
     1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0 /\
     t <= tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b S) 0
     ==> tr_tensor_diagonal_graded_query U S 34 (\u. tr_tensor_diagonal_separator_test M t Q (e u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun (asl,gw) ->
     let src = sfast_find_asm "tr_tensor_diagonal_graded_source" asl
     and infoth = sfast_find_asm "tr_tensor_diagonal_separator_fast_info" asl in
     let bud = MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_SOURCE_BUDGET src in
     let room = ASSUME `1024 * Q <= 2 EXP tr_tensor_diagonal_graded_budget_fuel
                                         (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
     let time = ASSUME `t <= tr_tensor_diagonal_graded_budget_fuel
                                         (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0` in
     let info = REWRITE_RULE[tr_tensor_diagonal_separator_fast_info; tr_tensor_diagonal_separator_fast_input;
                                  tr_tensor_diagonal_separator_fast_alphabet] infoth in
     let self,rest = CONJ_PAIR info in
     let nbrs,sides = CONJ_PAIR rest in
     let codecs = SPECL [`M:num`; `t:num`] TR_TENSOR_DIAGONAL_SEPARATOR_FAST_CODECS in
     let cvRound = CONJUNCT1(funpow 8 CONJUNCT2 codecs) in
     let cvH = CONJUNCT1(funpow 6 CONJUNCT2 codecs) in
     let cvPS = SPEC `M:num` TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ROUND_CODECS in
     let cvM = SPEC `M:num` TR_TENSOR_DIAGONAL_CODEC_FIN in
     let fin1 = SPEC `t + 1` FINITE_NUMSEG_LT and fin2 = SPEC `t:num` FINITE_NUMSEG_LT in
     let mkpi ix lam cv fin =
            MP (CONV_RULE(ONCE_DEPTH_CONV BETA_CONV) (ISPECL [ix; lam] TR_TENSOR_DIAGONAL_CODEC_PI))
               (CONJ fin (GEN `i:num` (DISCH (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,`i:num`),ix)) cv))) in
     let cvA1 = mkpi `{i:num | i < t + 1}` `\i:num. tr_tensor_diagonal_codec_fin M` cvM fin1 in
     let cvA2 = mkpi `{i:num | i < t}` `\i:num. tr_tensor_diagonal_separator_fast_round M` cvRound fin2 in
     let cvAl = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvA1 cvA2) in
     let cvMR = MATCH_MP TR_TENSOR_DIAGONAL_CODEC_PROD (CONJ cvM cvRound) in
     let parts x =
            let k = sfast_fst cvM cvAl x and al = sfast_snd cvM cvAl x in
            (k, sfast_fst cvA1 cvA2 al, sfast_snd cvA1 cvA2 al) in
     let (sk,sa1,sa2) = parts self in
     let iv = `i:num` and jv = `j:num` in
     let ilt = ASSUME `i < t` in
     let in1 v = EQ_MP (SYM(REWRITE_CONV[IN_ELIM_THM] (mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,v),`{i:num | i < t + 1}`))))
                            (MP (ARITH_RULE (mk_imp(`i < t`, mk_binop `(<):num->num->bool` v `t + 1`))) ilt) in
     let in2 = EQ_MP (SYM(REWRITE_CONV[IN_ELIM_THM] `(i:num) IN {i:num | i < t}`)) ilt in
     let rdacc (k,a1,a2) =
            REWRITE_RULE[GSYM tr_tensor_diagonal_separator_fast_round_input]
              (sfast_prod src cvM cvMR k (sfast_prod src cvM cvRound (sfast_get fin1 cvM a1 (in1 iv)) (sfast_get fin2 cvRound a2 in2))) in
     let t1 = rdacc (sk,sa1,sa2) in
     let nb = MP (SPEC jv nbrs) (ASSUME `j < 4`) and side = MP (SPEC jv sides) (ASSUME `j < 4`) in
     let fi = `\r:num#(num->num)#(num->(num#num#num#(num->num))#(((num+num+num)option)option->(num#num)#num#num)).
                     FST r,FST (SND r) i,SND (SND r) i` in
     let ee = rand(concl infoth) in
     let im = BETA_RULE (ISPECL [`U:X->bool`; `S:(X)tr_tensor_diagonal_graded_source`; `11`;
                                       `tr_tensor_diagonal_separator_fast_round_input M`; fi; ee]
                                      TR_TENSOR_DIAGONAL_SEPARATOR_FAST_INFO_MAP) in
     let rd = MP im (CONJ t1 (CONJ (GEN jv (DISCH `j < 4` (rdacc (parts nb))))
                                (GEN jv (DISCH `j < 4` (sfast_mono src side `11`))))) in
     let rt = BETA_RULE (MATCH_MP TR_TENSOR_DIAGONAL_SEPARATOR_FAST_ROUND_TEST
                           (CONJ src (CONJ rd room))) in
     let rnd = REWRITE_RULE[tr_tensor_diagonal_separator_fast_round] (sfast_get fin2 cvRound sa2 in2) in
     let (mha,_,_,_) = sfast_header_parts `M:num` (sfast_fst cvH cvPS rnd) in
     let pnext = sfast_get fin1 cvM sa1 (in1 `i + 1`) in
     let step = sfast_and src rt (sfast_aeq src cvM pnext mha) in
     let memt = REWRITE_CONV[IN_ELIM_THM] `(i:num) IN {i:num | i < t}` in
     let cardt = EQ_MP (SYM(AP_THM (AP_TERM `(<=):num->num->bool` (SPEC `t:num` CARD_NUMSEG_LT))
                         `tr_tensor_diagonal_graded_budget_fuel (tr_tensor_diagonal_graded_source_b (S:(X)tr_tensor_diagonal_graded_source)) 0`)) time in
     let steps = sfast_all src fin2 cardt (sfast_fam_mem iv memt step) in
     let zero = EQ_MP (SYM(REWRITE_CONV[IN_ELIM_THM] `0 IN {i:num | i < t + 1}`)) (ARITH_RULE `0 < t + 1`) in
     let first = sfast_aeq src cvM (sfast_get fin1 cvM sa1 zero) sk in
     let res = sfast_and src first steps in
     (MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRADED_QUERY_CONGR THEN
      EXISTS_TAC (rand(concl res)) THEN CONJ_TAC THENL
       [ACCEPT_TAC res;
        ASM_SMT_TAC[tr_tensor_diagonal_separator_test; tr_tensor_diagonal_separator_round_merge]])
     (asl,gw)));;
