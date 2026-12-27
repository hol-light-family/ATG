(* ------------------------------------------------------------------------- *)
(* Encoding a compressed job execution by a multiset of rows: rows are kit   *)
(* records of a worker (key, packet index) with a packet field; anchors (the *)
(* terminals at position 0 of a slot) carry the packets of the job and check *)
(* all exposed bits of their slot against the encoding of key and packet     *)
(* (tokens). Additive charges verify one worker (socket balance, root count, *)
(* tokens); the encoding is faithful                                         *)
(* (TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED, _STAGE_FAITHFUL) and         *)
(* decodable (TR_TENSOR_DIAGONAL_RECUT_STAGE_DECODE).                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_b_profile.ml,    *)
(* Tensor/tr_tensor_diagonal_phase_b_slabs.ml and                            *)
(* Tensor/tr_tensor_diagonal_jobs.ml):                                       *)
(* - The workers (keys CROSS packet indices) are the set                     *)
(*   tr_tensor_diagonal_recut_starter_Worker s A, the tiles (kit records     *)
(*   with the packet index of their kit) the set                             *)
(*   tr_tensor_diagonal_recut_stage_Tile s E (capital letters:               *)
(*   tr_tensor_diagonal_recut_starter_worker and                             *)
(*   tr_tensor_diagonal_recut_stage_tile are functions); the colors, raw     *)
(*   rows, rows, queries, tokens and local checks are the sets               *)
(*   tr_tensor_diagonal_recut_stage_color, _stage_raw, _stage_row,           *)
(*   tr_tensor_diagonal_recut_query, _token, _stage_local. All kits of a     *)
(*   stage have records and keys in num                                      *)
(*   (Tensor/tr_tensor_diagonal_phase_b_slabs.ml), so tiles and colors are   *)
(*   pairs (index, record or key) of numbers. Rows are                       *)
(*   ((key, tile), packet); tr_tensor_diagonal_recut_stage_allowed is a      *)
(*   predicate on raw rows.                                                  *)
(* - Position 0 of the tape is the number 0;                                 *)
(*   tr_tensor_diagonal_recut_stage_address is                               *)
(*   tr_tensor_diagonal_recut_stage_slot.                                    *)
(* - Maps and eliminations of options are written with                       *)
(*   tr_tensor_diagonal_option_elim. The inverse of                          *)
(*   tr_tensor_diagonal_recut_terminal is (DIV tape, MOD tape) (the          *)
(*   terminal of (i,b) is i tape + b,                                        *)
(*   Tensor/tr_tensor_diagonal_phase_b_profile.ml).                          *)
(* - The states of a job j are the valid multisets                           *)
(*   tr_tensor_diagonal_recut_stage_state s A E j                            *)
(*   (Tensor/tr_tensor_diagonal_phase_b_slabs.ml);                           *)
(*   tr_tensor_diagonal_recut_stage_emit s E j v is the image multiset       *)
(*   under tr_tensor_diagonal_recut_stage_decorate. The functions of the     *)
(*   stage take s, A, E only where they use them.                            *)
(* - Totals are tr_tensor_diagonal_jobs_total (pointwise integer vectors);   *)
(*   TR_TENSOR_DIAGONAL_RECUT_STAGE_POSITION_SUM and _STAGE_ANCHOR_SUM are   *)
(*   stated for integer valued (resp. integer vector valued) functions,      *)
(*   tr_tensor_diagonal_recut_stage_roots is the integer sum                 *)
(*   tr_tensor_diagonal_misum. tr_tensor_diagonal_recut_stage_tokens_pass    *)
(*   and tr_tensor_diagonal_recut_stage_good quantify over the token set,    *)
(*   resp. the local set (finite: sockets of colors).                        *)
(* - Equality of a terminal word x with                                      *)
(*   tr_tensor_diagonal_recut_starter_bits s A j is pointwise on the         *)
(*   terminals tr_tensor_diagonal_recut_Terminals s (index j).               *)
(* - Typing hypotheses: validity of the starter and of the stage, jobs in    *)
(*   tr_tensor_diagonal_recut_starter_job s A, states in                     *)
(*   tr_tensor_diagonal_recut_stage_state s A E j, row multisets over        *)
(*   tr_tensor_diagonal_recut_stage_row s A E, positions below               *)
(*   tr_tensor_diagonal_recut_tape s.                                        *)
(*   TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW types the emitted multisets.    *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_phase_b_slabs.ml";;
needs "Tensor/tr_tensor_diagonal_socket_charge.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Workers, tiles, labels of terminal records.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_Worker = new_definition
 `tr_tensor_diagonal_recut_starter_Worker s (A:recut_starter) =
    tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) CROSS
    {n:num | n < tr_tensor_diagonal_recut_packet_limit s}`;;

let tr_tensor_diagonal_recut_starter_worker = new_definition
 `tr_tensor_diagonal_recut_starter_worker (j:K#num#(num->P)) =
    (tr_tensor_diagonal_recut_capsule_key j, tr_tensor_diagonal_recut_capsule_index j)`;;

let tr_tensor_diagonal_recut_starter_blank = new_definition
 `tr_tensor_diagonal_recut_starter_blank = (tr_tensor_diagonal_recut_starter_hot:C+bool option, &0:int)`;;

let tr_tensor_diagonal_recut_stage_Tile = new_definition
 `tr_tensor_diagonal_recut_stage_Tile s E =
    tr_tensor_diagonal_sigma {n:num | n < tr_tensor_diagonal_recut_packet_limit s}
      (\n. tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)))`;;

let tr_tensor_diagonal_recut_stage_color = new_definition
 `tr_tensor_diagonal_recut_stage_color s E =
    tr_tensor_diagonal_sigma {n:num | n < tr_tensor_diagonal_recut_packet_limit s}
      (\n. tr_tensor_diagonal_knit_K (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)))`;;

let tr_tensor_diagonal_recut_stage_tile_bit = new_definition
 `tr_tensor_diagonal_recut_stage_tile_bit E (t:num#num) =
    tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST t))) (SND t)`;;

let tr_tensor_diagonal_recut_stage_label = new_definition
 `tr_tensor_diagonal_recut_stage_label s E (t:num#num) =
    tr_tensor_diagonal_option_elim NONE
      (\u. SOME (u DIV tr_tensor_diagonal_recut_tape s, u MOD tr_tensor_diagonal_recut_tape s))
      (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST t)))
         (SND t))`;;

let tr_tensor_diagonal_recut_stage_slot = new_definition
 `tr_tensor_diagonal_recut_stage_slot s E (t:num#num) =
    tr_tensor_diagonal_option_elim 0 FST (tr_tensor_diagonal_recut_stage_label s E t)`;;

let tr_tensor_diagonal_recut_stage_position = new_definition
 `tr_tensor_diagonal_recut_stage_position s E (t:num#num) =
    tr_tensor_diagonal_option_elim NONE (\u:num#num. SOME (SND u)) (tr_tensor_diagonal_recut_stage_label s E t)`;;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_SLOT_POSITION = prove
 (`!s E (t:num#num) i b.
     b < tr_tensor_diagonal_recut_tape s
     ==> (tr_tensor_diagonal_recut_stage_slot s E t = i /\
          tr_tensor_diagonal_recut_stage_position s E t = SOME b <=>
          tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST t)))
            (SND t) = SOME (tr_tensor_diagonal_recut_terminal s (FST t) (i,b)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_slot; tr_tensor_diagonal_recut_stage_position;
              tr_tensor_diagonal_recut_stage_label; tr_tensor_diagonal_recut_terminal] THEN
  SPEC_TAC(`tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit
     (tr_tensor_diagonal_recut_stage_kit E (FST (t:num#num)))) (SND t)`, `ot:num option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_diagonal_option_elim; DIVMOD_UNIQ]);;

let tr_tensor_diagonal_recut_stage_anchor = new_definition
 `tr_tensor_diagonal_recut_stage_anchor s E (t:num#num) <=>
    tr_tensor_diagonal_recut_stage_position s E t = SOME 0`;;

(* ------------------------------------------------------------------------- *)
(* Rows.                                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_raw = new_definition
 `tr_tensor_diagonal_recut_stage_raw s (A:recut_starter) E =
    (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) CROSS
     tr_tensor_diagonal_recut_stage_Tile s E) CROSS
    tr_tensor_diagonal_recut_starter_packet s A`;;

let tr_tensor_diagonal_recut_stage_allowed = new_definition
 `tr_tensor_diagonal_recut_stage_allowed s E (r:(K#num#num)#((C+bool option)#int)) <=>
    ~tr_tensor_diagonal_recut_stage_anchor s E (SND (FST r))
    ==> SND r = tr_tensor_diagonal_recut_starter_blank`;;

let tr_tensor_diagonal_recut_stage_row = new_definition
 `tr_tensor_diagonal_recut_stage_row s (A:recut_starter) E =
    {r | r IN tr_tensor_diagonal_recut_stage_raw s A E /\ tr_tensor_diagonal_recut_stage_allowed s E r}`;;

let tr_tensor_diagonal_recut_stage_key = new_definition
 `tr_tensor_diagonal_recut_stage_key (r:(K#num#num)#P) = FST (FST r)`;;

let tr_tensor_diagonal_recut_stage_tile = new_definition
 `tr_tensor_diagonal_recut_stage_tile (r:(K#num#num)#P) = SND (FST r)`;;

let tr_tensor_diagonal_recut_stage_packet = new_definition
 `tr_tensor_diagonal_recut_stage_packet (r:(K#num#num)#P) = SND r`;;

let tr_tensor_diagonal_recut_stage_tag = new_definition
 `tr_tensor_diagonal_recut_stage_tag (r:(K#num#num)#P) = (FST (FST r), FST (SND (FST r)))`;;

let tr_tensor_diagonal_recut_stage_decorate = new_definition
 `tr_tensor_diagonal_recut_stage_decorate s E (j:K#num#(num->(C+bool option)#int)) (r:num) =
    ((tr_tensor_diagonal_recut_capsule_key j, (tr_tensor_diagonal_recut_capsule_index j, r)),
     if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_capsule_index j, r)
     then tr_tensor_diagonal_recut_capsule_packets j
            (tr_tensor_diagonal_recut_stage_slot s E (tr_tensor_diagonal_recut_capsule_index j, r))
     else tr_tensor_diagonal_recut_starter_blank)`;;

let tr_tensor_diagonal_recut_stage_emit = new_definition
 `tr_tensor_diagonal_recut_stage_emit s E (j:K#num#(num->(C+bool option)#int)) (m:num->num) =
    tr_tensor_diagonal_mmap (tr_tensor_diagonal_recut_stage_decorate s E j) m`;;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_TAPE_POS = prove
 (`!s. 0 < tr_tensor_diagonal_recut_tape s`,
  REWRITE_TAC[tr_tensor_diagonal_recut_tape; TR_TENSOR_DIAGONAL_SCALE_B_POS]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT = prove
 (`!s (A:recut_starter) E n.
     tr_tensor_diagonal_recut_stage s A E /\ n < tr_tensor_diagonal_recut_packet_limit s
     ==> tr_tensor_diagonal_knit (tr_tensor_diagonal_recut_terminals s n)
           (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n))`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage; tr_tensor_diagonal_grammar_compression;
    tr_tensor_diagonal_kit]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB = prove
 (`!s (A:recut_starter) j.
     j IN tr_tensor_diagonal_recut_starter_job s A <=>
     tr_tensor_diagonal_recut_capsule_key j IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\
     tr_tensor_diagonal_recut_capsule_index j < tr_tensor_diagonal_recut_packet_limit s /\
     tr_tensor_diagonal_recut_capsule_packets j IN
       cartesian_product {i:num | i < tr_tensor_diagonal_recut_capsule_index j + 1}
         (\i. tr_tensor_diagonal_recut_starter_packet s A)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_job; tr_tensor_diagonal_recut_capsule; IN_ELIM_THM;
              tr_tensor_diagonal_recut_capsule_key; tr_tensor_diagonal_recut_capsule_index;
              tr_tensor_diagonal_recut_capsule_packets] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_SLOT_LT = prove
 (`!s (A:recut_starter) E n r b.
     tr_tensor_diagonal_recut_stage s A E /\ n < tr_tensor_diagonal_recut_packet_limit s /\
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)) /\
     tr_tensor_diagonal_recut_stage_position s E (n,r) = SOME b
     ==> tr_tensor_diagonal_recut_stage_slot s E (n,r) < n + 1 /\ b < tr_tensor_diagonal_recut_tape s /\
         tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)) r =
         SOME (tr_tensor_diagonal_recut_terminal s n (tr_tensor_diagonal_recut_stage_slot s E (n,r), b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_knit] THEN
  DISCH_THEN(MP_TAC o SPEC `r:num` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tr_tensor_diagonal_recut_stage_position s E (n,r) = SOME b` THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_slot; tr_tensor_diagonal_recut_stage_position;
              tr_tensor_diagonal_recut_stage_label; tr_tensor_diagonal_recut_terminal;
              tr_tensor_diagonal_recut_terminals] THEN
  SPEC_TAC(`tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit
     (tr_tensor_diagonal_recut_stage_kit E n)) r`, `ot:num option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_diagonal_option_elim; RDIV_LT_EQ]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE_ROW = prove
 (`!s (A:recut_starter) E j r.
     tr_tensor_diagonal_recut_stage s A E /\ j IN tr_tensor_diagonal_recut_starter_job s A /\
     r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit
             (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j)))
     ==> tr_tensor_diagonal_recut_stage_decorate s E j r IN tr_tensor_diagonal_recut_stage_row s A E`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw;
    IN_ELIM_THM; tr_tensor_diagonal_recut_stage_allowed; tr_tensor_diagonal_recut_stage_decorate;
    IN_CROSS; tr_tensor_diagonal_recut_stage_Tile; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_RECUT_ROWS_SLOT_LT;
     tr_tensor_diagonal_recut_stage_anchor];
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_blank; tr_tensor_diagonal_recut_starter_packet; IN_CROSS;
                tr_tensor_diagonal_recut_starter_public; tr_tensor_diagonal_recut_starter_hot; IN_UNION;
                IN_IMAGE; IN_UNIV; tr_tensor_diagonal_signed; IN_ELIM_THM; INT_ABS_NUM] THEN
    ASM_SMT_TAC[INT_POW_LE]]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW = prove
 (`!s (A:recut_starter) E j m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_recut_stage_row s A E)
           (tr_tensor_diagonal_recut_stage_emit s E j m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_state; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM;
              tr_tensor_diagonal_knit_valid] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; tr_tensor_diagonal_recut_stage_emit;
    TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
    TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE_ROW]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_MEM_MMAP = prove
 (`!(g:A->B) m y.
     y IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_mmap g m)
     ==> ?x. x IN tr_tensor_diagonal_msupp m /\ g x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_mmap; IN_ELIM_THM] THEN
  ASM_SMT_TAC[NSUM_EQ_0]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE = prove
 (`!s E (j:K#num#(num->(C+bool option)#int)) r.
     tr_tensor_diagonal_recut_stage_tile (tr_tensor_diagonal_recut_stage_decorate s E j r) =
       (tr_tensor_diagonal_recut_capsule_index j, r) /\
     tr_tensor_diagonal_recut_stage_key (tr_tensor_diagonal_recut_stage_decorate s E j r) =
       tr_tensor_diagonal_recut_capsule_key j /\
     tr_tensor_diagonal_recut_stage_packet (tr_tensor_diagonal_recut_stage_decorate s E j r) =
       (if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_capsule_index j, r)
        then tr_tensor_diagonal_recut_capsule_packets j
               (tr_tensor_diagonal_recut_stage_slot s E (tr_tensor_diagonal_recut_capsule_index j, r))
        else tr_tensor_diagonal_recut_starter_blank) /\
     tr_tensor_diagonal_recut_stage_tag (tr_tensor_diagonal_recut_stage_decorate s E j r) =
       tr_tensor_diagonal_recut_starter_worker j`,
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_tile; tr_tensor_diagonal_recut_stage_key;
              tr_tensor_diagonal_recut_stage_packet; tr_tensor_diagonal_recut_stage_tag;
              tr_tensor_diagonal_recut_stage_decorate; tr_tensor_diagonal_recut_starter_worker]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED = prove
 (`!s (A:recut_starter) E j m r.
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j /\
     r IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_stage_emit s E j m)
     ==> tr_tensor_diagonal_recut_stage_tag r = tr_tensor_diagonal_recut_starter_worker j`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_RECUT_ROWS_MEM_MMAP;
    TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_NE = prove
 (`!s (A:recut_starter) E j m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> ~(tr_tensor_diagonal_recut_stage_emit s E j m = tr_tensor_diagonal_mempty)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_state; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
       (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int))))`;
     `tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) j`;
     `m:num->num`; `V:num->bool`; `f:num->num`] TR_TENSOR_DIAGONAL_KNIT_VALID_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:num`) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; FUN_EQ_THM;
    tr_tensor_diagonal_mempty; NOT_FORALL_THM; TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB] THEN
  EXISTS_TAC `tr_tensor_diagonal_recut_stage_decorate s E (j:K#num#(num->(C+bool option)#int)) ((f:num->num) v)` THEN
  ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_VALID_CONG = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x y m.
     tr_tensor_diagonal_knit b L /\ tr_tensor_diagonal_knit_valid L x m /\ (!i. i < b ==> x i = y i)
     ==> tr_tensor_diagonal_knit_valid L y m`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_knit_exposes;
    tr_tensor_diagonal_knit;
    tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE = prove
 (`!s (A:recut_starter) E j m.
     m IN tr_tensor_diagonal_recut_stage_state s A E j <=>
     tr_tensor_diagonal_knit_valid
       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j)))
       (tr_tensor_diagonal_recut_starter_bits s A j) m`,
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_state; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_EMIT_PROJ = prove
 (`!s E (j:K#num#(num->(C+bool option)#int)) m (X:num->bool).
     tr_tensor_diagonal_multiset X m
     ==> tr_tensor_diagonal_mmap (\r. SND (tr_tensor_diagonal_recut_stage_tile r))
           (tr_tensor_diagonal_recut_stage_emit s E j m) = m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE; ETA_AX]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_FAITHFUL = prove
 (`!s (A:recut_starter) E.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E
     ==> tr_tensor_diagonal_jobs_faithful (tr_tensor_diagonal_recut_starter_job s A)
           (tr_tensor_diagonal_recut_stage_state s A E) tr_tensor_diagonal_recut_starter_worker
           tr_tensor_diagonal_recut_stage_tag (tr_tensor_diagonal_recut_stage_emit s E)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_jobs_faithful] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:K#num#(num->(C+bool option)#int)`; `v:num->num`;
                         `r:(K#num#num)#((C+bool option)#int)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
      `E:tr_tensor_diagonal_recut_stage`; `j:K#num#(num->(C+bool option)#int)`; `v:num->num`;
      `r:(K#num#num)#((C+bool option)#int)`] TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_NE];
    ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE; tr_tensor_diagonal_knit_valid;
      TR_TENSOR_DIAGONAL_RECUT_ROWS_EMIT_PROJ]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `n:num`; `f:num->(C+bool option)#int`;
                       `k':K`; `n':num`; `f':num->(C+bool option)#int`; `v:num->num`; `v':num->num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_recut_starter_worker (k:K,(n:num),(f:num->(C+bool option)#int)) =
                tr_tensor_diagonal_recut_starter_worker (k':K,(n':num),(f':num->(C+bool option)#int))` MP_TAC THENL
   [MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
      `E:tr_tensor_diagonal_recut_stage`; `(k:K,(n:num),(f:num->(C+bool option)#int))`; `v:num->num`]
      TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_NE) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_mempty; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `r:(K#num#num)#((C+bool option)#int)`) THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
      `E:tr_tensor_diagonal_recut_stage`; `(k:K,(n:num),(f:num->(C+bool option)#int))`; `v:num->num`;
      `r:(K#num#num)#((C+bool option)#int)`] TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED) THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
      `E:tr_tensor_diagonal_recut_stage`; `(k':K,(n':num),(f':num->(C+bool option)#int))`; `v':num->num`;
      `r:(K#num#num)#((C+bool option)#int)`] TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_TAGGED) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_worker; tr_tensor_diagonal_recut_capsule_key;
              tr_tensor_diagonal_recut_capsule_index; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE; TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB;
    tr_tensor_diagonal_recut_capsule_key; tr_tensor_diagonal_recut_capsule_index;
    tr_tensor_diagonal_recut_capsule_packets]) THEN
  SUBGOAL_THEN `v:num->num = v'` SUBST_ALL_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_EMIT_PROJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_terminals s n'`;
    `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n')`; `v':num->num`]
    TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit (tr_tensor_diagonal_recut_terminals s n')
     (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n'))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
      `E:tr_tensor_diagonal_recut_stage`; `(k':K,(n':num),(f:num->(C+bool option)#int))`;
      `tr_tensor_diagonal_mempty:num->num`] TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_NE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE; TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB;
      tr_tensor_diagonal_recut_capsule_key; tr_tensor_diagonal_recut_capsule_index;
      tr_tensor_diagonal_recut_capsule_packets; tr_tensor_diagonal_knit_valid] THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_emit; tr_tensor_diagonal_mmap; tr_tensor_diagonal_mempty;
                EMPTY_GSPEC; NSUM_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uniq")))) THEN
  SUBGOAL_THEN `!t. t < tr_tensor_diagonal_recut_terminals s n'
                    ==> tr_tensor_diagonal_recut_starter_bits s (A:recut_starter)
                          (k':K,(n':num),(f:num->(C+bool option)#int)) t =
                        tr_tensor_diagonal_recut_starter_bits s A (k':K,(n':num),(f':num->(C+bool option)#int)) t`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!g. tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n')) g v'
          ==> RESTRICTION {i | i < tr_tensor_diagonal_recut_terminals s n'} g = x0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; TR_TENSOR_DIAGONAL_RECUT_ROWS_VALID_CONG;
       RESTRICTION];
      ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `tr_tensor_diagonal_recut_starter_bits s (A:recut_starter)
                     (k':K,(n':num),(f:num->(C+bool option)#int))` th) THEN
      MP_TAC(SPEC `tr_tensor_diagonal_recut_starter_bits s (A:recut_starter)
                     (k':K,(n':num),(f':num->(C+bool option)#int))` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      MP_TAC(AP_THM th1 `t:num`) THEN MP_TAC(AP_THM th2 `t:num`))) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_INJ; IN_CARTESIAN_PRODUCT;
    CARTESIAN_PRODUCT_EQ_MEMBERS]);;

(* ------------------------------------------------------------------------- *)
(* Reading fields off terminal records.                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_RECUT_ROWS_VALID_TAB = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) x (V:X->bool) f v i.
     FINITE V /\ tr_tensor_diagonal_knit_valid L x (tr_tensor_diagonal_multiset_tab V f) /\
     v IN V /\ tr_tensor_diagonal_knit_terminal L (f v) = SOME i
     ==> (tr_tensor_diagonal_knit_bit L (f v) <=> x i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_KNIT_EXPOSES_TAB]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_EACH = prove
 (`!s (A:recut_starter) E n x (V:X->bool) f i b.
     tr_tensor_diagonal_recut_stage s A E /\ n < tr_tensor_diagonal_recut_packet_limit s /\
     FINITE V /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)) x
       (tr_tensor_diagonal_multiset_tab V f) /\
     i < n + 1 /\ b < tr_tensor_diagonal_recut_tape s
     ==> ?!a. (a IN V /\ tr_tensor_diagonal_recut_stage_position s E (n,f a) = SOME b) /\
              tr_tensor_diagonal_recut_stage_slot s E (n,f a) = i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TAUT `(p /\ q) /\ r <=> p /\ r /\ q`;
    TR_TENSOR_DIAGONAL_RECUT_STAGE_SLOT_POSITION] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)`; `x:num->bool`;
                 `tr_tensor_diagonal_multiset_tab (V:X->bool) (f:X->num)`; `V:X->bool`; `f:X->num`]
    TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:X#num->X#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_terminals s n`;
                 `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)`; `x:num->bool`;
                 `tr_tensor_diagonal_multiset_tab (V:X->bool) (f:X->num)`; `V:X->bool`; `f:X->num`;
                 `G:X#num->X#num`] TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT; tr_tensor_diagonal_map_panel;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_TERMINAL_LT; o_THM]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_POSITION_SUM = prove
 (`!s (A:recut_starter) E n x m b (q:num->bool->int).
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     n < tr_tensor_diagonal_recut_packet_limit s /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)) x m /\
     b < tr_tensor_diagonal_recut_tape s
     ==> tr_tensor_diagonal_misum m
           (\r. if tr_tensor_diagonal_recut_stage_position s E (n,r) = SOME b
                then q (tr_tensor_diagonal_recut_stage_slot s E (n,r))
                       (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)) r)
                else &0) =
         isum {i:num | i < n + 1} (\i. q i (x (tr_tensor_diagonal_recut_terminal s n (i,b))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; GSYM ISUM_RESTRICT_SET] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL THEN
  EXISTS_TAC `\a:num. tr_tensor_diagonal_recut_stage_slot s E (n,(f:num->num) a)` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_EACH; TR_TENSOR_DIAGONAL_RECUT_ROWS_SLOT_LT;
    TR_TENSOR_DIAGONAL_RECUT_ROWS_VALID_TAB]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_ANCHOR_SUM = prove
 (`!s (A:recut_starter) E j m (g:(C+bool option)#int->D->int).
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_jobs_total
           (\r. if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_stage_tile r)
                then g (tr_tensor_diagonal_recut_stage_packet r) else (\d. &0))
           (tr_tensor_diagonal_recut_stage_emit s E j m) =
         (\d. isum (tr_tensor_diagonal_recut_capsule_slots j)
                (\i. g (tr_tensor_diagonal_recut_capsule_packets j i) d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(j:K#num#(num->(C+bool option)#int)) IN
    tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_jobs_total] THEN X_GEN_TAC `d:D` THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
    `E:tr_tensor_diagonal_recut_stage`;
    `tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int))`;
    `tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) j`; `m:num->num`; `0`;
    `\i (y:bool). (g:(C+bool option)#int->D->int)
        (tr_tensor_diagonal_recut_capsule_packets (j:K#num#(num->(C+bool option)#int)) i) d`]
    TR_TENSOR_DIAGONAL_RECUT_STAGE_POSITION_SUM) THEN
  ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_TAPE_POS; tr_tensor_diagonal_recut_capsule_slots] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
               TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN
  MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE;
    tr_tensor_diagonal_recut_stage_anchor]);;

(* ------------------------------------------------------------------------- *)
(* Token check.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_query = new_definition
 `tr_tensor_diagonal_recut_query s = {b:num | b < tr_tensor_diagonal_recut_tape s} CROSS (:bool)`;;

let tr_tensor_diagonal_recut_token = new_definition
 `tr_tensor_diagonal_recut_token s =
    {n:num | n < tr_tensor_diagonal_recut_packet_limit s} CROSS tr_tensor_diagonal_recut_query s`;;

let tr_tensor_diagonal_recut_stage_address = new_definition
 `tr_tensor_diagonal_recut_stage_address s E (t:num#num) = tr_tensor_diagonal_recut_stage_slot s E t`;;

let tr_tensor_diagonal_recut_vote = new_definition
 `tr_tensor_diagonal_recut_vote (z:bool) (a:bool) = if z = a then &1 else &0:int`;;

let tr_tensor_diagonal_recut_stage_ballot = new_definition
 `tr_tensor_diagonal_recut_stage_ballot s (A:recut_starter) E
     (r:(K#num#num)#((C+bool option)#int)) (q:num#bool) =
    (if tr_tensor_diagonal_recut_stage_position s E (tr_tensor_diagonal_recut_stage_tile r) = SOME (FST q)
     then tr_tensor_diagonal_recut_vote (SND q)
            (tr_tensor_diagonal_recut_stage_tile_bit E (tr_tensor_diagonal_recut_stage_tile r))
     else &0) -
    (if tr_tensor_diagonal_recut_stage_anchor s E (tr_tensor_diagonal_recut_stage_tile r)
     then tr_tensor_diagonal_recut_vote (SND q)
            (tr_tensor_diagonal_recut_starter_word s A (tr_tensor_diagonal_recut_stage_key r)
               (tr_tensor_diagonal_recut_stage_packet r) (FST q))
     else &0)`;;

let tr_tensor_diagonal_recut_stage_token = new_definition
 `tr_tensor_diagonal_recut_stage_token s (A:recut_starter) E
     (r:(K#num#num)#((C+bool option)#int)) (q:num#num#bool) =
    if FST q = tr_tensor_diagonal_recut_stage_address s E (tr_tensor_diagonal_recut_stage_tile r)
    then tr_tensor_diagonal_recut_stage_ballot s A E r (SND q) else &0`;;

let tr_tensor_diagonal_recut_stage_tokens_pass = new_definition
 `tr_tensor_diagonal_recut_stage_tokens_pass s (A:recut_starter) E
     (m:(K#num#num)#((C+bool option)#int)->num) <=>
    !q. q IN tr_tensor_diagonal_recut_token s
        ==> tr_tensor_diagonal_jobs_total (tr_tensor_diagonal_recut_stage_token s A E) m q <= &0`;;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_TOKEN_JOBS = prove
 (`!s (A:recut_starter) E j x m k b z.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\
     tr_tensor_diagonal_knit_valid
       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j))) x m /\
     b < tr_tensor_diagonal_recut_tape s
     ==> tr_tensor_diagonal_jobs_total (tr_tensor_diagonal_recut_stage_token s A E)
           (tr_tensor_diagonal_mmap (tr_tensor_diagonal_recut_stage_decorate s E j) m) (k,b,z) =
         isum {i | i < tr_tensor_diagonal_recut_capsule_index j + 1}
           (\i. if k = i then
                  tr_tensor_diagonal_recut_vote z
                    (x (tr_tensor_diagonal_recut_terminal s (tr_tensor_diagonal_recut_capsule_index j) (i,b))) -
                  tr_tensor_diagonal_recut_vote z (tr_tensor_diagonal_recut_starter_bits s A j
                    (tr_tensor_diagonal_recut_terminal s (tr_tensor_diagonal_recut_capsule_index j) (i,b)))
                else &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(j:K#num#(num->(C+bool option)#int)) IN
    tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
    `E:tr_tensor_diagonal_recut_stage`;
    `tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int))`;
    `x:num->bool`; `tr_tensor_diagonal_multiset_tab V (f:num->num)`; `b:num`;
    `\i (y:bool). if (k:num) = i then tr_tensor_diagonal_recut_vote z y else &0`]
    TR_TENSOR_DIAGONAL_RECUT_STAGE_POSITION_SUM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN DISCH_THEN(LABEL_TAC "e1") THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
    `E:tr_tensor_diagonal_recut_stage`;
    `tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int))`;
    `x:num->bool`; `tr_tensor_diagonal_multiset_tab V (f:num->num)`; `0`;
    `\i (y:bool). if (k:num) = i then tr_tensor_diagonal_recut_vote z
        (tr_tensor_diagonal_recut_starter_word s (A:recut_starter)
           (tr_tensor_diagonal_recut_capsule_key (j:K#num#(num->(C+bool option)#int)))
           (tr_tensor_diagonal_recut_capsule_packets j i) b) else &0`]
    TR_TENSOR_DIAGONAL_RECUT_STAGE_POSITION_SUM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; TR_TENSOR_DIAGONAL_RECUT_ROWS_TAPE_POS] THEN
  DISCH_THEN(LABEL_TAC "e0") THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_jobs_total; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
               TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN
  TRANS_TAC EQ_TRANS `isum V (\a:num. (if tr_tensor_diagonal_recut_stage_position s E
    (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)),(f:num->num) a) =
    SOME b then (if (k:num) = tr_tensor_diagonal_recut_stage_slot s E
    (tr_tensor_diagonal_recut_capsule_index j,f a) then tr_tensor_diagonal_recut_vote z
    (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E
    (tr_tensor_diagonal_recut_capsule_index j))) (f a)) else &0) else &0) - (if
    tr_tensor_diagonal_recut_stage_position s E (tr_tensor_diagonal_recut_capsule_index j,f a) =
    SOME 0 then (if k = tr_tensor_diagonal_recut_stage_slot s E
    (tr_tensor_diagonal_recut_capsule_index j,f a) then tr_tensor_diagonal_recut_vote z
    (tr_tensor_diagonal_recut_starter_word s (A:recut_starter)
    (tr_tensor_diagonal_recut_capsule_key j) (tr_tensor_diagonal_recut_capsule_packets j
    (tr_tensor_diagonal_recut_stage_slot s E (tr_tensor_diagonal_recut_capsule_index j,f a))) b)
    else &0) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_token;
     tr_tensor_diagonal_recut_stage_ballot; tr_tensor_diagonal_recut_stage_address;
     TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE; tr_tensor_diagonal_recut_stage_anchor;
     tr_tensor_diagonal_recut_stage_tile_bit];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB] THEN
  SIMP_TAC[GSYM ISUM_SUB; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_TERMINAL;
    tr_tensor_diagonal_recut_capsule_length]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_TOKENS_IFF = prove
 (`!s (A:recut_starter) E j x m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\
     tr_tensor_diagonal_knit_valid
       (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (tr_tensor_diagonal_recut_capsule_index j))) x m
     ==> (tr_tensor_diagonal_recut_stage_tokens_pass s A E
            (tr_tensor_diagonal_mmap (tr_tensor_diagonal_recut_stage_decorate s E j) m) <=>
          !t. t IN tr_tensor_diagonal_recut_Terminals s (tr_tensor_diagonal_recut_capsule_index j)
              ==> x t = tr_tensor_diagonal_recut_starter_bits s A j t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `(j:K#num#(num->(C+bool option)#int)) IN
    tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`) THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_tokens_pass; tr_tensor_diagonal_recut_token;
              tr_tensor_diagonal_recut_query; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_UNIV] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_Terminals; IN_ELIM_THM; tr_tensor_diagonal_recut_terminals] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(tr_tensor_diagonal_recut_tape s = 0)` ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_ROWS_TAPE_POS) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `t DIV tr_tensor_diagonal_recut_tape s <
        tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int)) + 1 /\
      t MOD tr_tensor_diagonal_recut_tape s < tr_tensor_diagonal_recut_tape s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t DIV tr_tensor_diagonal_recut_tape s`;
      `t MOD tr_tensor_diagonal_recut_tape s`; `(x:num->bool) t`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_TOKEN_JOBS] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_SCHG_ISUM_DELTA_SYM; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_terminal; tr_tensor_diagonal_recut_vote];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`k:num`; `b:num`; `z:bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_TOKEN_JOBS] THEN
    MATCH_MP_TAC(INT_ARITH `!x:int. x = &0 ==> x <= &0`) THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:num->bool) (tr_tensor_diagonal_recut_terminal s
         (tr_tensor_diagonal_recut_capsule_index (j:K#num#(num->(C+bool option)#int))) (i,b)) =
      tr_tensor_diagonal_recut_starter_bits s (A:recut_starter) j
        (tr_tensor_diagonal_recut_terminal s (tr_tensor_diagonal_recut_capsule_index j) (i,b))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_recut_Terminals; IN_ELIM_THM;
        TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_TERMINAL_LT];
      COND_CASES_TAC THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Checking the knitting on padded colors.                                   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_tint = new_definition
 `tr_tensor_diagonal_recut_stage_tint (n:num) (ko:num#num) = ((n,FST ko),(n,SND ko))`;;

let tr_tensor_diagonal_recut_stage_socket = new_definition
 `tr_tensor_diagonal_recut_stage_socket E (t:num#num) p =
    tr_tensor_diagonal_recut_stage_tint (FST t)
      (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST t))) (SND t) p)`;;

let tr_tensor_diagonal_recut_stage_root = new_definition
 `tr_tensor_diagonal_recut_stage_root E (t:num#num) =
    if tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E (FST t)))
         (SND t) = SOME 0
    then &1 else &0:int`;;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOT_NONNEG = prove
 (`!E (t:num#num). &0 <= tr_tensor_diagonal_recut_stage_root E t`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_root]);;

let tr_tensor_diagonal_recut_stage_roots = new_definition
 `tr_tensor_diagonal_recut_stage_roots E (m:(K#num#num)#P->num) =
    tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_recut_stage_root E (tr_tensor_diagonal_recut_stage_tile r))`;;

let tr_tensor_diagonal_recut_stage_balanced = new_definition
 `tr_tensor_diagonal_recut_stage_balanced E (m:(K#num#num)#P->num) <=>
    tr_tensor_diagonal_bal (\r. tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r)) m`;;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_BAL_IFF = prove
 (`!E n (V:X->bool) (g:X->(K#num#num)#P) f.
     FINITE V /\ (!a. a IN V ==> tr_tensor_diagonal_recut_stage_tile (g a) = (n,f a))
     ==> (tr_tensor_diagonal_recut_stage_balanced E (tr_tensor_diagonal_multiset_tab V g) <=>
          tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)))
            (tr_tensor_diagonal_multiset_tab V f))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_balanced; tr_tensor_diagonal_bal; TR_TENSOR_DIAGONAL_SOCKETS_TAB] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_dart (V:X->bool))
      (tr_tensor_diagonal_on_ports
        (\r:(K#num#num)#P. tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r)) g) =
    tr_tensor_diagonal_mmap (tr_tensor_diagonal_recut_stage_tint n)
      (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_dart V)
        (tr_tensor_diagonal_on_ports
          (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n))) f))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB; TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART;
     TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG; TR_TENSOR_DIAGONAL_MAP_IN_DART;
     tr_tensor_diagonal_on_ports; tr_tensor_diagonal_recut_stage_socket];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_IN_BAL_MAP_IFF; TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
    TR_TENSOR_DIAGONAL_GSOCK_FINITE_DART; tr_tensor_diagonal_recut_stage_tint;
      tr_tensor_diagonal_swap]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOTS_EQ = prove
 (`!E n (V:X->bool) (g:X->(K#num#num)#P) f.
     FINITE V /\ (!a. a IN V ==> tr_tensor_diagonal_recut_stage_tile (g a) = (n,f a))
     ==> tr_tensor_diagonal_recut_stage_roots E (tr_tensor_diagonal_multiset_tab V g) =
         &(tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n))
             (tr_tensor_diagonal_multiset_tab V f))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_roots; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
               tr_tensor_diagonal_knit_roots; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
               TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB] THEN
  TRANS_TAC EQ_TRANS `isum V (\a:X. if tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit
    (tr_tensor_diagonal_recut_stage_kit E n)) ((f:X->num) a) = SOME 0 then &1 else &0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ; tr_tensor_diagonal_recut_stage_root];
    ASM_SIMP_TAC[GSYM ISUM_RESTRICT_SET; ISUM_CONST; FINITE_RESTRICT; INT_MUL_RID]]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_BALANCED_EMIT = prove
 (`!s (A:recut_starter) E j m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_recut_stage_balanced E (tr_tensor_diagonal_recut_stage_emit s E j m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_BAL_IFF; TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE;
    tr_tensor_diagonal_knit_valid]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOTS_EMIT = prove
 (`!s (A:recut_starter) E j m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_recut_stage_roots E (tr_tensor_diagonal_recut_stage_emit s E j m) = &1`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE; TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB;
    tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_recut_stage_emit;
      TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOTS_EQ; TR_TENSOR_DIAGONAL_RECUT_ROWS_DECORATE]);;

(* ------------------------------------------------------------------------- *)
(* Combining the local checks; decoding.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_stage_local = new_definition
 `tr_tensor_diagonal_recut_stage_local s E =
    IMAGE INL (tr_tensor_diagonal_recut_stage_color s E CROSS tr_tensor_diagonal_recut_stage_color s E) UNION
    IMAGE INR (tr_tensor_diagonal_recut_token s)`;;

let tr_tensor_diagonal_recut_stage_check = new_definition
 `tr_tensor_diagonal_recut_stage_check s (A:recut_starter) E
     (r:(K#num#num)#((C+bool option)#int)) =
    tr_tensor_diagonal_sum_elim
      (tr_tensor_diagonal_socket_charge
         (\r:(K#num#num)#((C+bool option)#int).
            tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r)) r)
      (tr_tensor_diagonal_recut_stage_token s A E r)`;;

let tr_tensor_diagonal_recut_stage_good = new_definition
 `tr_tensor_diagonal_recut_stage_good s (A:recut_starter) E
     (m:(K#num#num)#((C+bool option)#int)->num) <=>
    !c. c IN tr_tensor_diagonal_recut_stage_local s E
        ==> tr_tensor_diagonal_jobs_total (tr_tensor_diagonal_recut_stage_check s A E) m c <= &0`;;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_SOCKET_COLOR = prove
 (`!s (A:recut_starter) E r p.
     tr_tensor_diagonal_recut_stage s A E /\ r IN tr_tensor_diagonal_recut_stage_row s A E /\ p < 4
     ==> tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r) p IN
         tr_tensor_diagonal_recut_stage_color s E CROSS tr_tensor_diagonal_recut_stage_color s E`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
              IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_Tile;
              TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
              tr_tensor_diagonal_recut_stage_socket;
              tr_tensor_diagonal_recut_stage_tint; tr_tensor_diagonal_recut_stage_color;
              tr_tensor_diagonal_recut_stage_tile] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT; tr_tensor_diagonal_knit]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_GOOD_IFF = prove
 (`!s (A:recut_starter) E m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_recut_stage_row s A E) m
     ==> (tr_tensor_diagonal_recut_stage_good s A E m <=>
          tr_tensor_diagonal_recut_stage_balanced E m /\ tr_tensor_diagonal_recut_stage_tokens_pass s A E m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_stage_good; tr_tensor_diagonal_recut_stage_local;
              tr_tensor_diagonal_recut_stage_tokens_pass; tr_tensor_diagonal_recut_stage_balanced;
              FORALL_IN_UNION; FORALL_IN_IMAGE; tr_tensor_diagonal_jobs_total;
              tr_tensor_diagonal_recut_stage_check; tr_tensor_diagonal_sum_elim] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> (a /\ c <=> b /\ c)`) THEN
  MP_TAC(ISPECL [`\r:(K#num#num)#((C+bool option)#int).
      tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r)`;
    `m:(K#num#num)#((C+bool option)#int)->num`] TR_TENSOR_DIAGONAL_SOCKET_CHARGE_LE_IFF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_multiset];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN X_GEN_TAC `k:(num#num)#(num#num)` THEN
  ASM_CASES_TAC `(k:(num#num)#(num#num)) IN tr_tensor_diagonal_recut_stage_color s E CROSS
                                            tr_tensor_diagonal_recut_stage_color s E` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(INT_ARITH `!x:int. x = &0 ==> x <= &0`) THEN
  REWRITE_TAC[tr_tensor_diagonal_misum] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
  X_GEN_TAC `r:(K#num#num)#((C+bool option)#int)` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_socket_charge] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
  REWRITE_TAC[tr_tensor_diagonal_port; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~((k:(num#num)#(num#num)) = tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile
        (r:(K#num#num)#((C+bool option)#int))) p) /\
    ~(k = tr_tensor_diagonal_swap (tr_tensor_diagonal_recut_stage_socket E (tr_tensor_diagonal_recut_stage_tile r) p))`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_CROSS_FST_SND; tr_tensor_diagonal_swap;
      TR_TENSOR_DIAGONAL_RECUT_ROWS_SOCKET_COLOR; tr_tensor_diagonal_multiset];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_pulse; tr_tensor_diagonal_post_at] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_GOOD_EMIT = prove
 (`!s (A:recut_starter) E j m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     j IN tr_tensor_diagonal_recut_starter_job s A /\ m IN tr_tensor_diagonal_recut_stage_state s A E j
     ==> tr_tensor_diagonal_recut_stage_good s A E (tr_tensor_diagonal_recut_stage_emit s E j m)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STAGE_GOOD_IFF; TR_TENSOR_DIAGONAL_RECUT_STAGE_EMIT_ROW;
    TR_TENSOR_DIAGONAL_RECUT_STAGE_BALANCED_EMIT; tr_tensor_diagonal_recut_stage_emit;
    TR_TENSOR_DIAGONAL_RECUT_STAGE_TOKENS_IFF; TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE]);;

let TR_TENSOR_DIAGONAL_RECUT_ROWS_PAIR3 = prove
 (`!(r:(A#B)#C) a b c. r = ((a,b),c) <=> FST (FST r) = a /\ SND (FST r) = b /\ SND r = c`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; CONJ_ASSOC]);;

let TR_TENSOR_DIAGONAL_RECUT_STAGE_DECODE = prove
 (`!s (A:recut_starter) E w m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_stage s A E /\
     w IN tr_tensor_diagonal_recut_starter_Worker s A /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_recut_stage_row s A E) m /\
     ~(m = tr_tensor_diagonal_mempty) /\
     (!r. r IN tr_tensor_diagonal_msupp m ==> tr_tensor_diagonal_recut_stage_tag r = w) /\
     tr_tensor_diagonal_recut_stage_roots E m <= &1 /\ tr_tensor_diagonal_recut_stage_good s A E m
     ==> ?j. j IN tr_tensor_diagonal_recut_starter_job s A /\ tr_tensor_diagonal_recut_starter_worker j = w /\
             ?v. v IN tr_tensor_diagonal_recut_stage_state s A E j /\
                 tr_tensor_diagonal_recut_stage_emit s E j v = m`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `w:K#num` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:K` (X_CHOOSE_THEN `n:num` SUBST1_TAC)) THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_Worker; IN_CROSS; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STAGE_GOOD_IFF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:num->bool` (X_CHOOSE_THEN `g:num->(K#num#num)#((C+bool option)#int)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "row") ASSUME_TAC)))) THEN
  UNDISCH_TAC `tr_tensor_diagonal_multiset_tab V (g:num->(K#num#num)#((C+bool option)#int)) = m` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `!a. a IN V ==> tr_tensor_diagonal_recut_stage_tag ((g:num->(K#num#num)#((C+bool option)#int)) a) =
                               (k:K,n)` (LABEL_TAC "tag") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB];
    ALL_TAC] THEN
  ABBREV_TAC `f = \a:num. SND (tr_tensor_diagonal_recut_stage_tile
    ((g:num->(K#num#num)#((C+bool option)#int)) a))` THEN
  SUBGOAL_THEN `!a. a IN V ==> tr_tensor_diagonal_recut_stage_tile ((g:num->(K#num#num)#((C+bool option)#int)) a) =
                               (n,(f:num->num) a)` (LABEL_TAC "tile") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_tile; tr_tensor_diagonal_recut_stage_tag];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN V ==> (f:num->num) a IN
      tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n))`
    (LABEL_TAC "inR") THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    USE_THEN "tile" (fun th -> MP_TAC(MP (SPEC `a:num` th) (ASSUME `(a:num) IN V`))) THEN
    USE_THEN "row" (fun th -> MP_TAC(MP (SPEC `a:num` th) (ASSUME `(a:num) IN V`))) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
      IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_Tile;
      TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
      tr_tensor_diagonal_recut_stage_tile] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> MP_TAC(REWRITE_RULE[th2] th1))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_tensor_diagonal_multiset_tab V (f:num->num) = tr_tensor_diagonal_mempty)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(tr_tensor_diagonal_multiset_tab V (g:num->(K#num#num)#((C+bool option)#int)) =
                   tr_tensor_diagonal_mempty)` THEN
    REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_mempty; TR_TENSOR_DIAGONAL_MULTISET_COUNT_TAB; NOT_FORALL_THM] THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit (tr_tensor_diagonal_recut_terminals s n)
     (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_KIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_terminals s n`;
    `tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_recut_stage_kit E n)`;
    `tr_tensor_diagonal_multiset_tab V (f:num->num)`] TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_RECUT_STAGE_BAL_IFF;
     TR_TENSOR_DIAGONAL_RECUT_STAGE_ROOTS_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xuniq")))) THEN
  SUBGOAL_THEN `!i. i < n + 1
                    ==> ?!a. (a IN V /\ tr_tensor_diagonal_recut_stage_position s E (n,(f:num->num) a) = SOME 0) /\
                             tr_tensor_diagonal_recut_stage_slot s E (n,f a) = i` (LABEL_TAC "each") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_EACH;
     TR_TENSOR_DIAGONAL_RECUT_ROWS_TAPE_POS];
    ALL_TAC] THEN
  ABBREV_TAC `pick = \i. @a. (a IN V /\ tr_tensor_diagonal_recut_stage_position s E (n,(f:num->num) a) = SOME 0) /\
                             tr_tensor_diagonal_recut_stage_slot s E (n,f a) = i` THEN
  SUBGOAL_THEN `!i. i < n + 1
                    ==> ((pick:num->num) i IN V /\
                         tr_tensor_diagonal_recut_stage_position s E (n,(f:num->num) (pick i)) = SOME 0) /\
                        tr_tensor_diagonal_recut_stage_slot s E (n,f (pick i)) = i` (LABEL_TAC "pick") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = RESTRICTION {i:num | i < n + 1}
    (\i. tr_tensor_diagonal_recut_stage_packet ((g:num->(K#num#num)#((C+bool option)#int)) ((pick:num->num) i)))` THEN
  SUBGOAL_THEN `(k:K,(n:num),(P:num->(C+bool option)#int)) IN
                tr_tensor_diagonal_recut_starter_job s (A:recut_starter)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_JOB; tr_tensor_diagonal_recut_capsule_key;
      tr_tensor_diagonal_recut_capsule_index; tr_tensor_diagonal_recut_capsule_packets] THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pick" (fun th -> MP_TAC(MP (SPEC `i:num` th) (ASSUME `i < n + 1`))) THEN STRIP_TAC THEN
    USE_THEN "row" (fun th -> MP_TAC(MP (SPEC `(pick:num->num) i` th) (ASSUME `(pick:num->num) i IN V`))) THEN
    SIMP_TAC[tr_tensor_diagonal_recut_stage_row; tr_tensor_diagonal_recut_stage_raw; IN_ELIM_THM;
      IN_CROSS_FST_SND; tr_tensor_diagonal_recut_stage_packet];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_mmap (tr_tensor_diagonal_recut_stage_decorate s E (k:K,(n:num),(P:num->(C+bool option)#int)))
      (tr_tensor_diagonal_multiset_tab V (f:num->num)) =
    tr_tensor_diagonal_multiset_tab V (g:num->(K#num#num)#((C+bool option)#int))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_decorate; tr_tensor_diagonal_recut_capsule_key;
                tr_tensor_diagonal_recut_capsule_index; tr_tensor_diagonal_recut_capsule_packets] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_ROWS_PAIR3] THEN
    USE_THEN "tag" (fun th -> MP_TAC(MP (SPEC `a:num` th) (ASSUME `(a:num) IN V`))) THEN
    USE_THEN "tile" (fun th -> MP_TAC(MP (SPEC `a:num` th) (ASSUME `(a:num) IN V`))) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_stage_tag; tr_tensor_diagonal_recut_stage_tile; PAIR_EQ] THEN
    DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `tr_tensor_diagonal_recut_stage_slot s E (n,(f:num->num) a) < n + 1` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
          `E:tr_tensor_diagonal_recut_stage`; `n:num`; `(f:num->num) a`; `0`]
          TR_TENSOR_DIAGONAL_RECUT_ROWS_SLOT_LT) THEN
        ASM_SIMP_TAC[GSYM tr_tensor_diagonal_recut_stage_anchor];
        ALL_TAC] THEN
      SUBGOAL_THEN `(pick:num->num) (tr_tensor_diagonal_recut_stage_slot s E (n,(f:num->num) a)) = a`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[tr_tensor_diagonal_recut_stage_anchor];
        ALL_TAC] THEN
      EXPAND_TAC "P" THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM;
        tr_tensor_diagonal_recut_stage_packet];
      USE_THEN "row" (fun th -> MP_TAC(MP (SPEC `a:num` th) (ASSUME `(a:num) IN V`))) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_row; IN_ELIM_THM;
        tr_tensor_diagonal_recut_stage_allowed] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
    `E:tr_tensor_diagonal_recut_stage`; `(k:K,(n:num),(P:num->(C+bool option)#int))`; `x:num->bool`;
    `tr_tensor_diagonal_multiset_tab V (f:num->num)`] TR_TENSOR_DIAGONAL_RECUT_STAGE_TOKENS_IFF) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_capsule_index] THEN DISCH_TAC THEN
  EXISTS_TAC `(k:K,(n:num),(P:num->(C+bool option)#int))` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_worker; tr_tensor_diagonal_recut_capsule_key;
                  tr_tensor_diagonal_recut_capsule_index] THEN
  EXISTS_TAC `tr_tensor_diagonal_multiset_tab V (f:num->num)` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_stage_emit; TR_TENSOR_DIAGONAL_RECUT_ROWS_STATE;
                  tr_tensor_diagonal_recut_capsule_index] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_ROWS_VALID_CONG THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_diagonal_recut_terminals s n`; `x:num->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_recut_Terminals; IN_ELIM_THM]);;

