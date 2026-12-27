(* ------------------------------------------------------------------------- *)
(* Local descriptions after wiring the kits: a bus with small kit            *)
(* (tr_tensor_diagonal_bus_small: few charge dimensions and records, bounded *)
(* charges, slopes and limits) gives a fast loom for the record codec        *)
(* (header codec times the tiny codec of the kit records):                   *)
(* TR_TENSOR_DIAGONAL_BUS_SMALL_FAST. The preamble and linkage tests are     *)
(* cheap, and the clipping arithmetic of the bonus charges needs modest bit  *)
(* budgets.                                                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_phase_a_bus.ml,        *)
(* Tensor/tr_tensor_diagonal_phase_a_speed.ml and                            *)
(* Tensor/tr_tensor_diagonal_dsl.ml):                                        *)
(* - tr_tensor_diagonal_bus_small s B is a predicate; its conditions         *)
(*   quantify over the kit records (tr_tensor_diagonal_knit_R of the kit)    *)
(*   and the coordinate set of the gate (tr_tensor_diagonal_cost_gate_D);    *)
(*   cardinalities are CARD.                                                 *)
(* - tr_tensor_diagonal_bus_record_codec s B is the product of the header    *)
(*   codec and the tiny codec of the kit records; its validity and domain    *)
(*   (the record set of the bus) are TR_TENSOR_DIAGONAL_BUS_RECORD_CODEC.    *)
(* - Situations are carriers U:X->bool (the convention of                    *)
(*   Tensor/tr_tensor_diagonal_dsl.ml); records and darts read on U are      *)
(*   typed on U. Darts of records are pairs (record, port) in                *)
(*   tr_tensor_diagonal_dart of the record set. Bounds on absolute values    *)
(*   are integer abs bounds; pins are numbers in                             *)
(*   tr_tensor_diagonal_scale_pin s.                                         *)
(* - The validity of the scale is the hypothesis tr_tensor_diagonal_scale s  *)
(*   where bounds are compared (DIAG_BOUND_TAC); that of the bus is          *)
(*   tr_tensor_diagonal_bus s B.                                             *)
(* - tr_tensor_diagonal_bus_small and TR_TENSOR_DIAGONAL_BUS_SMALL_FAST are  *)
(*   used in Tensor/tr_tensor_diagonal_phase_a.ml.                           *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_host_codec.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_bus.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_speed.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The kit size bounds and the record codec.                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_bus_small = new_definition
 `tr_tensor_diagonal_bus_small s (B:diagonal_bus) <=>
    CARD (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)) <= tr_tensor_diagonal_scale_B s 1 /\
    CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))) <=
    2 EXP tr_tensor_diagonal_scale_B s 200 /\
    (!r d. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) /\
           d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
           ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) r d)
               <= &2 pow tr_tensor_diagonal_scale_B s 1) /\
    (!d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
         ==> abs (tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_bus_gate B) d) <= &1) /\
    (!d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
         ==> abs (tr_tensor_diagonal_cost_gate_limit (tr_tensor_diagonal_bus_gate B) d) <=
             &(tr_tensor_diagonal_scale_D s))`;;

let tr_tensor_diagonal_bus_record_codec = new_definition
 `tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus) =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_scale_header_codec s)
      (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))))`;;

(* Validity and domain of the record codec.                                  *)

let TR_TENSOR_DIAGONAL_BUS_SMALL_PROD_DOM = prove
 (`!(c:diagonal_codec) (d:(C->bool)#(E->bool)#(C->E->bool)).
     tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod c d) =
     tr_tensor_diagonal_codec_dom c CROSS tr_tensor_diagonal_codec_dom d`,
  REWRITE_TAC[tr_tensor_diagonal_codec_prod; tr_tensor_diagonal_codec_dom]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_HEADER_EASY = prove
 (`!s w (U:X->bool) S k (h:X->(num->bool)#bool#num).
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k h <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k (\x. FST (h x)) /\
     tr_tensor_diagonal_codec_easy tr_tensor_diagonal_codec_bool w U S k (\x. FST (SND (h x))) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pin_codec s) w U S k (\x. SND (SND (h x)))`,
  REWRITE_TAC[tr_tensor_diagonal_scale_header_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_BUS_RECORD_CODEC = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_bus s B
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_bus_record_codec s B) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_bus_record_codec s B) = tr_tensor_diagonal_bus_record s B`,
  ASM_SMT_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit;
    tr_tensor_diagonal_bus_record_codec; tr_tensor_diagonal_bus_record;
      TR_TENSOR_DIAGONAL_CODEC_PROD;
    TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_CODEC_TINY;
      TR_TENSOR_DIAGONAL_BUS_SMALL_PROD_DOM;
    tr_tensor_diagonal_codec_tiny; tr_tensor_diagonal_codec_restrict;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_TILE_LEN = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_bus_small s B
     ==> tr_tensor_diagonal_codec_len
           (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))))
         <= tr_tensor_diagonal_scale_B s 200`,
  REWRITE_TAC[tr_tensor_diagonal_bus_small; TR_TENSOR_DIAGONAL_CODEC_LEN_TINY] THEN
  MESON_TAC[TR_TENSOR_DIAGONAL_DSL_CLOG2]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_NARROW = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus_small s B
     ==> tr_tensor_diagonal_codec_len
           (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))))
         <= MAX 4 (tr_tensor_diagonal_scale_meso_width s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_SMALL_TILE_LEN) THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `200`; `1000`] TR_TENSOR_DIAGONAL_SCALE_B_MONO) THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_meso_width; ARITH] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The loom test.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN = prove
 (`!s (B:diagonal_bus) r.
     r IN tr_tensor_diagonal_bus_record s B
     ==> FST (FST r) IN tr_tensor_diagonal_scale_pid s /\
         SND (SND (FST r)) IN tr_tensor_diagonal_scale_pin s /\
         SND r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))`,
  ASM_SMT_TAC[tr_tensor_diagonal_bus_record; tr_tensor_diagonal_scale_header; IN_CROSS_FST_SND]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_PREAMBLE = prove
 (`!s (B:diagonal_bus) (U:X->bool) S (r:X->((num->bool)#bool#num)#R).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_bus_record_codec s B)
       (tr_tensor_diagonal_scale_meso_width s) U S 0 r /\
     (!x. x IN U ==> r x IN tr_tensor_diagonal_bus_record s B)
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) U S (tr_tensor_diagonal_scale_B s (10 EXP 9))
           (\x. tr_tensor_diagonal_bus_preamble s B (r x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rt"))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_record_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eh") (LABEL_TAC "et")) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_bus s (B:diagonal_bus)` THEN
    SIMP_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN U ==> SND ((r:X->((num->bool)#bool#num)#R) x) IN
                   tr_tensor_diagonal_codec_dom
                     (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_codec_tiny; tr_tensor_diagonal_codec_restrict;
     TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
     TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_SMALL_NARROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `CARD {a:num | a < tr_tensor_diagonal_scale_header_len s} *
              (((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) * 0 + 1) +
                ((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) * 0 + 1) + 0 + 1) + 1) + 1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\x:X. !a. a IN {a:num | a < tr_tensor_diagonal_scale_header_len s}
                       ==> (tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))
                              (SND ((r:X->((num->bool)#bool#num)#R) x)) = SOME a
                            ==> (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND (r x)) <=>
                                 tr_tensor_diagonal_scale_header_bit s (FST (r x)) a))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[tr_tensor_diagonal_bus_preamble]] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_ALL THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_IMP THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))`;
                   `tr_tensor_diagonal_scale_meso_width s`; `U:X->bool`; `S:((X->bool)->bool)`; `0`;
                   `\x:X. SND ((r:X->((num->bool)#bool#num)#R) x)`;
                   `\t:R. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) t = SOME a`]
      TR_TENSOR_DIAGONAL_CODEC_EASY_GATE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_TINY];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_EQ THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_GATE; TR_TENSOR_DIAGONAL_CODEC_TINY];
      REWRITE_TAC[tr_tensor_diagonal_scale_header_bit] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_codec_easy; TR_TENSOR_DIAGONAL_SCALE_HEADER_INDEX; BIJ; INJ]]];
    REWRITE_TAC[CARD_NUMSEG_LT; MULT_CLAUSES; ADD_CLAUSES] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_HEADER_LEN) THEN
  REWRITE_TAC[GSYM tr_tensor_diagonal_scale_header_len] THEN DISCH_TAC THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `tr_tensor_diagonal_scale_header_len s <= 3 * tr_tensor_diagonal_scale_L s + 2`] []]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_LINK = prove
 (`!s (B:diagonal_bus) (U:X->bool) S (d:X->(((num->bool)#bool#num)#R)#num) d'.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_bus_record_codec s B) tr_tensor_diagonal_codec_port)
       (tr_tensor_diagonal_scale_meso_width s) U S 0 d /\
     tr_tensor_diagonal_codec_easy
       (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_bus_record_codec s B) tr_tensor_diagonal_codec_port)
       (tr_tensor_diagonal_scale_meso_width s) U S 0 d' /\
     (!x. x IN U
          ==> d x IN tr_tensor_diagonal_dart (tr_tensor_diagonal_bus_record s B) /\
              d' x IN tr_tensor_diagonal_dart (tr_tensor_diagonal_bus_record s B))
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) U S (tr_tensor_diagonal_scale_B s (10 EXP 10))
           (\x. tr_tensor_diagonal_bus_linked s B (d x) (d' x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dt")))))) THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_record_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "eh'") (LABEL_TAC "et'")) (LABEL_TAC "ep'")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "eh") (LABEL_TAC "et")) (LABEL_TAC "ep")) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_bus s (B:diagonal_bus)` THEN
    SIMP_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_SMALL_TILE_LEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN U
        ==> tr_tensor_diagonal_bus_forget ((d:X->(((num->bool)#bool#num)#R)#num) x) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) /\
            tr_tensor_diagonal_bus_forget ((d':X->(((num->bool)#bool#num)#R)#num) x) IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) /\
            FST (FST (d x)) IN tr_tensor_diagonal_scale_header s /\
            FST (FST (d' x)) IN tr_tensor_diagonal_scale_header s`
  (LABEL_TAC "ty") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dt" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:X) IN U`))) THEN
    SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_bus_record; IN_CROSS_FST_SND;
      TR_TENSOR_DIAGONAL_BUS_SMALL_PROD_DOM; TR_TENSOR_DIAGONAL_CODEC_PORT;
      tr_tensor_diagonal_bus_forget; tr_tensor_diagonal_codec_tiny;
      tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      tr_tensor_diagonal_port; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) U S
          (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port)) * 0 + 1)
          (\x. p (tr_tensor_diagonal_bus_forget ((d:X->(((num->bool)#bool#num)#R)#num) x),tr_tensor_diagonal_bus_forget ((d':X->(((num->bool)#bool#num)#R)#num) x)))`
  (LABEL_TAC "G") THENL
   [X_GEN_TAC `p:(R#num)#(R#num)->bool` THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_GATE THEN
    SUBGOAL_THEN `tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port)` ASSUME_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PROD THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_TINY; TR_TENSOR_DIAGONAL_CODEC_PORT];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_BUS_SMALL_PROD_DOM]) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_BUS_SMALL_PROD_DOM; IN_CROSS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN
      ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF; tr_tensor_diagonal_bus_forget];
      SUBGOAL_THEN `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) = tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) + 2` ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_TINY; TR_TENSOR_DIAGONAL_CODEC_PORT;
         tr_tensor_diagonal_codec; TR_TENSOR_DIAGONAL_CODEC_LEN_PROD;
         TR_TENSOR_DIAGONAL_CODEC_LEN_PORT];
        ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_codec]) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_PROD] THEN
      MATCH_MP_TAC(ARITH_RULE `x <= w ==> x <= MAX 4 w`) THEN
      REWRITE_TAC[tr_tensor_diagonal_scale_meso_width] THEN
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
        [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) <= tr_tensor_diagonal_scale_B s 200`] []];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC
   `((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port)) * 0 + 1) +
     (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_header_codec s) * (0 + 0 + 2)) + 1) +
    (CARD {i:num | i < tr_tensor_diagonal_scale_L s} *
     (((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port) (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) tr_tensor_diagonal_codec_port)) * 0 + 1) +
       ((tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pid_codec s) * (0 + (0 + 1) + 2)) +
        (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pin_codec s) * (0 + 0 + 2)) + 1) + 1) + 1)) + 1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC
   `\x:X. (tr_tensor_diagonal_bus_internal s (B:diagonal_bus)
             (tr_tensor_diagonal_bus_forget ((d:X->(((num->bool)#bool#num)#R)#num) x)) (tr_tensor_diagonal_bus_forget ((d':X->(((num->bool)#bool#num)#R)#num) x)) /\
           FST (FST (d' x)) = FST (FST (d x))) \/
          (?i. i IN {i:num | i < tr_tensor_diagonal_scale_L s} /\
               (tr_tensor_diagonal_bus_bridge s B (tr_tensor_diagonal_bus_forget (d x)) (tr_tensor_diagonal_bus_forget (d' x)) i /\
                (FST (FST (FST (d' x))) = tr_tensor_diagonal_scale_neighbor s (FST (FST (FST (d x)))) i /\
                 SND (SND (FST (FST (d' x)))) = SND (SND (FST (FST (d x)))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_OR THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
     [USE_THEN "G" (MP_TAC o SPEC `\a:(R#num)#(R#num). tr_tensor_diagonal_bus_internal s (B:diagonal_bus) (FST a) (SND a)`) THEN
      REWRITE_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_EQ; TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_TEST_EX THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [USE_THEN "G" (MP_TAC o SPEC `\a:(R#num)#(R#num). tr_tensor_diagonal_bus_bridge s (B:diagonal_bus) (FST a) (SND a) i`) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "eh" (STRIP_ASSUME_TAC o REWRITE_RULE[TR_TENSOR_DIAGONAL_BUS_SMALL_HEADER_EASY]) THEN
  USE_THEN "eh'" (STRIP_ASSUME_TAC o REWRITE_RULE[TR_TENSOR_DIAGONAL_BUS_SMALL_HEADER_EASY]) THEN
  SUBGOAL_THEN `!x. x IN U ==> FST (FST (FST ((d:X->(((num->bool)#bool#num)#R)#num) x))) IN tr_tensor_diagonal_scale_pid s /\
                               FST (FST (FST ((d':X->(((num->bool)#bool#num)#R)#num) x))) IN tr_tensor_diagonal_scale_pid s /\
                               SND (SND (FST (FST (d x)))) IN tr_tensor_diagonal_scale_pin s /\
                               SND (SND (FST (FST (d' x)))) IN tr_tensor_diagonal_scale_pin s` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_scale_header; IN_CROSS_FST_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_EQ;
    TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID;
    TR_TENSOR_DIAGONAL_SCALE_EASY_NEIGHBOR]]; REWRITE_TAC[tr_tensor_diagonal_bus_linked;
    IN_ELIM_THM]];
    REWRITE_TAC[CARD_NUMSEG_LT; MULT_CLAUSES; ADD_CLAUSES; TR_TENSOR_DIAGONAL_SCALE_PID_LEN] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_HEADER_LEN) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_PIN_LEN) THEN
  REPEAT DISCH_TAC THEN
  DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_header_codec s) <= 3 * tr_tensor_diagonal_scale_L s + 2`;
     ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pin_codec s) <= 2 * tr_tensor_diagonal_scale_L s + 1`] []]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_TEST = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B
     ==> tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s)
           (tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_bus_record_codec s B)))
           (tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_bus_record_codec s B)))
           (tr_tensor_diagonal_scale_loom_budget s) (tr_tensor_diagonal_loom_test (tr_tensor_diagonal_bus_loom s B))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_RECORD_CODEC) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_env (tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus))`;
                 `tr_tensor_diagonal_scale_meso_width s`; `0`] TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  ABBREV_TAC `S = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus)))` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ETA_AX] o BETA_RULE o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_EASY_SELF) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_env (tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus)))
        ==> FST x IN tr_tensor_diagonal_bus_record s B /\
            (!i. i < 4 ==> SND x i IN tr_tensor_diagonal_dart (tr_tensor_diagonal_bus_record s B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_ENV; tr_tensor_diagonal_env; IN_CROSS_FST_SND;
      IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_port; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_test] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 9) +
              CARD {u:num | u < 4} * (tr_tensor_diagonal_scale_B s (10 EXP 10) + 1) + 1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\e:(((num->bool)#bool#num)#R)#(num->(((num->bool)#bool#num)#R)#num).
                tr_tensor_diagonal_bus_preamble s (B:diagonal_bus) (FST e) /\
                (!u. u IN {u:num | u < 4} ==> tr_tensor_diagonal_bus_linked s B (FST e,u) (SND e u))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM]] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_PREAMBLE;
    TR_TENSOR_DIAGONAL_TEST_ALL; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_TENSOR_DIAGONAL_BUS_SMALL_LINK;
    TR_TENSOR_DIAGONAL_CODEC_EASY_PROD; TR_TENSOR_DIAGONAL_CODEC_EASY_CONST;
    TR_TENSOR_DIAGONAL_CODEC_EASY_NBR; TR_TENSOR_DIAGONAL_MAP_IN_DART];
    REWRITE_TAC[CARD_NUMSEG_LT; tr_tensor_diagonal_scale_loom_budget] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic bounds.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BUS_SMALL_PIN_BOUND = prove
 (`!s i. i IN tr_tensor_diagonal_scale_pin s ==> abs (&i:int) <= &(tr_tensor_diagonal_scale_D s)`,
  REWRITE_TAC[tr_tensor_diagonal_scale_pin; IN_ELIM_THM; INT_ABS_NUM; INT_OF_NUM_LE] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_STEP_BOUND = prove
 (`!s (B:diagonal_bus) i d.
     tr_tensor_diagonal_bus_small s B /\ i IN tr_tensor_diagonal_scale_pin s /\
     d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
     ==> abs (tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_bus_gate B) d * tr_tensor_diagonal_scale_shift i)
         <= &(tr_tensor_diagonal_scale_D s)`,
  REWRITE_TAC[tr_tensor_diagonal_bus_small] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_SMALL_PIN_BOUND) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:D` o check (fun th -> can (find_term ((=) `tr_tensor_diagonal_cost_gate_slope:(D)tr_tensor_diagonal_cost_gate->D->int`)) (concl th))) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_scale_shift; INT_ABS_MUL; INT_ABS_NEG] THEN
  REPEAT DISCH_TAC THEN
  TRANS_TAC INT_LE_TRANS `&1 * &(tr_tensor_diagonal_scale_D s):int` THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_MUL2 THEN ASM_REWRITE_TAC[INT_ABS_POS]; INT_ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_OFFSET_BOUND = prove
 (`!s (B:diagonal_bus) i d.
     tr_tensor_diagonal_bus_small s B /\ i IN tr_tensor_diagonal_scale_pin s /\
     d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
     ==> abs (tr_tensor_diagonal_bus_offset B i d) <= &(tr_tensor_diagonal_scale_D s + tr_tensor_diagonal_scale_D s)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_STEP_BOUND; tr_tensor_diagonal_bus_small;
    tr_tensor_diagonal_bus_offset]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_TILE = prove
 (`!s (B:diagonal_bus) t d.
     tr_tensor_diagonal_bus_small s B /\
     t IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) /\
     d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
     ==> abs (tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) t d)
         <= &2 pow tr_tensor_diagonal_scale_B s 1`,
  SIMP_TAC[tr_tensor_diagonal_bus_small]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_EXP_BOUND = prove
 (`!s (B:diagonal_bus) r.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B /\
     r IN tr_tensor_diagonal_bus_record s B
     ==> abs (tr_tensor_diagonal_loom_exp (tr_tensor_diagonal_bus_loom s B) r)
         <= &2 pow tr_tensor_diagonal_scale_B s (10 EXP 9)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_exp] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN) THEN
  MATCH_MP_TAC(INT_ARITH `!a b x y z:int. abs a <= x /\ abs b <= y /\ x + y <= z ==> abs (a + b) <= z`) THEN
  EXISTS_TAC `&(tr_tensor_diagonal_scale_D s):int` THEN
  EXISTS_TAC `(&2:int) pow tr_tensor_diagonal_scale_B s 1` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_bus_bonus; tr_tensor_diagonal_scale_shift;
     TR_TENSOR_DIAGONAL_BUS_SMALL_PIN_BOUND];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_TILE; tr_tensor_diagonal_bus;
      tr_tensor_diagonal_cost_gate];
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_BOUND = prove
 (`!s (B:diagonal_bus) r d.
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B /\
     r IN tr_tensor_diagonal_bus_record s B /\ d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
     ==> abs (tr_tensor_diagonal_loom_charge (tr_tensor_diagonal_bus_loom s B) r d)
         <= &2 pow tr_tensor_diagonal_scale_B s (10 EXP 9)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_charge] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN) THEN
  MATCH_MP_TAC(INT_ARITH `!a b x y z:int. abs a <= x /\ abs b <= y /\ x + y <= z ==> abs (a + b) <= z`) THEN
  EXISTS_TAC `(&2:int) pow tr_tensor_diagonal_scale_B s 1` THEN
  EXISTS_TAC `&(tr_tensor_diagonal_scale_D s + tr_tensor_diagonal_scale_D s):int` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_TILE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_bus_bonus] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_ABS_NUM; INT_POS] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BUS_SMALL_OFFSET_BOUND THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]);;

(* ------------------------------------------------------------------------- *)
(* The fast loom.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_EASY = prove
 (`!s (B:diagonal_bus) w (U:X->bool) S k a.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_bus_record_codec s B) w U S k a <=>
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_header_codec s) w U S k (\x. FST (a x)) /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))))
       w U S k (\x. SND (a x))`,
  REWRITE_TAC[tr_tensor_diagonal_bus_record_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PROD_IFF]);;

let TR_TENSOR_DIAGONAL_BUS_SMALL_FAST = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_scale s /\ tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_small s B
     ==> tr_tensor_diagonal_loom_fast s (tr_tensor_diagonal_bus_loom s B) (tr_tensor_diagonal_bus_record_codec s B)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_RECORD_CODEC) THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_bus s (B:diagonal_bus)` THEN
    SIMP_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_SMALL_NARROW) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_BUS_SMALL_TILE_LEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus)`; `tr_tensor_diagonal_scale_meso_width s`; `0`]
    TR_TENSOR_DIAGONAL_CODEC_EASY_ID) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S = tr_tensor_diagonal_codec_src (tr_tensor_diagonal_bus_record_codec s (B:diagonal_bus))` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_EASY; TR_TENSOR_DIAGONAL_BUS_SMALL_HEADER_EASY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "epid") (CONJUNCTS_THEN2 (LABEL_TAC "ebool") (LABEL_TAC "epin")))
                             (LABEL_TAC "et")) THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_diagonal_bus_record s (B:diagonal_bus)
                    ==> SND x IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))))`
  (LABEL_TAC "tt") THENL
   [SIMP_TAC[tr_tensor_diagonal_codec_tiny; tr_tensor_diagonal_codec_restrict;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:R->bool. tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_bus_record s (B:diagonal_bus)) S 1
                              (\x. f (SND x))` (LABEL_TAC "GB") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))`; `tr_tensor_diagonal_scale_meso_width s`; `tr_tensor_diagonal_bus_record s (B:diagonal_bus)`;
                   `S:((((num->bool)#bool#num)#R)->bool)->bool`; `0`;
                   `\x:((num->bool)#bool#num)#R. SND x`; `f:R->bool`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_TINY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:R->int. tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_bus_record s (B:diagonal_bus)) S 1
                              (\x. f (SND x))` (LABEL_TAC "GD") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))`; `tr_tensor_diagonal_scale_meso_width s`; `tr_tensor_diagonal_bus_record s (B:diagonal_bus)`;
                   `S:((((num->bool)#bool#num)#R)->bool)->bool`; `0`;
                   `\x:((num->bool)#bool#num)#R. SND x`; `f:R->int`] TR_TENSOR_DIAGONAL_CODEC_EASY_GATE_DIGITS) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_TINY];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_bit (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_bus_record s (B:diagonal_bus)) S
                  (tr_tensor_diagonal_scale_B s (10 EXP 9))
                  (\x. tr_tensor_diagonal_bus_marked B (SND x) /\ FST (FST x) = tr_tensor_diagonal_scale_origin s)`
  (LABEL_TAC "anchor") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN
    EXISTS_TAC `1 + tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_pid_codec s) * (0 + 2) + 1` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_AND; TR_TENSOR_DIAGONAL_CODEC_EASY_EQ_CONST;
        TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN;
        TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_SCALE_PID_LEN] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_diagonal_bus_record s (B:diagonal_bus)
                    ==> SND (SND (FST x)) < tr_tensor_diagonal_scale_D s + 1 /\
                        abs (&(SND (SND (FST x))):int) <= &2 pow tr_tensor_diagonal_scale_B s (10 EXP 9)`
  (LABEL_TAC "pinb") THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN) THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_pin; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_POW; INT_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `tr_tensor_diagonal_scale_D s` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_bus_record s (B:diagonal_bus)) S
                  (tr_tensor_diagonal_scale_B s (10 EXP 10))
                  (\x. tr_tensor_diagonal_scale_shift (SND (SND (FST x))))` (LABEL_TAC "shiftD") THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `(tr_tensor_diagonal_scale_B s (10 EXP 9) + 2) * (0 + 3)` THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_scale_shift] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_NEG THEN
      ASM_SMT_TAC[tr_tensor_diagonal_n_digits; TR_TENSOR_DIAGONAL_CODEC_EASY_FIN_VAL;
        tr_tensor_diagonal_scale_pin_codec];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate (B:diagonal_bus))
                    ==> tr_tensor_diagonal_digits (tr_tensor_diagonal_scale_meso_width s) (tr_tensor_diagonal_bus_record s B) S
                          (tr_tensor_diagonal_scale_B s (10 EXP 12))
                          (\x. tr_tensor_diagonal_bus_offset B (SND (SND (FST x))) d)` (LABEL_TAC "offD") THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
    EXISTS_TAC `(tr_tensor_diagonal_scale_B s (10 EXP 9) + 2) *
                (((tr_tensor_diagonal_scale_B s (10 EXP 9) + 2) *
                  (0 + tr_tensor_diagonal_scale_B s (10 EXP 10) + 3 * (tr_tensor_diagonal_scale_B s (10 EXP 9) + 2))) +
                 0 + 3)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_bus_offset] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_SUB THEN
      REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MUL THEN
        ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST] THEN
        X_GEN_TAC `x:((num->bool)#bool#num)#R` THEN DISCH_TAC THEN
        TRANS_TAC INT_LE_TRANS `&(tr_tensor_diagonal_scale_D s):int` THEN CONJ_TAC THENL
         [MATCH_MP_TAC TR_TENSOR_DIAGONAL_BUS_SMALL_STEP_BOUND THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN];
          REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
        X_GEN_TAC `x:((num->bool)#bool#num)#R` THEN DISCH_TAC THEN
        MATCH_MP_TAC INT_LE_TRANS THEN
        EXISTS_TAC `&(tr_tensor_diagonal_scale_D s + tr_tensor_diagonal_scale_D s):int` THEN CONJ_TAC THENL
         [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_SMALL_OFFSET_BOUND;
           TR_TENSOR_DIAGONAL_BUS_SMALL_RECORD_IN; tr_tensor_diagonal_bus_offset];
          REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]];
      DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_fast; TR_TENSOR_DIAGONAL_BUS_SMALL_TEST;
    tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_R; tr_tensor_diagonal_loom_D;
    tr_tensor_diagonal_loom_mark; tr_tensor_diagonal_loom_label; tr_tensor_diagonal_loom_weight;
    tr_tensor_diagonal_loom_exp; tr_tensor_diagonal_loom_charge] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_bus_small s (B:diagonal_bus)` THEN
  SIMP_TAC[tr_tensor_diagonal_bus_small];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 9) + (tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) + 1) + 1` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_bus_record_codec] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; TR_TENSOR_DIAGONAL_CODEC_TINY;
                 TR_TENSOR_DIAGONAL_SCALE_FAST_HEADER_CODEC; TR_TENSOR_DIAGONAL_CODEC_FAST_SHORT];
    REWRITE_TAC[tr_tensor_diagonal_scale_loom_budget] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
      [ASSUME `tr_tensor_diagonal_codec_len (tr_tensor_diagonal_codec_tiny (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))))) <= tr_tensor_diagonal_scale_B s 200`] []];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN EXISTS_TAC `1` THEN CONJ_TAC THENL
   [USE_THEN "GB" (MP_TAC o SPEC `tr_tensor_diagonal_bus_marked (B:diagonal_bus)`) THEN REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_scale_loom_budget; TR_TENSOR_DIAGONAL_SCALE_B_POS; ARITH_RULE `1 <= n <=> 0 < n`]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN EXISTS_TAC `0` THEN REWRITE_TAC[LE_0;
      tr_tensor_diagonal_soup_input_codec; GSYM tr_tensor_diagonal_scale_pid_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_PROD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN EXISTS_TAC `1` THEN CONJ_TAC THENL
   [USE_THEN "GD" (MP_TAC o SPEC `tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_bus_kit (B:diagonal_bus))`) THEN
    REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_scale_loom_budget; TR_TENSOR_DIAGONAL_SCALE_B_POS; ARITH_RULE `1 <= n <=> 0 < n`]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC `(tr_tensor_diagonal_scale_B s (10 EXP 9) + 2) *
              ((tr_tensor_diagonal_scale_B s (10 EXP 9) + tr_tensor_diagonal_scale_B s (10 EXP 10) + 0 + 1) + 1 + 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ADD THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_bus_bonus] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN
       ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST];
      USE_THEN "GD" (MP_TAC o SPEC `\v:R. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) v (tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_bus_gate B))`) THEN
      REWRITE_TAC[];
      ASM_SMT_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_exp;
        TR_TENSOR_DIAGONAL_BUS_SMALL_EXP_BOUND]];
    REWRITE_TAC[tr_tensor_diagonal_scale_loom_budget] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    X_GEN_TAC `x:((num->bool)#bool#num)#R` THEN DISCH_TAC THEN
  TRANS_TAC INT_LE_TRANS `(&2:int) pow tr_tensor_diagonal_scale_B s (10 EXP 9)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_exp]
     TR_TENSOR_DIAGONAL_BUS_SMALL_EXP_BOUND];
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE; tr_tensor_diagonal_scale_loom_budget] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    X_GEN_TAC `d:D` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_MONO THEN
  EXISTS_TAC `(tr_tensor_diagonal_scale_B s (10 EXP 9) + 2) *
              (1 + (tr_tensor_diagonal_scale_B s (10 EXP 9) + tr_tensor_diagonal_scale_B s (10 EXP 12) + 0 + 1) + 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ADD THEN REPEAT CONJ_TAC THENL
     [USE_THEN "GD" (MP_TAC o SPEC `\v:R. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus))) v d`) THEN
      REWRITE_TAC[];
      REWRITE_TAC[tr_tensor_diagonal_bus_bonus] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DIGITS_ITE THEN
        ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DIGITS_CONST];
      ASM_SMT_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_charge;
        TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_BOUND]];
    REWRITE_TAC[tr_tensor_diagonal_scale_loom_budget] THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []];
    MAP_EVERY X_GEN_TAC [`x:((num->bool)#bool#num)#R`; `d:D`] THEN STRIP_TAC THEN
  TRANS_TAC INT_LE_TRANS `(&2:int) pow tr_tensor_diagonal_scale_B s (10 EXP 9)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_charge]
     TR_TENSOR_DIAGONAL_BUS_SMALL_CHARGE_BOUND];
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LE; tr_tensor_diagonal_scale_loom_budget] THEN
    DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []]]);;
