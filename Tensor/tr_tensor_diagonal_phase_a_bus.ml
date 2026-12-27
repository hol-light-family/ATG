(* ------------------------------------------------------------------------- *)
(* A kit on the hypercube as a loom: the terminals of a processor (header    *)
(* bits, then cable slots), the query of an invocation, joint calls (pin and *)
(* wiring); a bus (kit and cost gate) gives a loom whose records are kit     *)
(* records stamped with a header, weaving each kit internally and across     *)
(* cables, inputs entered at the root; deals (a call and a kit configuration *)
(* at each processor) and their records, cost, exponent; the loom of a       *)
(* correct bus (tr_tensor_diagonal_bus_correct) is regular                   *)
(* (TR_TENSOR_DIAGONAL_BUS_REGULAR), and for a bounded and correct bus       *)
(* (tr_tensor_diagonal_bus_bounded) its value is the sum over calls of the   *)
(* bundle values (TR_TENSOR_DIAGONAL_BUS_LOOM_VAL).                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_host.ml,               *)
(* Tensor/tr_tensor_diagonal_disk_cable.ml,                                  *)
(* Tensor/tr_tensor_diagonal_grammar_knit.ml and                             *)
(* Tensor/tr_tensor_diagonal_phase_a_loom.ml):                               *)
(* - Terminals are numbers below tr_tensor_diagonal_scale_arity s; the       *)
(*   early terminals are the numbers below                                   *)
(*   tr_tensor_diagonal_scale_header_len s (no constant);                    *)
(*   tr_tensor_diagonal_scale_cable s i j is                                 *)
(*   tr_tensor_diagonal_scale_cable_term s at that length.                   *)
(*   tr_tensor_diagonal_scale_header_bit reads the header codec at a chosen  *)
(*   enumeration of its bits (tr_tensor_diagonal_scale_header_index).        *)
(*   tr_tensor_diagonal_scale_ask and tr_tensor_diagonal_scale_query are     *)
(*   RESTRICTION-ed to the terminals, so that                                *)
(*   TR_TENSOR_DIAGONAL_SCALE_ASK_INJ and TR_TENSOR_DIAGONAL_SCALE_QUERY_INJ *)
(*   speak of equalities of functions.                                       *)
(* - The header of a processor is tr_tensor_diagonal_scale_header_of         *)
(*   (tr_tensor_diagonal_scale_header is the set of headers of               *)
(*   Tensor/tr_tensor_diagonal_host.ml). The calls are the set               *)
(*   tr_tensor_diagonal_scale_call s of pairs (pin, wiring).                 *)
(*   tr_tensor_diagonal_scale_origin s is the all-false pid (RESTRICTION to  *)
(*   the numbers below tr_tensor_diagonal_scale_L s).                        *)
(*   tr_tensor_diagonal_scale_shift does not take the scale.                 *)
(* - A bus is a define_type record (R,K,D)tr_tensor_diagonal_bus over the    *)
(*   kit types (kit and gate), with validity tr_tensor_diagonal_bus s B (kit *)
(*   of arity terminals, cost gate, finite coordinate set). The records and  *)
(*   the deals are sets (tr_tensor_diagonal_bus_record,                      *)
(*   tr_tensor_diagonal_bus_deal); deals are pairs (call, configuration      *)
(*   family on the pids). The root (the number 0) is not a constant.         *)
(* - tr_tensor_diagonal_bus_bonus is integer valued; vector valued uses      *)
(*   (the charges of the loom) are pointwise. tr_tensor_diagonal_bus_loom    *)
(*   is a loom of Tensor/tr_tensor_diagonal_phase_a_loom.ml with statistics  *)
(*   the coordinate set of the gate; its validity is                         *)
(*   TR_TENSOR_DIAGONAL_BUS_LOOM.                                            *)
(* - tr_tensor_diagonal_bus_records (it takes the scale and the input, not   *)
(*   the bus), tr_tensor_diagonal_bus_cost, tr_tensor_diagonal_bus_exponent  *)
(*   and tr_tensor_diagonal_bus_accepted are defined for any pair; theorems  *)
(*   assume deals in tr_tensor_diagonal_bus_deal s B x. Inputs x range over  *)
(*   all functions (num->bool)->bool (values only matter on the pids).       *)
(* - tr_tensor_diagonal_bus_correct quantifies over finite vertex sets of    *)
(*   numbers (as tr_tensor_diagonal_loom_regular), with the map validity     *)
(*   and the typing of the vertex labels.                                    *)
(* - Sums over calls are sums over the finite set of calls.                  *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_cable.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_knit.ml";;
needs "Tensor/tr_tensor_diagonal_host.ml";;
needs "Tensor/tr_tensor_diagonal_phase_a_loom.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Terminals of a processor and queries.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_header_len = new_definition
 `tr_tensor_diagonal_scale_header_len s = tr_tensor_diagonal_codec_len (tr_tensor_diagonal_scale_header_codec s)`;;

let tr_tensor_diagonal_scale_arity = new_definition
 `tr_tensor_diagonal_scale_arity s =
    tr_tensor_diagonal_scale_header_len s + tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`;;

let tr_tensor_diagonal_scale_header_index = new_definition
 `tr_tensor_diagonal_scale_header_index s =
    @e. BIJ e {i:num | i < tr_tensor_diagonal_scale_header_len s}
            (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_scale_header_codec s))`;;

let TR_TENSOR_DIAGONAL_SCALE_HEADER_INDEX = prove
 (`!s. BIJ (tr_tensor_diagonal_scale_header_index s) {i:num | i < tr_tensor_diagonal_scale_header_len s}
           (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_scale_header_codec s))`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_header_index] THEN CONV_TAC SELECT_CONV THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_scale_header_codec s))` ASSUME_TAC THENL
   [SMT_TAC[TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS; tr_tensor_diagonal_codec]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_scale_header_codec s)`;
                 `tr_tensor_diagonal_scale_header_len s`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; tr_tensor_diagonal_scale_header_len; tr_tensor_diagonal_codec_len] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->num+1+num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:num->num+1+num` THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let tr_tensor_diagonal_scale_header_bit = new_definition
 `tr_tensor_diagonal_scale_header_bit s (h:(num->bool)#bool#num) i <=>
    tr_tensor_diagonal_codec_val (tr_tensor_diagonal_scale_header_codec s) h
      (tr_tensor_diagonal_scale_header_index s i)`;;

let tr_tensor_diagonal_scale_cable = new_definition
 `tr_tensor_diagonal_scale_cable s i j =
    tr_tensor_diagonal_scale_cable_term s (tr_tensor_diagonal_scale_header_len s) i j`;;

let tr_tensor_diagonal_scale_ask = new_definition
 `tr_tensor_diagonal_scale_ask s (u:((num->bool)#bool#num)#(num->num->bool)) =
    RESTRICTION {t:num | t < tr_tensor_diagonal_scale_arity s}
      (\t. if t < tr_tensor_diagonal_scale_header_len s
           then tr_tensor_diagonal_scale_header_bit s (FST u) t
           else SND u ((t - tr_tensor_diagonal_scale_header_len s) DIV tr_tensor_diagonal_scale_n s)
                      ((t - tr_tensor_diagonal_scale_header_len s) MOD tr_tensor_diagonal_scale_n s))`;;

let TR_TENSOR_DIAGONAL_SCALE_ASK_EARLY = prove
 (`!s (u:((num->bool)#bool#num)#(num->num->bool)) i.
     i < tr_tensor_diagonal_scale_header_len s
     ==> (tr_tensor_diagonal_scale_ask s u i <=> tr_tensor_diagonal_scale_header_bit s (FST u) i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_scale_ask; RESTRICTION; IN_ELIM_THM;
    tr_tensor_diagonal_scale_arity; ARITH_RULE `i < a ==> i < a + b`]);;

let TR_TENSOR_DIAGONAL_SCALE_ASK_CABLE = prove
 (`!s (u:((num->bool)#bool#num)#(num->num->bool)) i j.
     i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
     ==> (tr_tensor_diagonal_scale_ask s u (tr_tensor_diagonal_scale_cable s i j) <=> SND u i j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_scale_ask; tr_tensor_diagonal_scale_cable; tr_tensor_diagonal_scale_cable_term;
              RESTRICTION; IN_ELIM_THM; tr_tensor_diagonal_scale_arity] THEN
  SUBGOAL_THEN `i * tr_tensor_diagonal_scale_n s + j < tr_tensor_diagonal_scale_L s * tr_tensor_diagonal_scale_n s`
  ASSUME_TAC THENL
   [TRANS_TAC LTE_TRANS `(i + 1) * tr_tensor_diagonal_scale_n s` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[DIVMOD_UNIQ]);;

let TR_TENSOR_DIAGONAL_SCALE_TERMINAL_CASES = prove
 (`!s t. t < tr_tensor_diagonal_scale_arity s
         ==> t < tr_tensor_diagonal_scale_header_len s \/
             ?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
                   t = tr_tensor_diagonal_scale_cable s i j`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t < tr_tensor_diagonal_scale_header_len s` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_LOWER_N_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `u = t - tr_tensor_diagonal_scale_header_len s` THEN
  MAP_EVERY EXISTS_TAC [`u DIV tr_tensor_diagonal_scale_n s`; `u MOD tr_tensor_diagonal_scale_n s`] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_scale_cable; tr_tensor_diagonal_scale_cable_term; RDIV_LT_EQ;
    tr_tensor_diagonal_scale_arity]);;

let TR_TENSOR_DIAGONAL_SCALE_ASK_INJ = prove
 (`!s u v. u IN tr_tensor_diagonal_scale_invoc s /\ v IN tr_tensor_diagonal_scale_invoc s /\
           tr_tensor_diagonal_scale_ask s u = tr_tensor_diagonal_scale_ask s v
           ==> u = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FST (u:((num->bool)#bool#num)#(num->num->bool)) = FST v /\ SND u = SND v`
    (fun th -> ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ; th]) THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_HOST_CODECS) THEN
    REWRITE_TAC[tr_tensor_diagonal_codec] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `FST (u:((num->bool)#bool#num)#(num->num->bool)) IN tr_tensor_diagonal_scale_header s /\
                  FST (v:((num->bool)#bool#num)#(num->num->bool)) IN tr_tensor_diagonal_scale_header s`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_scale_invoc; IN_CROSS_FST_SND];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:num+1+num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SCALE_HEADER_INDEX) THEN
    REWRITE_TAC[BIJ; SURJ; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_scale_header_bit; TR_TENSOR_DIAGONAL_SCALE_ASK_EARLY];
    UNDISCH_TAC `u IN tr_tensor_diagonal_scale_invoc s` THEN UNDISCH_TAC `v IN tr_tensor_diagonal_scale_invoc s` THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_invoc; IN_CROSS_FST_SND;
                tr_tensor_diagonal_scale_cables; IN_CARTESIAN_PRODUCT; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_SMT_TAC[FUN_EQ_THM; TR_TENSOR_DIAGONAL_SCALE_ASK_CABLE]]);;

(* Joint calls (pin, wiring), headers, invocations and queries.             *)

let tr_tensor_diagonal_scale_call = new_definition
 `tr_tensor_diagonal_scale_call s = tr_tensor_diagonal_scale_pin s CROSS tr_tensor_diagonal_scale_wiring s`;;

let tr_tensor_diagonal_scale_header_of = new_definition
 `tr_tensor_diagonal_scale_header_of (x:(num->bool)->bool) (c:num#((num->bool)->num->num->bool)) (p:num->bool) =
    (p,x p,FST c)`;;

let tr_tensor_diagonal_scale_invoke = new_definition
 `tr_tensor_diagonal_scale_invoke (x:(num->bool)->bool) (c:num#((num->bool)->num->num->bool)) (p:num->bool) =
    (tr_tensor_diagonal_scale_header_of x c p,SND c p)`;;

let tr_tensor_diagonal_scale_query = new_definition
 `tr_tensor_diagonal_scale_query s (x:(num->bool)->bool) (c:num#((num->bool)->num->num->bool)) (p:num->bool) =
    tr_tensor_diagonal_scale_ask s (tr_tensor_diagonal_scale_invoke x c p)`;;

let tr_tensor_diagonal_scale_origin = new_definition
 `tr_tensor_diagonal_scale_origin s = RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F)`;;

let TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID = prove
 (`!s. tr_tensor_diagonal_scale_origin s IN tr_tensor_diagonal_scale_pid s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_origin; tr_tensor_diagonal_scale_pid; IN_ELIM_THM;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_INVOKE_IN = prove
 (`!s x c p. c IN tr_tensor_diagonal_scale_call s /\ p IN tr_tensor_diagonal_scale_pid s
             ==> tr_tensor_diagonal_scale_invoke x c p IN tr_tensor_diagonal_scale_invoc s`,
  ASM_SIMP_TAC[tr_tensor_diagonal_scale_call; tr_tensor_diagonal_scale_invoke;
    tr_tensor_diagonal_scale_header_of; tr_tensor_diagonal_scale_invoc;
    tr_tensor_diagonal_scale_header; tr_tensor_diagonal_scale_wiring; IN_CROSS_FST_SND; IN_ELIM_THM;
    IN_CARTESIAN_PRODUCT; IN_UNIV]);;

let TR_TENSOR_DIAGONAL_SCALE_QUERY_INJ = prove
 (`!s x c d. c IN tr_tensor_diagonal_scale_call s /\ d IN tr_tensor_diagonal_scale_call s /\
             (!p. p IN tr_tensor_diagonal_scale_pid s
                  ==> tr_tensor_diagonal_scale_query s x c p = tr_tensor_diagonal_scale_query s x d p)
             ==> c = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
                    ==> tr_tensor_diagonal_scale_invoke x c p = tr_tensor_diagonal_scale_invoke x d p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_ASK_INJ THEN EXISTS_TAC `s:tr_tensor_diagonal_scale` THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_INVOKE_IN; GSYM tr_tensor_diagonal_scale_query];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_scale_invoke; tr_tensor_diagonal_scale_header_of; PAIR_EQ]) THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID];
    UNDISCH_TAC `c IN tr_tensor_diagonal_scale_call s` THEN UNDISCH_TAC `d IN tr_tensor_diagonal_scale_call s` THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_call; tr_tensor_diagonal_scale_wiring;
                IN_CROSS_FST_SND;
                IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
    ASM_SMT_TAC[FUN_EQ_THM]]);;

let tr_tensor_diagonal_scale_shift = new_definition
 `tr_tensor_diagonal_scale_shift (i:num) = --(&i):int`;;

let TR_TENSOR_DIAGONAL_SCALE_SHIFT_NONPOS = prove
 (`!i. tr_tensor_diagonal_scale_shift i <= &0`,
  REWRITE_TAC[tr_tensor_diagonal_scale_shift] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Buses and their looms.                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_bus_INDUCT,tr_tensor_diagonal_bus_RECURSION = define_type
 "tr_tensor_diagonal_bus =
    tr_tensor_diagonal_mk_bus ((A,B,C)tr_tensor_diagonal_kit) ((C)tr_tensor_diagonal_cost_gate)";;

let tr_tensor_diagonal_bus_kit = define
 `tr_tensor_diagonal_bus_kit (tr_tensor_diagonal_mk_bus (U:(R,K,D)tr_tensor_diagonal_kit) G) = U`;;

let tr_tensor_diagonal_bus_gate = define
 `tr_tensor_diagonal_bus_gate (tr_tensor_diagonal_mk_bus (U:(R,K,D)tr_tensor_diagonal_kit) G) = G`;;

(* The type tr_tensor_diagonal_bus with its type variables R, K, D.          *)
new_type_abbrev("diagonal_bus",`:(R,K,D)tr_tensor_diagonal_bus`);;

let tr_tensor_diagonal_bus = new_definition
 `tr_tensor_diagonal_bus s (B:diagonal_bus) <=>
    tr_tensor_diagonal_kit (tr_tensor_diagonal_scale_arity s) (tr_tensor_diagonal_bus_kit B) /\
    tr_tensor_diagonal_cost_gate (tr_tensor_diagonal_bus_gate B) /\
    FINITE (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B))`;;

let tr_tensor_diagonal_bus_record = new_definition
 `tr_tensor_diagonal_bus_record s (B:diagonal_bus) =
    tr_tensor_diagonal_scale_header s CROSS
    tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))`;;

let tr_tensor_diagonal_bus_marked = new_definition
 `tr_tensor_diagonal_bus_marked (B:diagonal_bus) t <=>
    tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) t = SOME 0`;;

let tr_tensor_diagonal_bus_bonus = new_definition
 `tr_tensor_diagonal_bus_bonus s (B:diagonal_bus) (f:num->int) (r:((num->bool)#bool#num)#R) =
    if tr_tensor_diagonal_bus_marked B (SND r) /\ FST (FST r) = tr_tensor_diagonal_scale_origin s
    then f (SND (SND (FST r))) else &0`;;

let tr_tensor_diagonal_bus_offset = new_definition
 `tr_tensor_diagonal_bus_offset (B:diagonal_bus) i (d:D) =
    tr_tensor_diagonal_cost_gate_slope (tr_tensor_diagonal_bus_gate B) d * tr_tensor_diagonal_scale_shift i -
    tr_tensor_diagonal_cost_gate_limit (tr_tensor_diagonal_bus_gate B) d`;;

let tr_tensor_diagonal_bus_preamble = new_definition
 `tr_tensor_diagonal_bus_preamble s (B:diagonal_bus) (r:((num->bool)#bool#num)#R) <=>
    !a. a < tr_tensor_diagonal_scale_header_len s /\
        tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND r) = SOME a
        ==> (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND r) <=>
             tr_tensor_diagonal_scale_header_bit s (FST r) a)`;;

let tr_tensor_diagonal_bus_slot = new_definition
 `tr_tensor_diagonal_bus_slot s (B:diagonal_bus) (d:R#num) i j <=>
    tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (FST d) =
    SOME (tr_tensor_diagonal_scale_cable s i j) /\
    SND d = 0`;;

let tr_tensor_diagonal_bus_fits = new_definition
 `tr_tensor_diagonal_bus_fits (B:diagonal_bus) (d:R#num) (d':R#num) <=>
    tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (FST d') (SND d') =
    tr_tensor_diagonal_swap (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))
                               (FST d) (SND d))`;;

let tr_tensor_diagonal_bus_internal = new_definition
 `tr_tensor_diagonal_bus_internal s (B:diagonal_bus) (d:R#num) (d':R#num) <=>
    ~(?i j. i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s /\
            tr_tensor_diagonal_bus_slot s B d i j) /\
    tr_tensor_diagonal_bus_fits B d d'`;;

let tr_tensor_diagonal_bus_bridge = new_definition
 `tr_tensor_diagonal_bus_bridge s (B:diagonal_bus) (d:R#num) (d':R#num) i <=>
    (?j. j < tr_tensor_diagonal_scale_n s /\ tr_tensor_diagonal_bus_slot s B d i j /\
         tr_tensor_diagonal_bus_slot s B d' i (tr_tensor_diagonal_scale_n s - 1 - j)) /\
    (tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (FST d) <=>
     tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (FST d')) /\
    tr_tensor_diagonal_bus_fits B d d`;;

let tr_tensor_diagonal_bus_forget = new_definition
 `tr_tensor_diagonal_bus_forget (d:(((num->bool)#bool#num)#R)#num) = (SND (FST d),SND d)`;;

let tr_tensor_diagonal_bus_linked = new_definition
 `tr_tensor_diagonal_bus_linked s (B:diagonal_bus)
      (d:(((num->bool)#bool#num)#R)#num) (d':(((num->bool)#bool#num)#R)#num) <=>
    (tr_tensor_diagonal_bus_internal s B (tr_tensor_diagonal_bus_forget d) (tr_tensor_diagonal_bus_forget d') /\
     FST (FST d') = FST (FST d)) \/
    (?i. i < tr_tensor_diagonal_scale_L s /\
         tr_tensor_diagonal_bus_bridge s B (tr_tensor_diagonal_bus_forget d) (tr_tensor_diagonal_bus_forget d') i /\
         FST (FST (FST d')) = tr_tensor_diagonal_scale_neighbor s (FST (FST (FST d))) i /\
         SND (SND (FST (FST d'))) = SND (SND (FST (FST d))))`;;

let tr_tensor_diagonal_bus_loom = new_definition
 `tr_tensor_diagonal_bus_loom s (B:diagonal_bus) =
    tr_tensor_diagonal_mk_loom (tr_tensor_diagonal_bus_record s B)
      (\e. tr_tensor_diagonal_bus_preamble s B (FST e) /\
           !u. u < 4 ==> tr_tensor_diagonal_bus_linked s B (FST e,u) (SND e u))
      (\r. tr_tensor_diagonal_bus_marked B (SND r))
      (\r. FST (FST r),FST (SND (FST r)))
      (tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B))
      (\r d. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND r) d +
             tr_tensor_diagonal_bus_bonus s B (\i. tr_tensor_diagonal_bus_offset B i d) r)
      (\r. tr_tensor_diagonal_bus_bonus s B tr_tensor_diagonal_scale_shift r +
           tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND r)
             (tr_tensor_diagonal_cost_gate_tau (tr_tensor_diagonal_bus_gate B)))
      (\r. tr_tensor_diagonal_kit_wt (tr_tensor_diagonal_bus_kit B) (SND r))`;;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_pid s)`,
  MESON_TAC[TR_TENSOR_DIAGONAL_DISK_CABLE_PID_HAS_SIZE; HAS_SIZE]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_CALL_FINITE = prove
 (`!s. FINITE (tr_tensor_diagonal_scale_call s)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_scale_call] THEN MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT];
    REWRITE_TAC[tr_tensor_diagonal_scale_wiring] THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE; tr_tensor_diagonal_scale_cables] THEN
    X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{u:num->bool | EXTENSIONAL {j:num | j < tr_tensor_diagonal_scale_n s} u} =
                  cartesian_product {j:num | j < tr_tensor_diagonal_scale_n s} (\j. (:bool))` SUBST1_TAC THENL
     [REWRITE_TAC[cartesian_product; IN_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT; FINITE_BOOL]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_INT_NSUM = prove
 (`!(s:A->bool) f. FINITE s ==> &(nsum s f):int = isum s (\x. &(f x))`,
  MATCH_ACCEPT_TAC REAL_OF_NUM_ISUM);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_ISUM_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> isum (tr_tensor_diagonal_sigma Ix Vs) f = isum Ix (\i. isum (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[isum; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_INT_ADD]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_NSUM_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> nsum (tr_tensor_diagonal_sigma Ix Vs) f = nsum Ix (\i. nsum (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[nsum; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_ADD]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_IPRODUCT_SIGMA = prove
 (`!(Ix:I->bool) (Vs:I->A->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i))
     ==> iproduct (tr_tensor_diagonal_sigma Ix Vs) f = iproduct Ix (\i. iproduct (Vs i) (\a. f (i,a)))`,
  SIMP_TAC[iproduct; MATCH_MP TR_TENSOR_DIAGONAL_GSOCK_ITERATE_SIGMA MONOIDAL_INT_MUL]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_SIGMA_FINITE = prove
 (`!(Ix:I->bool) (Vs:I->A->bool).
     FINITE Ix /\ (!i. i IN Ix ==> FINITE (Vs i)) ==> FINITE (tr_tensor_diagonal_sigma Ix Vs)`,
  SIMP_TAC[tr_tensor_diagonal_sigma; FINITE_PRODUCT_DEPENDENT]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_ADD = prove
 (`!(m:A->num) a b.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_misum m (\r. a r + b r) =
         tr_tensor_diagonal_misum m a + tr_tensor_diagonal_misum m b`,
  ASM_SIMP_TAC[tr_tensor_diagonal_misum; INT_ADD_LDISTRIB; ISUM_ADD]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_COND = prove
 (`!(m:A->num) Q a.
     FINITE (tr_tensor_diagonal_msupp m)
     ==> tr_tensor_diagonal_misum m (\q. if Q q then a else &0) =
         &(tr_tensor_diagonal_mcard (tr_tensor_diagonal_mfilter Q m)) * a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_mcard] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (tr_tensor_diagonal_mfilter Q (m:A->num)) =
                {x | x IN tr_tensor_diagonal_msupp m /\ Q x}` SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter; EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_INT_NSUM; FINITE_RESTRICT] THEN
  REWRITE_TAC[GSYM ISUM_RMUL; ISUM_RESTRICT_SET] THEN
  ASM_SMT_TAC[ISUM_EQ; tr_tensor_diagonal_mfilter]);;

let TR_TENSOR_DIAGONAL_BUS_LOOM = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_bus s B ==> tr_tensor_diagonal_loom s (tr_tensor_diagonal_bus_loom s B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit; tr_tensor_diagonal_knit] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_loom; tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_R;
    tr_tensor_diagonal_loom_D; tr_tensor_diagonal_loom_label; tr_tensor_diagonal_loom_weight;
    tr_tensor_diagonal_bus_record; FORALL_PAIR_THM; IN_CROSS; tr_tensor_diagonal_scale_header;
    FINITE_CROSS; FINITE_BOOL; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
    tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Deals.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_bus_deal = new_definition
 `tr_tensor_diagonal_bus_deal s (B:diagonal_bus) (x:(num->bool)->bool) =
    {(c,t) | c,t | c IN tr_tensor_diagonal_scale_call s /\
                   t IN cartesian_product (tr_tensor_diagonal_scale_pid s)
                          (\p. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))
                                 (tr_tensor_diagonal_scale_query s x c p))}`;;

let tr_tensor_diagonal_bus_records = new_definition
 `tr_tensor_diagonal_bus_records s (x:(num->bool)->bool)
      (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) =
    \r. nsum (tr_tensor_diagonal_scale_pid s)
          (\p. tr_tensor_diagonal_mmap (\q. tr_tensor_diagonal_scale_header_of x (FST t) p,q) (SND t p) r)`;;

let tr_tensor_diagonal_bus_cost = new_definition
 `tr_tensor_diagonal_bus_cost s (B:diagonal_bus)
      (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) =
    \d. isum (tr_tensor_diagonal_scale_pid s)
          (\p. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND t p) d)`;;

let tr_tensor_diagonal_bus_accepted = new_definition
 `tr_tensor_diagonal_bus_accepted s (B:diagonal_bus)
      (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) <=>
    tr_tensor_diagonal_cost_gate_accept (tr_tensor_diagonal_bus_gate B)
      (tr_tensor_diagonal_scale_shift (FST (FST t))) (tr_tensor_diagonal_bus_cost s B t)`;;

let tr_tensor_diagonal_bus_exponent = new_definition
 `tr_tensor_diagonal_bus_exponent s (B:diagonal_bus)
      (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) =
    tr_tensor_diagonal_cost_gate_exponent (tr_tensor_diagonal_bus_gate B)
      (tr_tensor_diagonal_scale_shift (FST (FST t))) (tr_tensor_diagonal_bus_cost s B t)`;;

let tr_tensor_diagonal_bus_bounded = new_definition
 `tr_tensor_diagonal_bus_bounded s (B:diagonal_bus) <=>
    !x t. t IN tr_tensor_diagonal_bus_deal s B x /\ tr_tensor_diagonal_bus_accepted s B t
          ==> nsum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_mcard (SND t p)) <=
              tr_tensor_diagonal_scale_loom_cap s /\
              --(&(tr_tensor_diagonal_scale_D s)) <= tr_tensor_diagonal_bus_exponent s B t /\
              tr_tensor_diagonal_bus_exponent s B t <= &0`;;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x <=>
     FST t IN tr_tensor_diagonal_scale_call s /\
     SND t IN cartesian_product (tr_tensor_diagonal_scale_pid s)
       (\p. tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))
              (tr_tensor_diagonal_scale_query s x (FST t) p))`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_bus_deal; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID = prove
 (`!s (B:diagonal_bus) x t p.
     t IN tr_tensor_diagonal_bus_deal s B x /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))
           (tr_tensor_diagonal_scale_query s x (FST t) p) (SND t p)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL; IN_CARTESIAN_PRODUCT;
    tr_tensor_diagonal_knit_cfg; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_TAB = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> ?Ix (f:(num->bool)->num->R).
           !p. p IN tr_tensor_diagonal_scale_pid s
               ==> FINITE (Ix p) /\
                   (!j. j IN Ix p ==> f p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))) /\
                   tr_tensor_diagonal_multiset_tab (Ix p) (f p) = SND t p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. ?Ix (g:num->R).
          p IN tr_tensor_diagonal_scale_pid s
          ==> FINITE Ix /\
              (!j. j IN Ix ==> g j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))) /\
              tr_tensor_diagonal_multiset_tab Ix g = SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID;
     tr_tensor_diagonal_knit_valid];
    REWRITE_TAC[SKOLEM_THM] THEN MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_TAB = prove
 (`!s x (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) Ix f.
     (!p. p IN tr_tensor_diagonal_scale_pid s
          ==> FINITE (Ix p) /\ tr_tensor_diagonal_multiset_tab (Ix p) (f p) = SND t p)
     ==> tr_tensor_diagonal_bus_records s x t =
         tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) Ix)
           (\ij. tr_tensor_diagonal_scale_header_of x (FST t) (FST ij),(f:(num->bool)->num->R) (FST ij) (SND ij))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
    tr_tensor_diagonal_bus_records; FUN_EQ_THM] THEN X_GEN_TAC `r:((num->bool)#bool#num)#R` THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> ?Ix (f:(num->bool)->num->R).
           (!p. p IN tr_tensor_diagonal_scale_pid s
                ==> FINITE (Ix p) /\
                    (!j. j IN Ix p ==> f p j IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))) /\
                    tr_tensor_diagonal_multiset_tab (Ix p) (f p) = SND t p) /\
           FINITE (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) Ix) /\
           tr_tensor_diagonal_bus_records s x t =
           tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) Ix)
             (\ij. tr_tensor_diagonal_scale_header_of x (FST t) (FST ij),f (FST ij) (SND ij))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_TAB; TR_TENSOR_DIAGONAL_PHASE_A_BUS_SIGMA_FINITE;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_TAB]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_RECORDS = prove
 (`!s (B:diagonal_bus) x t g.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_bus_records s x t) g =
         isum (tr_tensor_diagonal_scale_pid s)
           (\p. tr_tensor_diagonal_misum (SND t p) (\q. g (tr_tensor_diagonal_scale_header_of x (FST t) p,q)))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_ISUM_SIGMA; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
      ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MIPRODUCT_RECORDS = prove
 (`!s (B:diagonal_bus) x t g.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_miproduct (tr_tensor_diagonal_bus_records s x t) g =
         iproduct (tr_tensor_diagonal_scale_pid s)
           (\p. tr_tensor_diagonal_miproduct (SND t p) (\q. g (tr_tensor_diagonal_scale_header_of x (FST t) p,q)))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL; TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_IPRODUCT_SIGMA; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
    IPRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MCARD_RECORDS = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_bus_records s x t) =
         nsum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_mcard (SND t p))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL; TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB;
    CARD_EQ_NSUM; TR_TENSOR_DIAGONAL_PHASE_A_BUS_NSUM_SIGMA;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
    NSUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_CALL = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> FST t IN tr_tensor_diagonal_scale_call s /\
         FST (FST t) IN tr_tensor_diagonal_scale_pin s /\
         SND (FST t) IN tr_tensor_diagonal_scale_wiring s`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL; tr_tensor_diagonal_scale_call;
    IN_CROSS_FST_SND]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_MULTISET = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_bus_record s B) (tr_tensor_diagonal_bus_records s x t)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_CALL; TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA;
      tr_tensor_diagonal_bus_record; tr_tensor_diagonal_scale_header;
    tr_tensor_diagonal_scale_header_of; IN_CROSS]);;

let TR_TENSOR_DIAGONAL_BUS_RECORDS_ROWS = prove
 (`!s (B:diagonal_bus) x t p.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x /\ p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_mmap SND
           (tr_tensor_diagonal_mfilter (\r. FST (FST r) = p) (tr_tensor_diagonal_bus_records s x t)) =
         SND t p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ix:(num->bool)->num->bool` (X_CHOOSE_THEN `f:(num->bool)->num->R`
    STRIP_ASSUME_TAC) o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    FINITE_RESTRICT; tr_tensor_diagonal_scale_header_of] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num->bool`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`(Ix:(num->bool)->num->bool) p`;
                 `{i | i IN tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s) (Ix:(num->bool)->num->bool) /\
                       FST i = (p:num->bool)}`;
                 `\j:num. (p:num->bool),j`; `SND:(num->bool)#num->num`;
                 `\i:(num->bool)#num. (f:(num->bool)->num->R) (FST i) (SND i)`]
         TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ETA_AX]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_bus s B
     ==> tr_tensor_diagonal_knit (tr_tensor_diagonal_scale_arity s) (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B))`,
  SIMP_TAC[tr_tensor_diagonal_bus; tr_tensor_diagonal_kit]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_QUERY_EXT = prove
 (`!s x c p. EXTENSIONAL {i:num | i < tr_tensor_diagonal_scale_arity s} (tr_tensor_diagonal_scale_query s x c p)`,
  REWRITE_TAC[tr_tensor_diagonal_scale_query; tr_tensor_diagonal_scale_ask;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_ROOTS_NONEMPTY = prove
 (`!(L:(R,K,D)tr_tensor_diagonal_knit) m.
     tr_tensor_diagonal_knit_roots L m = 1 ==> ~(m = tr_tensor_diagonal_mempty)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_roots; tr_tensor_diagonal_mmap; tr_tensor_diagonal_mempty;
    EMPTY_GSPEC; NSUM_CLAUSES; ARITH_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_KNIT_VALID_UNIQUE = prove
 (`!b (L:(R,K,D)tr_tensor_diagonal_knit) x y m.
     tr_tensor_diagonal_knit b L /\ EXTENSIONAL {i:num | i < b} x /\ EXTENSIONAL {i:num | i < b} y /\
     tr_tensor_diagonal_knit_valid L x m /\ tr_tensor_diagonal_knit_valid L y m
     ==> x = y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID; tr_tensor_diagonal_knit_valid;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_ROOTS_NONEMPTY]);;

let TR_TENSOR_DIAGONAL_BUS_RECORDS_INJ = prove
 (`!s (B:diagonal_bus) x t t'.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x /\ t' IN tr_tensor_diagonal_bus_deal s B x /\
     tr_tensor_diagonal_bus_records s x t = tr_tensor_diagonal_bus_records s x t'
     ==> t = t'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN tr_tensor_diagonal_scale_pid s
                    ==> SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p =
                        SND (t':(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_BUS_RECORDS_ROWS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) =
                FST (t':(num#((num->bool)->num->num->bool))#((num->bool)->R->num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_QUERY_INJ THEN
    MAP_EVERY EXISTS_TAC [`s:tr_tensor_diagonal_scale`; `x:(num->bool)->bool`] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_CALL] THEN
    X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID) THEN
    MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `B:diagonal_bus`; `x:(num->bool)->bool`;
                  `t':(num#((num->bool)->num->num->bool))#((num->bool)->R->num)`; `p:num->bool`]
           TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SND (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p =
                  SND (t':(num#((num->bool)->num->num->bool))#((num->bool)->R->num)) p`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_A_BUS_KNIT_VALID_UNIQUE THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT; TR_TENSOR_DIAGONAL_PHASE_A_BUS_QUERY_EXT];
    ALL_TAC] THEN
  ASM_SMT_TAC[PAIR; PAIR_EQ; FUN_EQ_THM; TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL;
    IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_BUS_CARD_MARKED = prove
 (`!(B:diagonal_bus) m.
     tr_tensor_diagonal_mcard (tr_tensor_diagonal_mfilter (tr_tensor_diagonal_bus_marked B) m) =
     tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_mcard; tr_tensor_diagonal_knit_roots; tr_tensor_diagonal_mmap;
              tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_bus_marked] THEN
  MATCH_MP_TAC(MESON[NSUM_EQ] `!(s:A->bool) t f g. s = t /\ (!x. x IN t ==> f x = g x) ==> nsum s f = nsum t g`) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_MARKED_ONE = prove
 (`!(B:diagonal_bus) m (J:num->bool) (g:num->R).
     FINITE J /\ tr_tensor_diagonal_multiset_tab J g = m /\
     tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) m = 1
     ==> CARD {j | j IN J /\ tr_tensor_diagonal_bus_marked B (g j)} = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> MP_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(SYM(CONJUNCT1 th)))) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_BUS_CARD_MARKED; TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB; FINITE_RESTRICT]);;

let TR_TENSOR_DIAGONAL_BUS_MARKS = prove
 (`!s (B:diagonal_bus) x t (f:(num->bool)#bool#num->A).
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_mmap (\r. f (FST r))
           (tr_tensor_diagonal_mfilter (\r. tr_tensor_diagonal_bus_marked B (SND r)) (tr_tensor_diagonal_bus_records s x t)) =
         tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_scale_pid s)
           (\p. f (tr_tensor_diagonal_scale_header_of x (FST t) p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ix:(num->bool)->num->bool` (X_CHOOSE_THEN `g:(num->bool)->num->R`
    STRIP_ASSUME_TAC) o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_DEAL) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    FINITE_RESTRICT] THEN
  TRANS_TAC EQ_TRANS
   `tr_tensor_diagonal_multiset_tab
      (tr_tensor_diagonal_sigma (tr_tensor_diagonal_scale_pid s)
         (\p. {j | j IN (Ix:(num->bool)->num->bool) p /\
                   tr_tensor_diagonal_bus_marked (B:diagonal_bus) ((g:(num->bool)->num->R) p j)}))
      (\i:(num->bool)#num. (f:(num->bool)#bool#num->A)
          (tr_tensor_diagonal_scale_header_of x
             (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) (FST i)))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; TR_TENSOR_DIAGONAL_MAP_IN_SIGMA] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE; FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
  REWRITE_TAC[tr_tensor_diagonal_multiset_tab; IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `nsum (tr_tensor_diagonal_scale_pid s)
      (\p. if (f:(num->bool)#bool#num->A)
                (tr_tensor_diagonal_scale_header_of x
                   (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num))) p) = y
           then 1 else 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[EMPTY_GSPEC; CARD_CLAUSES;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_MARKED_ONE; TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID;
      tr_tensor_diagonal_knit_valid];
    ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE;
                 NSUM_RESTRICT_SET]]);;

let TR_TENSOR_DIAGONAL_BUS_SUM_COST = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> (\d. tr_tensor_diagonal_misum (tr_tensor_diagonal_bus_records s x t)
                (\r. tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit B)) (SND r) d)) =
         tr_tensor_diagonal_bus_cost s B t`,
  ASM_SIMP_TAC[tr_tensor_diagonal_bus_cost;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_RECORDS; tr_tensor_diagonal_knit_cost]);;

let TR_TENSOR_DIAGONAL_BUS_INPUTS = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_loom_inputs s (tr_tensor_diagonal_bus_loom s B) x (tr_tensor_diagonal_bus_records s x t)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_inputs; tr_tensor_diagonal_bus_loom;
    tr_tensor_diagonal_loom_label; tr_tensor_diagonal_loom_mark; TR_TENSOR_DIAGONAL_BUS_MARKS;
    tr_tensor_diagonal_scale_header_of]);;

let TR_TENSOR_DIAGONAL_BUS_SUM_BONUS = prove
 (`!s (B:diagonal_bus) x t f.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_bus_records s x t) (tr_tensor_diagonal_bus_bonus s B f) =
         f (FST (FST t))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_RECORDS] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_bonus; tr_tensor_diagonal_scale_header_of] THEN
  TRANS_TAC EQ_TRANS
   `isum (tr_tensor_diagonal_scale_pid s)
      (\p. if p = tr_tensor_diagonal_scale_origin s
           then (f:num->int) (FST (FST (t:(num#((num->bool)->num->num->bool))#((num->bool)->R->num)))) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `p = tr_tensor_diagonal_scale_origin s` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_DEAL_VALID; tr_tensor_diagonal_knit_valid;
       tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_COND;
         TR_TENSOR_DIAGONAL_BUS_CARD_MARKED];
      REWRITE_TAC[tr_tensor_diagonal_misum; INT_MUL_RZERO; ISUM_0]];
    REWRITE_TAC[ISUM_DELTA; TR_TENSOR_DIAGONAL_SCALE_ORIGIN_PID]]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_loom_R (tr_tensor_diagonal_bus_loom s B) = tr_tensor_diagonal_bus_record s B`,
  REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_R]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_D = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_loom_D (tr_tensor_diagonal_bus_loom s B) =
     tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)`,
  REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_D]);;

let TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_SUPP = prove
 (`!s (B:diagonal_bus) x t.
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_bus_records s x t))`,
  MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_MULTISET; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_BUS_SUM_EXP = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_bus_records s x t)
           (tr_tensor_diagonal_loom_exp (tr_tensor_diagonal_bus_loom s B)) =
         tr_tensor_diagonal_bus_exponent s B t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_exp] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_ADD; TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_SUPP;
    TR_TENSOR_DIAGONAL_BUS_SUM_BONUS; tr_tensor_diagonal_bus_exponent;
    tr_tensor_diagonal_cost_gate_exponent; TR_TENSOR_DIAGONAL_BUS_SUM_COST]);;

let TR_TENSOR_DIAGONAL_BUS_ACCEPTED_IFF = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> (tr_tensor_diagonal_bus_accepted s B t <=>
          !d. d IN tr_tensor_diagonal_cost_gate_D (tr_tensor_diagonal_bus_gate B)
              ==> tr_tensor_diagonal_misum (tr_tensor_diagonal_bus_records s x t)
                    (\r. tr_tensor_diagonal_loom_charge (tr_tensor_diagonal_bus_loom s B) r d) <= &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_accepted; tr_tensor_diagonal_cost_gate_accept; tr_tensor_diagonal_bus_loom;
              tr_tensor_diagonal_loom_charge] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_MISUM_ADD; TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_SUPP;
    TR_TENSOR_DIAGONAL_BUS_SUM_BONUS; TR_TENSOR_DIAGONAL_BUS_SUM_COST;
    tr_tensor_diagonal_bus_offset]);;

let TR_TENSOR_DIAGONAL_BUS_CHECKS_IFF = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_bounded s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> (tr_tensor_diagonal_loom_checks s (tr_tensor_diagonal_bus_loom s B) x (tr_tensor_diagonal_bus_records s x t) <=>
          tr_tensor_diagonal_bus_accepted s B t)`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_checks; TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_D; TR_TENSOR_DIAGONAL_BUS_ACCEPTED_IFF;
    TR_TENSOR_DIAGONAL_BUS_SUM_EXP; TR_TENSOR_DIAGONAL_BUS_INPUTS;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_RECORDS_MULTISET; TR_TENSOR_DIAGONAL_PHASE_A_BUS_MCARD_RECORDS;
    tr_tensor_diagonal_bus_bounded]);;

(* ------------------------------------------------------------------------- *)
(* Correctness condition, regularity and the loom value.                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_bus_correct = new_definition
 `tr_tensor_diagonal_bus_correct s (B:diagonal_bus) <=>
    (!x t. t IN tr_tensor_diagonal_bus_deal s B x
           ==> ?(V:num->bool) (f:num->((num->bool)#bool#num)#R) G.
                 FINITE V /\ tr_tensor_diagonal_map V G /\
                 (!v. v IN V ==> f v IN tr_tensor_diagonal_bus_record s B) /\
                 tr_tensor_diagonal_multiset_tab V f = tr_tensor_diagonal_bus_records s x t /\
                 tr_tensor_diagonal_loom_neat s (tr_tensor_diagonal_bus_loom s B) V G f) /\
    (!x m. tr_tensor_diagonal_loom_valid s (tr_tensor_diagonal_bus_loom s B) x m
           ==> ?t. t IN tr_tensor_diagonal_bus_deal s B x /\ tr_tensor_diagonal_bus_records s x t = m)`;;

let TR_TENSOR_DIAGONAL_BUS_REGULAR = prove
 (`!s (B:diagonal_bus).
     tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_correct s B
     ==> tr_tensor_diagonal_loom_regular s (tr_tensor_diagonal_bus_loom s B)`,
  ASM_SMT_TAC[tr_tensor_diagonal_bus_correct; tr_tensor_diagonal_loom_regular;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R]);;

let TR_TENSOR_DIAGONAL_BUS_VALID_IFF = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_bounded s B /\ tr_tensor_diagonal_bus_correct s B /\
     t IN tr_tensor_diagonal_bus_deal s B x
     ==> (tr_tensor_diagonal_loom_valid s (tr_tensor_diagonal_bus_loom s B) x (tr_tensor_diagonal_bus_records s x t) <=>
          tr_tensor_diagonal_bus_accepted s B t)`,
  ASM_SMT_TAC[tr_tensor_diagonal_loom_valid; TR_TENSOR_DIAGONAL_BUS_CHECKS_IFF;
    tr_tensor_diagonal_loom_weavable; TR_TENSOR_DIAGONAL_PHASE_A_BUS_LOOM_R;
      tr_tensor_diagonal_bus_correct;
    tr_tensor_diagonal_loom_neat]);;

let TR_TENSOR_DIAGONAL_BUS_RECORDS_TERM = prove
 (`!s (B:diagonal_bus) x t.
     tr_tensor_diagonal_bus s B /\ t IN tr_tensor_diagonal_bus_deal s B x
     ==> tr_tensor_diagonal_loom_term (tr_tensor_diagonal_bus_loom s B) (tr_tensor_diagonal_bus_records s x t) =
         &2 zpow tr_tensor_diagonal_bus_exponent s B t *
         real_of_int (iproduct (tr_tensor_diagonal_scale_pid s)
                        (\p. tr_tensor_diagonal_kit_weight (tr_tensor_diagonal_bus_kit B) (SND t p)))`,
  ASM_SIMP_TAC[tr_tensor_diagonal_loom_term; TR_TENSOR_DIAGONAL_BUS_SUM_EXP;
    tr_tensor_diagonal_bus_loom; tr_tensor_diagonal_loom_weight;
    TR_TENSOR_DIAGONAL_PHASE_A_BUS_MIPRODUCT_RECORDS; tr_tensor_diagonal_kit_weight; ETA_AX]);;

let TR_TENSOR_DIAGONAL_BUS_LOOM_VAL = prove
 (`!s (B:diagonal_bus) x.
     tr_tensor_diagonal_bus s B /\ tr_tensor_diagonal_bus_bounded s B /\ tr_tensor_diagonal_bus_correct s B
     ==> tr_tensor_diagonal_loom_val s (tr_tensor_diagonal_bus_loom s B) x =
         sum (tr_tensor_diagonal_scale_call s)
           (\c. tr_tensor_diagonal_bundle_value (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_bus_kit B)
                  (tr_tensor_diagonal_bus_gate B) (tr_tensor_diagonal_scale_query s x c)
                  (tr_tensor_diagonal_scale_shift (FST c)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_loom_val] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_loom_config s (tr_tensor_diagonal_bus_loom s B) x =
                IMAGE (tr_tensor_diagonal_bus_records s x)
                  {t | t IN tr_tensor_diagonal_bus_deal s (B:diagonal_bus) x /\
                       tr_tensor_diagonal_bus_accepted s B t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; tr_tensor_diagonal_loom_config; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_bus_correct; TR_TENSOR_DIAGONAL_BUS_VALID_IFF];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[TR_TENSOR_DIAGONAL_BUS_RECORDS_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUM_RESTRICT_SET; o_THM] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `sum (tr_tensor_diagonal_scale_call s)
      (\c. sum (cartesian_product (tr_tensor_diagonal_scale_pid s)
                  (\p. tr_tensor_diagonal_knit_cfg
                         (tr_tensor_diagonal_kit_knit (tr_tensor_diagonal_bus_kit (B:diagonal_bus)))
                         (tr_tensor_diagonal_scale_query s x c p)))
             (\u. if tr_tensor_diagonal_bus_accepted s B (c,u)
                  then tr_tensor_diagonal_loom_term (tr_tensor_diagonal_bus_loom s B)
                         (tr_tensor_diagonal_bus_records s x (c,u))
                  else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[tr_tensor_diagonal_bundle_value;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_IN_DEAL; TR_TENSOR_DIAGONAL_BUS_RECORDS_TERM;
      tr_tensor_diagonal_bus_accepted; tr_tensor_diagonal_bus_exponent; tr_tensor_diagonal_bus_cost;
      tr_tensor_diagonal_bundle_cost];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_A_BUS_CALL_FINITE; FINITE_CARTESIAN_PRODUCT_FINITE;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_PID_FINITE; TR_TENSOR_DIAGONAL_KNIT_CFG_FINITE;
      TR_TENSOR_DIAGONAL_PHASE_A_BUS_BUS_KNIT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_bus_deal] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]);;
