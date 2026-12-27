(* ========================================================================= *)
(* The activation inequality (section 12.2 of the abc paper). Two            *)
(* evaluations of the ideal output cost are compared: the lower one is the   *)
(* cold price of the matching tensor abc_cost_focus (partial direct sum      *)
(* bonus) plus a packet wire; the upper one prices first the actual output   *)
(* over the residue field, then the corrections of its errors, grouped as in *)
(* section 12.2 (2(m+1) groups, not m^2 terms). Recovery connects the two.   *)
(*                                                                           *)
(*   ABC_COST_ACTIVATION                  the activation inequality          *)
(*                                                                           *)
(* Encoding (as ABC/abc_cost_focus_spec.ml).                                 *)
(* - ABC_COST_ACTIVATION is stated for all types A (the number fields) and   *)
(*   B (the residue fields); no constant names the statement.                *)
(* - The total error of the test and the upper price of the matching tensor  *)
(*   with its wire are the internal lemmas ABC_COST_FOCUS_RESULT_ERROR and   *)
(*   ABC_COST_FOCUS_RESULT_UPPER (over any ring f with an upper price; the   *)
(*   logarithm of n + 1 is log(&n + &1)). Other internal lemmas (prefix      *)
(*   ABC_COST_FOCUS_RESULT_): _CHEAP_CONGR (congruence plus monotonicity of  *)
(*   an upper price), _SCENE_FMT, carrier facts (_FLAW_CARRIER,              *)
(*   _ACTUAL_CARRIER, _FOCUS_CARRIER, _TMUL_FOCUS_CARRIER, _WIRE_CARRIER,    *)
(*   _TMUL_CARRIER), _LOG_CARD, _LOG_NUM, _SUB_SUB, and the integrality      *)
(*   transfers _OI_SUBSET, _MARKED_OI, _FOCUS_OI (marked and focus tensors   *)
(*   of integral tensors are integral and the same over ring_of_integers k   *)
(*   and over k).                                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 28 phrases of this file are kept.   *)

type_invention_error := false;;
needs "ABC/abc_cost_focus_spec.ml";;
needs "ABC/abc_cost_focus_play.ml";;
needs "ABC/abc_cost_focus_lower.ml";;
needs "ABC/abc_cost_upper_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: congruence, formats, carriers, logs.                     *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FOCUS_RESULT_CHEAP_CONGR = prove
 (`!(k:A ring) cheap L TT TT' b c.
        cheap L TT b
        ==> abc_cost_upper_price k cheap /\
            (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
            (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x) /\ b <= c
            ==> cheap L TT' c`,
  MATCH_ACCEPT_TAC ABC_COST_RESTORE_RESULT_CHEAP_CONGR);;

let ABC_COST_FOCUS_RESULT_IXPROD_RULE =
  let rec rule th =
    try let th1 = MATCH_MP TR_BASIC_IXPROD_FST_SND th in
        let ths = CONJUNCTS th1 in
        th :: (rule (el 0 ths) @ rule (el 1 ths))
    with Failure _ -> [th] in
  rule;;

let ABC_COST_FOCUS_RESULT_WIRE_CARRIER = prove
 (`!(r:A ring) z. tr_tensor_wire r z IN ring_carrier r`,
  ASM_SMT_TAC[tr_tensor_wire; RING_0; RING_1]);;

let ABC_COST_FOCUS_RESULT_TMUL_CARRIER = prove
 (`!(r:A ring) (L:(S)layout) M TT U.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier r)
        ==> !z. z IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                ==> tr_tensor_tmul r TT U z IN ring_carrier r`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_tmul; RING_MUL;
    TR_BASIC_IXPROD_FST_SND]);;

let ABC_COST_FOCUS_RESULT_SCENE_FMT = prove
 (`!(L:(S)layout) sm sa st n (B:idx->bool).
        FINITE B
        ==> tr_tensor_layout_fmt (abc_cost_focus_scene L sm sa st n B) =
            abc_cost_focus_output n (tr_tensor_layout_fmt L) B`,
  SIMP_TAC[abc_cost_focus_scene; abc_cost_focus_output;
           TR_TENSOR_LAYOUT_REL_PROD; ABC_COST_FOCAL_FMT;
           TR_TENSOR_LAYOUT_REL_WIRE]);;

let ABC_COST_FOCUS_RESULT_FLAW_CARRIER = prove
 (`!(f:A ring) n U C test (X:idx->bool) (B:idx->bool) j hit y.
        (!x. x IN X ==> U x IN ring_carrier f /\ C x IN ring_carrier f) /\
        (!w. w IN ixprod X (ixprod B B)
             ==> test U w IN ring_carrier f /\ test C w IN ring_carrier f) /\
        j < n + 1 /\ y IN abc_cost_focus_output n X B
        ==> abc_cost_focus_flaw f n U C test (j,hit) y IN ring_carrier f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_focus_output; abc_cost_focus_idx] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MAP_EVERY ASSUME_TAC o ABC_COST_FOCUS_RESULT_IXPROD_RULE)))) THEN
  SUBGOAL_THEN
   `ixpair (ixapp {i | i < n + 1} (ixsnd(ixfst(ixfst y))) j) (ixsnd y) IN
    ixprod X (ixprod B B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
    ALL_TAC] THEN
  BOOL_CASES_TAC `hit:bool` THEN
  REWRITE_TAC[abc_cost_focus_flaw; abc_cost_focus_term] THEN
  ASM_SMT_TAC[RING_0; RING_MUL; abc_cost_focus_rest; RING_PRODUCT; RING_SUB;
    TR_TENSOR_TMUL_APPLY; ABC_COST_FOCUS_RESULT_WIRE_CARRIER;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

let ABC_COST_FOCUS_RESULT_LOG_CARD = prove
 (`!n. lib_rlog(&(CARD ({j:num | j < n + 1} CROSS (:bool)))) =
       log(&n + &1) + log(&2)`,
  GEN_TAC THEN
  SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; FINITE_BOOL; CARD_NUMSEG_LT;
           CARD_BOOL] THEN
  ASM_SMT_TAC[lib_rlog; LOG_MUL]);;

let ABC_COST_FOCUS_RESULT_LOG_NUM = prove
 (`!n. lib_rlog(&(n + 1)) = log(&n + &1)`,
  ASM_SMT_TAC[lib_rlog]);;

let ABC_COST_FOCUS_RESULT_ACTUAL_CARRIER = prove
 (`!(f:A ring) n U C V H fa gt y.
        abc_cost_focus_actual f n U C (abc_cost_act f V H fa gt) y IN
        ring_carrier f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_focus_actual] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN MATCH_MP_TAC RING_MUL THEN
  REWRITE_TAC[abc_cost_act; abc_cost_focus_rest; RING_SUM; RING_PRODUCT]);;

let ABC_COST_FOCUS_RESULT_FOCUS_CARRIER = prove
 (`!(f:A ring) m U C y. abc_cost_focus f m U C y IN ring_carrier f`,
  ASM_SMT_TAC[abc_cost_focus; abc_cost_marked_tensor; RING_0; RING_PRODUCT]);;

let ABC_COST_FOCUS_RESULT_TMUL_FOCUS_CARRIER = prove
 (`!(f:A ring) m U C y.
        tr_tensor_tmul f (abc_cost_focus f m U C) (tr_tensor_wire f) y IN
        ring_carrier f`,
  ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; ABC_COST_FOCUS_RESULT_FOCUS_CARRIER;
    ABC_COST_FOCUS_RESULT_WIRE_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: the total error of the test.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FOCUS_RESULT_E_CARRIER_TAC =
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `w IN ixprod (tr_tensor_layout_fmt (L:(real^2)layout)) (ixprod B B)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY] THEN
  MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[ABC_COST_FOCUS_RESULT_WIRE_CARRIER] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN ASM_SIMP_TAC[];;

let ABC_COST_FOCUS_RESULT_ERROR = prove
 (`!(f:A ring) cheap (L:(real^2)layout) sm sa st n (B:idx->bool) U C test
    s u fee err.
        abc_cost_upper_price f cheap /\ ~(n = 0) /\ FINITE B /\
        FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp (abc_cost_focus_scene L sm sa st n B) SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier f /\ C x IN ring_carrier f) /\
        (!w. w IN ixprod (tr_tensor_layout_fmt L) (ixprod B B)
             ==> test U w IN ring_carrier f /\ test C w IN ring_carrier f) /\
        cheap L U u /\ &0 <= fee /\
        cheap (abc_cost_wave L sm n) (abc_cost_marked_tensor f n U C)
              (&n * u + fee) /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
              (test U) err /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
              (\w. ring_sub f (test C w)
                     (tr_tensor_tmul f C (tr_tensor_wire f) w)) err
        ==> cheap (abc_cost_focus_scene L sm sa st n B)
              (\y. ring_sub f (abc_cost_focus_actual f n U C test y)
                     (tr_tensor_tmul f (abc_cost_focus f (n + 1) U C)
                        (tr_tensor_wire f) y))
              ((&n * u + fee) +
               (err + tr_tensor_flat_width s * (log(&n + &1) + log(&2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (L:(real^2)layout)
                  (tr_tensor_layout_wire sa st B))
        ==> w IN ixprod (tr_tensor_layout_fmt L) (ixprod B B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_WIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN {j | j < n + 1} CROSS (:bool)
        ==> cheap (abc_cost_focus_scene (L:(real^2)layout) sm sa st n B)
              (abc_cost_focus_flaw (f:A ring) n U C test p)
              (err + (&n * u + fee))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `hit:bool`] THEN DISCH_TAC THEN
    BOOL_CASES_TAC `hit:bool` THENL
     [MP_TAC(SPEC_ALL(ISPECL [`f:A ring`; `L:(real^2)layout`]
        ABC_COST_FOCUS_RES_HIT));
      MP_TAC(SPEC_ALL(ISPECL [`f:A ring`; `L:(real^2)layout`]
        ABC_COST_FOCUS_RES_MISS))] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
      `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
      ABC_COST_UPPER_PRICE_RES_PRIME)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_COST_FOCUS_RESULT_TMUL_CARRIER THEN CONJ_TAC THENL
       [ABC_COST_FOCUS_RESULT_E_CARRIER_TAC;
        REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT]];
      MATCH_MP_TAC ABC_COST_UPPER_PRICE_TMUL_PRIME THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ABC_COST_FOCUS_RESULT_E_CARRIER_TAC;
        REWRITE_TAC[TR_TENSOR_TPOW_APPLY; RING_PRODUCT];
        MATCH_MP_TAC ABC_COST_UPPER_PRICE_MONO_PRIME THEN
        MAP_EVERY EXISTS_TAC [`f:A ring`; `&n * u`] THEN
        ASM_SMT_TAC[ABC_COST_UPPER_PRICE_CHEAP_TPOW]];
      MATCH_MP_TAC ABC_COST_FOCUS_RESULT_TMUL_CARRIER THEN
      ASM_SMT_TAC[abc_cost_marked_tensor; RING_PRODUCT];
      ASM_SMT_TAC[ABC_COST_UPPER_PRICE_TMUL_PRIME; abc_cost_marked_tensor;
        RING_PRODUCT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                 `{j:num | j < n + 1} CROSS (:bool)`; `s:real^2->bool`;
                 `abc_cost_focus_scene (L:(real^2)layout) sm sa st n B`;
                 `abc_cost_focus_flaw (f:A ring) n U C test`;
                 `err + (&n * u + fee)`] ABC_COST_UPPER_PRICE_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FINITE_BOOL; FORALL_PAIR_THM;
      IN_CROSS; IN_ELIM_THM; IN_UNIV; ABC_COST_FOCUS_RESULT_SCENE_FMT] THEN
    ASM_SMT_TAC[ABC_COST_FOCUS_RESULT_FLAW_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_COST_FOCUS_RESULT_CHEAP_CONGR) THEN
  ASM_SMT_TAC[RING_SUM; ABC_COST_FOCUS_RESULT_LOG_CARD; ABC_COST_FOCUS_SUM_FLAW;
    ABC_COST_FOCUS_RESULT_SCENE_FMT]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: upper price of abc_cost_focus with its wire.              *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FOCUS_RESULT_SUB_SUB = prove
 (`!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r x (ring_sub r x y) = y`,
  RING_TAC);;

let ABC_COST_FOCUS_RESULT_UPPER = prove
 (`!(f:A ring) cheap (L:(real^2)layout) sm sa st n (B:idx->bool) (V:idx->bool)
    (H:idx->bool) U C s u fee err.
        abc_cost_upper_price f cheap /\ ~(n = 0) /\
        FINITE B /\ FINITE V /\ FINITE H /\
        FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp (abc_cost_focus_scene L sm sa st n B) SUBSET s /\
        (?D. L = tr_tensor_layout_prod D (tr_tensor_layout_atom st H)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier f /\ C x IN ring_carrier f) /\
        cheap L U u /\ &0 <= fee /\
        cheap (abc_cost_wave L sm n) (abc_cost_marked_tensor f n U C)
              (&n * u + fee) /\
        cheap (abc_cost_wave L sm (n + 1))
              (abc_cost_marked_tensor f (n + 1) U C) (&(n + 1) * u + fee) /\
        abc_cost_has_test f cheap sa st B V H L U C err
        ==> cheap (abc_cost_focus_scene L sm sa st n B)
              (tr_tensor_tmul f (abc_cost_focus f (n + 1) U C)
                 (tr_tensor_wire f))
              ((&n * u + fee) +
               max (u + dist(sa,st) * log(&n + &1) +
                    dist(sa,st) * lib_rlog(&(CARD V)))
                   (err + tr_tensor_flat_width s * (log(&n + &1) + log(&2))) +
               tr_tensor_flat_width s * log(&2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_has_test] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `fa:idx->idx->idx->A`
   (X_CHOOSE_THEN `gt:idx->idx->idx->idx->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(cheap:(real^2)layout->(idx->A)->real->bool)
      (abc_cost_focus_scene (L:(real^2)layout) sm sa st n B)
      (abc_cost_focus_actual (f:A ring) n U C (abc_cost_act f V H fa gt))
      (((&(n + 1) * u + fee) +
        dist(sa,st) * lib_rlog(&(CARD (ixnums (n + 1))))) +
       dist(sa,st) * lib_rlog(&(CARD (V:idx->bool))))`
  (LABEL_TAC "act") THENL
   [MATCH_MP_TAC ABC_COST_UPPER_PRICE_RES_PRIME THEN EXISTS_TAC `f:A ring` THEN
    EXISTS_TAC `abc_cost_focus_scene (L:(real^2)layout) sm sa st n V` THEN
    EXISTS_TAC
     `tr_tensor_tmul (f:A ring)
        (tr_tensor_tmul f (abc_cost_marked_tensor f (n + 1) U C)
           (tr_tensor_wire f))
        (tr_tensor_wire f)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[abc_cost_focus_scene; abc_cost_focal] THEN
      REPEAT(MATCH_MP_TAC ABC_COST_FOCUS_RESULT_TMUL_CARRIER THEN CONJ_TAC) THEN
      REWRITE_TAC[ABC_COST_FOCUS_RESULT_WIRE_CARRIER; abc_cost_marked_tensor;
                  RING_PRODUCT];
      REWRITE_TAC[abc_cost_focus_scene; abc_cost_focal] THEN
      MATCH_MP_TAC ABC_COST_UPPER_PRICE_TMUL_PRIME THEN
      ASM_SIMP_TAC[ABC_COST_UPPER_PRICE_WIRE;
                   ABC_COST_FOCUS_RESULT_WIRE_CARRIER] THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC ABC_COST_FOCUS_RESULT_TMUL_CARRIER THEN
               CONJ_TAC) THEN
        REWRITE_TAC[ABC_COST_FOCUS_RESULT_WIRE_CARRIER; abc_cost_marked_tensor;
                    RING_PRODUCT];
        ASM_SMT_TAC[ABC_COST_UPPER_PRICE_TMUL_PRIME; ABC_COST_UPPER_PRICE_WIRE;
          ABC_COST_FOCUS_RESULT_WIRE_CARRIER; TR_BASIC_FINITE_IXNUMS;
          abc_cost_marked_tensor; RING_PRODUCT]];
      MATCH_MP_TAC ABC_COST_FOCUS_RES_ACTUAL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(INST [`abc_cost_act (f:A ring) V H fa gt`,`test:(idx->A)->idx->A`]
   (SPEC_ALL ABC_COST_FOCUS_RESULT_ERROR)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[abc_cost_act; RING_SUM];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "act" (fun act ->
    MP_TAC(SPECL [`f:A ring`; `s:real^2->bool`] (MATCH_MP (MATCH_MP
     (ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ e ==> f <=> c ==> d ==> a /\ b /\ e ==> f`]
      ABC_COST_UPPER_PRICE_CHEAP_SUB) act) th)))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_COST_FOCUS_RESULT_ACTUAL_CARRIER; RING_SUB;
     ABC_COST_FOCUS_RESULT_TMUL_FOCUS_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_COST_FOCUS_RESULT_CHEAP_CONGR) THEN
  ASM_SMT_TAC[ABC_COST_FOCUS_RESULT_ACTUAL_CARRIER;
    ABC_COST_FOCUS_RESULT_TMUL_FOCUS_CARRIER; ABC_COST_FOCUS_RESULT_SUB_SUB;
    TR_BASIC_CARD_IXNUMS; ABC_COST_FOCUS_RESULT_LOG_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: integrality over the ring of integers.                   *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FOCUS_RESULT_OI_SUBSET = prove
 (`!(k:A ring) x. x IN ring_carrier (ring_of_integers k)
                  ==> x IN ring_carrier k`,
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBRING; subring_of]);;

let ABC_COST_FOCUS_RESULT_MARKED_OI = prove
 (`!(k:A ring) m U C (X:idx->bool) z.
        (!x. x IN X
             ==> U x IN ring_carrier (ring_of_integers k) /\
                 C x IN ring_carrier (ring_of_integers k)) /\
        z IN ixprod (ixnums m) (ixpow X m)
        ==> abc_cost_marked_tensor (ring_of_integers k) m U C z =
            abc_cost_marked_tensor k m U C z /\
            abc_cost_marked_tensor k m U C z IN
            ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN {j | j < m}
        ==> (if Ixn j = ixfst z then (C:idx->A) else U)
              (ixapp {i | i < m} (ixsnd z) j) IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[abc_cost_marked_tensor; RING_PRODUCT_RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[GSYM RING_PRODUCT_RING_OF_INTEGERS; RING_PRODUCT]);;

let ABC_COST_FOCUS_RESULT_FOCUS_OI = prove
 (`!(k:A ring) m U C (X:idx->bool) y.
        (!x. x IN X
             ==> U x IN ring_carrier (ring_of_integers k) /\
                 C x IN ring_carrier (ring_of_integers k)) /\
        y IN abc_cost_focus_idx m X
        ==> abc_cost_focus (ring_of_integers k) m U C y =
            abc_cost_focus k m U C y /\
            abc_cost_focus k m U C y IN ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_focus_idx] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_cost_focus] THEN ASM_SMT_TAC[ABC_COST_FOCUS_RESULT_MARKED_OI;
    TR_BASIC_IXPROD_FST_SND; RING_OF_INTEGERS; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The activation inequality.                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_ACTIVATION = prove
 (`!(k:A ring) (f:B ring) (H:idx->bool) (Bp:idx->bool) (V:idx->bool)
     (sa:real^2) (sm:real^2) (st:real^2) (s:real^2->bool) (m:num)
     (L:(real^2)layout) (U:idx->A) (C:idx->A)
     (P:plane_price)
     (cheap:(real^2)layout->(idx->B)->real->bool) (red:A->B)
     (u:real) (c:real) (fee:real) (err:real) (wb:real) (sb:num).
        field k /\ number_field k /\ field f /\
        FINITE H /\ FINITE Bp /\ ~(Bp = {}) /\ FINITE V /\
        rh_cold_price k P /\ abc_cost_upper_price f cheap /\
        ring_homomorphism (ring_of_integers k,f) red /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier (ring_of_integers k) /\
                 C x IN ring_carrier (ring_of_integers k)) /\
        FINITE s /\
        2 <= m /\ sa IN s /\ sm IN s /\ st IN s /\
        abc_cost_bonus (:A) s {sa, sm, st} /\
        (?D. L = tr_tensor_layout_prod D (tr_tensor_layout_atom st H)) /\
        tr_tensor_layout_supp L SUBSET s /\
        P L U = SOME u /\
        rh_bot_le (SOME c) (P L C) /\
        &0 <= fee /\
        (!i. 1 <= i /\ i <= m
             ==> rh_bot_le (P (abc_cost_wave L sm i)
                              (abc_cost_marked_tensor k i U C))
                           (SOME(&i * u + fee))) /\
        abc_cost_upper_price_recovers f cheap wb sb k P red
          (abc_cost_focal L sm sa st m) (abc_cost_focus k m U C) /\
        tr_tensor_flat_width s <= wb /\
        CARD (abc_cost_focus_idx m (tr_tensor_layout_fmt L)) *
        CARD Bp EXP 2 <= sb /\
        abc_cost_has_test f cheap sa st Bp V H L (\x. red (U x))
          (\x. red (C x)) err
        ==> c + tr_tensor_flat_width {sa, sm, st} * log(&m) +
            dist(sa,st) * log(&(CARD Bp)) <=
            fee +
            max (u + dist(sa,st) * log(&m) +
                 dist(sa,st) * lib_rlog(&(CARD V)))
                (err + tr_tensor_flat_width s * (log(&m) + log(&2))) +
            &2 * tr_tensor_flat_width s * log(&2) + &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?n. m = n + 1 /\ ~(n = 0)`
   (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
   [EXISTS_TAC `m - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s:real^2->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (abc_cost_focal (L:(real^2)layout) sm sa st (n + 1))
    SUBSET s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_COST_FOCAL_SUPP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp
      (abc_cost_focus_scene (L:(real^2)layout) sm sa st n Bp) SUBSET s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_cost_focus_scene; SUBSET_TRANS; TR_TENSOR_LAYOUT_SUPP_PROD;
      UNION_SUBSET; ABC_COST_FOCUS_IDX_WIRE_SUPP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (U:idx->A) x IN ring_carrier k /\ (C:idx->A) x IN ring_carrier k /\
            (red:A->B) (U x) IN ring_carrier f /\ red (C x) IN ring_carrier f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_FOCUS_RESULT_OI_SUBSET; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n + 1
        ==> (cheap:(real^2)layout->(idx->B)->real->bool)
              (abc_cost_wave (L:(real^2)layout) sm i)
              (abc_cost_marked_tensor (f:B ring) i (\x. (red:A->B) (U x))
                 (\x. red (C x)))
              (&i * u + fee)`
  (LABEL_TAC "wave") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`abc_cost_wave (L:(real^2)layout) sm i`;
      `abc_cost_marked_tensor (k:A ring) i U C`; `&i * u + fee`] o
     MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
       ABC_COST_UPPER_PRICE_RECOVERS_REDUCE)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_COST_WAVE_FMT; ABC_COST_FOCUS_RESULT_MARKED_OI];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABC_COST_FOCUS_RESULT_CHEAP_CONGR) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `f:B ring` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; ABC_COST_WAVE_FMT] THEN
    CONJ_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `i:num`; `U:idx->A`; `C:idx->A`;
                   `tr_tensor_layout_fmt (L:(real^2)layout)`; `y:idx`]
      ABC_COST_FOCUS_RESULT_MARKED_OI) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ABC_COST_MARKED_TENSOR_MAP THEN
      EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cheap:(real^2)layout->(idx->B)->real->bool) L (\x. (red:A->B) (U x)) u`
  ASSUME_TAC THENL
   [TR_ASM_MATCH_MP_TAC ABC_COST_UPPER_PRICE_RECOVERS_REDUCE THEN
    ASM_SIMP_TAC[RH_BOT_LE_REFL];
    ALL_TAC] THEN
  USE_THEN "wave" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  USE_THEN "wave" (MP_TAC o SPEC `n + 1`) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(INST
   [`Bp:idx->bool`,`B:idx->bool`; `\x:idx. (red:A->B) ((U:idx->A) x)`,`U:idx->B`;
    `\x:idx. (red:A->B) ((C:idx->A) x)`,`C:idx->B`]
   (INST_TYPE [`:B`,`:A`] (SPEC_ALL ABC_COST_FOCUS_RESULT_UPPER))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL
      [`f:B ring`;
       `tr_tensor_tmul (f:B ring)
          (\x. (red:A->B) (abc_cost_focus (k:A ring) (n + 1) U C x))
          (tr_tensor_wire f)`;
       rand(concl th)]
      (MATCH_MP ABC_COST_FOCUS_RESULT_CHEAP_CONGR th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL; ABC_COST_FOCUS_RESULT_TMUL_FOCUS_CARRIER;
      ABC_COST_FOCUS_RESULT_SCENE_FMT; abc_cost_focus_output;
      TR_TENSOR_TMUL_APPLY] THEN
    X_GEN_TAC `y:idx` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n + 1`; `U:idx->A`; `C:idx->A`;
                   `tr_tensor_layout_fmt (L:(real^2)layout)`; `ixfst y`]
      ABC_COST_FOCUS_RESULT_FOCUS_OI) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_COST_FOCUS_MAP THEN
    EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(MP_TAC o SPECL
     [`Bp:idx->bool`; `sa:real^2`; `st:real^2`; rand(concl th);
      `s:real^2->bool`] o
     MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
       ABC_COST_UPPER_PRICE_RECOVERS_RECOVER)) THEN
    ASSUME_TAC(REWRITE_RULE[abc_cost_focus_scene] th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABC_COST_FOCAL_FMT]; DISCH_TAC] THEN
  MP_TAC(INST [`rh_triv_av (k:A ring)`,`v:A->real`]
   (SPEC_ALL ABC_COST_FOCUS_LOWER)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RH_COLD_PRICE_PRICE]; DISCH_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(P:plane_price)
              (abc_cost_focal (L:(real^2)layout) sm sa st (n + 1))
              (abc_cost_focus (k:A ring) (n + 1) U C)`, `q:real option`) THEN
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[RH_BOT_ADD; RH_BOT_LE] THEN
  ASM_SMT_TAC[]);;
