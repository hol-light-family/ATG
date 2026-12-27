(* ========================================================================= *)
(* Solo protocols: protocols of multiplexed sensors with one sheet and one   *)
(* slot per sensor. A literal test is realized (matched) by a solo protocol, *)
(* whose price in every scaled model is the test price of the test; scaling  *)
(* laws of solo protocols.                                                   *)
(*                                                                           *)
(*   beal_wp_mux_windows k A D P g d   the windows of the sensors with       *)
(*                                     scaled heights and discounts, as a    *)
(*                                     test                                  *)
(*   beal_wp_mux_match (:B) (:I) k A D P t                                   *)
(*                                     the solo protocol P realizes the test *)
(*                                     t (BEAL_WP_MUX_MATCH_WIN, _FEE, _READ *)
(*                                     are its three conditions)             *)
(*   beal_wp_mux_solo tap win base top the protocol with one sheet and one   *)
(*                                     slot per sensor                       *)
(* Theorems: BEAL_WP_MUX_EXISTS_MATCH (a literal test is realized by a solo  *)
(* protocol); BEAL_WP_MUX_SOLO_SCALE_ONE, BEAL_WP_MUX_SOLO_SCALE_COMM,       *)
(* BEAL_WP_MUX_SOLO_SCALE_EMPTY; BEAL_WP_MUX_SOLO_READ,                      *)
(* BEAL_WP_MUX_SOLO_COST; BEAL_WP_MUX_MATCH_SCALED,                          *)
(* BEAL_WP_MUX_MATCH_COST_0, BEAL_WP_MUX_MATCH_DISCOUNT_LE.                  *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_multiplexing.ml and                    *)
(* Beal/beal_sensor_read.ml for protocols and their prices).                 *)
(* - A solo protocol is P:beal_wp_mux with beal_wp_mux k A {ixunit} D 1 P:   *)
(*   the set of the sheets is the set {ixunit} of idx, the one slot is       *)
(*   j = 0; D is a finite set of idx.                                        *)
(* - beal_wp_mux_windows is the sum beal_wp_test_sum k A D of the window     *)
(*   tests; it takes k and A.                                                *)
(* - beal_wp_mux_match is a predicate defined by the conjunction of three    *)
(*   conditions, with one projection per condition; it does not contain the  *)
(*   typing of P and t. Its condition on the readings quantifies over the    *)
(*   scaled models Z:beal_sm of the PHANTOM types (:B) (:I), the first two   *)
(*   arguments (as beal_wp_system (:B) (:I)). BEAL_WP_MUX_EXISTS_MATCH       *)
(*   gives, for each pair of types, a protocol matching at that pair;        *)
(*   Beal/beal_window_price_protocol_bounds.ml uses one pair only: the types *)
(*   of the laboratories of the zoom.                                        *)
(* - The reading of the scaled tap list is beal_wp_tap_list_read             *)
(*   (beal_sm_series Z) A (beal_wp_tap_list_scale g (beal_wp_mux_tap P       *)
(*   ixunit)) (Beal/beal_sensor_tap_read.ml); sup is beal_pc_read_sup, the   *)
(*   sup over D is beal_pc_read_fsup .. D; the price of P is                 *)
(*   beal_wp_mux_cost k v kappa A {ixunit} D 1 P Z de, de = 0 is \i. &0, the *)
(*   discount is beal_wp_mux_discount P d; the test price of t is            *)
(*   beal_sm_test_price k v kappa Z A t.                                     *)
(* - beal_wp_mux_solo is the literal tuple (off, tap, win, base, start,      *)
(*   page, top) with off = start = 2, page = ixunit and top i j = top i.     *)
(* - The profile laws (Beal/beal_profile_existence.ml) are used by           *)
(*   BEAL_WP_MUX_MATCH_DISCOUNT_LE only (the window laws of the laboratory   *)
(*   are BEAL_PROFILES_LAWS).                                                *)
(* - BEAL_WP_MUX_EXISTS_MATCH: the index set is ?D. FINITE D with D a set of *)
(*   idx; the typing of the protocol is a conjunct.                          *)
(* - BEAL_WP_MUX_SOLO_SCALE_ONE is an equality of tuples and holds for EVERY *)
(*   tuple P. BEAL_WP_MUX_SOLO_SCALE_COMM and BEAL_WP_MUX_SOLO_SCALE_EMPTY   *)
(*   are stated with the equality of protocols beal_wp_mux_eq J D N          *)
(*   (agreement on the index sets; Beal/beal_sensor_multiplexing.ml), for    *)
(*   protocols with ANY index sets and number of slots;                      *)
(*   BEAL_WP_MUX_SOLO_SCALE_COMM needs the validity of P (tap lists are      *)
(*   multisets), and BEAL_WP_MUX_SOLO_SCALE_EMPTY has D = {}. Prices are     *)
(*   rewritten along beal_wp_mux_eq with BEAL_WP_MUX_EQ_COST.                *)
(* - BEAL_WP_MUX_SOLO_COST holds for all arguments (the sum over the         *)
(*   singleton).                                                             *)
(* Lemmas: BEAL_WP_MUX_SOLO_CLAUSES (the components of beal_wp_mux_solo),    *)
(* BEAL_WP_MUX_SOLO (it is a protocol with the sheets {ixunit} and one       *)
(* slot); with the prefix BEAL_WP_MUX_SOLO_: BEAL_WP_MUX_SOLO_NSUM_IXSUM,    *)
(* _TEST_SUM_IXSUM (sums over the coded sum of two index sets), _MATCH_ZERO, *)
(* _MATCH_TAP, _MATCH_WIN, _MATCH_ADD (the four cases of                     *)
(* BEAL_WP_MUX_EXISTS_MATCH, each for its explicit solo protocol) and the    *)
(* tactic BEAL_WP_MUX_SOLO_ASYM_TAC.                                         *)
(* Inputs: Beal/beal_window_price_reduce.ml (beal_wp_test_literal; through   *)
(* it Beal/beal_window_price_frame.ml, Beal/beal_window_price_standard.ml    *)
(* and Beal/beal_window_price_read.ml: beal_sm_test_price,                   *)
(* BEAL_WP_TEST_READ_SUM, BEAL_WP_TEST_READ_WIN,                             *)
(* BEAL_WP_FRAME_DISCOUNT_ZERO, BEAL_SM_CONST_TEST_PRICE),                   *)
(* Beal/beal_window_protocol_page.ml (through it Beal/beal_sensor_read.ml:   *)
(* beal_wp_mux_read, beal_wp_mux_cost, beal_wp_mux_slot;                     *)
(* Beal/beal_window_protocol_fee.ml: beal_wp_mux_discount;                   *)
(* Beal/beal_sensor_tap_read.ml; Beal/beal_sensor_multiplexing.ml),          *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Proof notes. BEAL_WP_MUX_EXISTS_MATCH: BEAL_WP_TEST_INDUCT2. Zero: D = {} *)
(* and the solo protocol of beal_wp_tap_list_zero. A tap a at h (literal:    *)
(* m not 0, the two sectors of the cut equal): D = {} and the solo protocol  *)
(* of beal_wp_tap_list_ask (carrier A) (\x. beal_stap_mod_map k m            *)
(* (beal_wp_tap_x a x)) h; the reading by BEAL_PC_READ_TAP_MOD_NE_ZERO,      *)
(* BEAL_WP_TAP_LIST_READ_ASK, BEAL_WP_TAP_LIST_SCALE_ASK,                    *)
(* BEAL_PC_PROBE_MASK_SELF (the mask across the full sector is the tap) and  *)
(* BEAL_PC_PROBE_READ_TAP. A window w on B at h: D = {ixunit} and the solo   *)
(* protocol of beal_wp_tap_list_zero, \i. w, \i. B, \i. h. A sum:            *)
(* D = ixsum D1 D2 and the solo protocol of the sum of the tap lists and     *)
(* the case functions on ixinl, ixinr (Tensor/tr_basic.ml);                  *)
(* BEAL_WP_TEST_READ_ADD, BEAL_WP_TAP_LIST_READ_ADD and the sum over ixsum.  *)
(* BEAL_WP_MUX_MATCH_DISCOUNT_LE: BEAL_SM_CONST_TEST_PRICE (with the window  *)
(* laws from the profile laws), BEAL_PC_READ_COST_MONO,                      *)
(* BEAL_WP_MUX_MATCH_READ at g = 1, BEAL_WP_MUX_SOLO_READ,                   *)
(* BEAL_WP_TEST_READ_SUM, and BEAL_WP_WIN_READ_MONO_TOP for each window      *)
(* (tau / r <= tau / hi on the band).                                        *)
(* Arithmetic priority: real. Natural numbers: the slot number (j:num) in    *)
(* beal_wp_mux_solo, annotated; the slot 0 and the number of slots 1 are     *)
(* numerals of type num.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_reduce.ml";;
needs "Beal/beal_window_protocol_page.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The windows of a solo protocol as a test; matching a test.                *)
(* ------------------------------------------------------------------------- *)

(* The windows of the sensors with scaled heights and discounts *)
let beal_wp_mux_windows = new_definition
 `beal_wp_mux_windows (k:K ring) (A:beal_env) (D:idx->bool) (P:beal_wp_mux)
                      (g:real) (d:real) =
    beal_wp_test_sum k A D
      (\i. beal_wp_test_win (beal_wp_mux_win P i) (beal_wp_mux_base P i)
             (g * (beal_wp_mux_top P i 0 -
                   d * (beal_wp_win_tau (beal_wp_mux_win P i) /
                        beal_band_hi (beal_wp_mux_base P i)))))`;;

(* The solo protocol P realizes the test t (with scaled heights and          *)
(* discounts). The three conjuncts have the projections                      *)
(* BEAL_WP_MUX_MATCH_WIN, _FEE, _READ. ub, ui are the phantoms (:B), (:I):   *)
(* the types of the scaled models of the third conjunct.                     *)
let beal_wp_mux_match = new_definition
 `beal_wp_mux_match (ub:B->bool) (ui:I->bool) (k:K ring) (A:beal_env)
                    (D:idx->bool) (P:beal_wp_mux) (t:beal_wp_test) <=>
    (!p. beal_wp_test_all p t ==> !i. i IN D ==> p (beal_wp_mux_win P i)) /\
    sum D (\i. beal_wp_cmd_fee k A
                 (Beal_wp_cmd_win (beal_wp_mux_win P i)
                                  (beal_wp_mux_base P i))) =
    beal_wp_test_fee k A t /\
    (!v kappa (Z:beal_sm) g d.
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_test_read k v kappa Z A
              (beal_wp_test_scale g (beal_wp_test_discount d t)) =
            beal_pc_read_sup
              (beal_wp_tap_list_read (beal_sm_series Z) A
                 (beal_wp_tap_list_scale g (beal_wp_mux_tap P ixunit)))
              (beal_wp_test_read k v kappa Z A
                 (beal_wp_mux_windows k A D P g d)))`;;

let BEAL_WP_MUX_MATCH_WIN = prove
 (`!(k:K ring) A D P t p i.
        beal_wp_mux_match (:B) (:I) k A D P t /\
        beal_wp_test_all p t /\ i IN D
        ==> p (beal_wp_mux_win P i)`,
  REWRITE_TAC[beal_wp_mux_match] THEN MESON_TAC[]);;

let BEAL_WP_MUX_MATCH_FEE = prove
 (`!(k:K ring) A D P t.
        beal_wp_mux_match (:B) (:I) k A D P t
        ==> sum D (\i. beal_wp_cmd_fee k A
                         (Beal_wp_cmd_win (beal_wp_mux_win P i)
                                          (beal_wp_mux_base P i))) =
            beal_wp_test_fee k A t`,
  SIMP_TAC[beal_wp_mux_match]);;

let BEAL_WP_MUX_MATCH_READ = prove
 (`!(k:K ring) A D P t v kappa (Z:beal_sm) g d.
        beal_wp_mux_match (:B) (:I) k A D P t /\
        beal_sm_scaled_model k v kappa Z
        ==> beal_wp_test_read k v kappa Z A
              (beal_wp_test_scale g (beal_wp_test_discount d t)) =
            beal_pc_read_sup
              (beal_wp_tap_list_read (beal_sm_series Z) A
                 (beal_wp_tap_list_scale g (beal_wp_mux_tap P ixunit)))
              (beal_wp_test_read k v kappa Z A
                 (beal_wp_mux_windows k A D P g d))`,
  SIMP_TAC[beal_wp_mux_match]);;

(* The protocol with one sheet (the index ixunit) and one slot per sensor *)
let beal_wp_mux_solo = new_definition
 `beal_wp_mux_solo (tap:beal_wp_tap_list) (win:idx->beal_wp_win)
                   (base:idx->beal_band) (top:idx->real) =
    (((\s:idx. &2),(\s:idx. tap),win,base,(\i:idx. &2),
      (\(i:idx) (j:num). ixunit),(\(i:idx) (j:num). top i)):beal_wp_mux)`;;

(* The components of beal_wp_mux_solo *)
let BEAL_WP_MUX_SOLO_CLAUSES = prove
 (`!tap (win:idx->beal_wp_win) base top.
        beal_wp_mux_off (beal_wp_mux_solo tap win base top) = (\s. &2) /\
        beal_wp_mux_tap (beal_wp_mux_solo tap win base top) = (\s. tap) /\
        beal_wp_mux_win (beal_wp_mux_solo tap win base top) = win /\
        beal_wp_mux_base (beal_wp_mux_solo tap win base top) = base /\
        beal_wp_mux_start (beal_wp_mux_solo tap win base top) = (\i. &2) /\
        beal_wp_mux_page (beal_wp_mux_solo tap win base top) =
        (\i (j:num). ixunit) /\
        beal_wp_mux_top (beal_wp_mux_solo tap win base top) =
        (\i (j:num). top i)`,
  REWRITE_TAC[beal_wp_mux_solo; BEAL_WP_MUX_TUPLE]);;

(* beal_wp_mux_solo is a protocol with the sheets {ixunit} and one slot *)
let BEAL_WP_MUX_SOLO = prove
 (`!(k:K ring) A D tap win base top.
        beal_wp_tap_list (beal_cone_env_carrier A) tap /\
        (!i. i IN D ==> beal_wp_win k A (win i))
        ==> beal_wp_mux k A {ixunit} D 1 (beal_wp_mux_solo tap win base top)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux; BEAL_WP_MUX_SOLO_CLAUSES; IN_SING] THEN
  ASM_SMT_TAC[]);;

let BEAL_WP_MUX_SOLO_NSUM_IXSUM = prove
 (`!X Y (f:idx->num).
        FINITE X /\ FINITE Y
        ==> nsum (ixsum X Y) f =
            nsum X (\x. f (ixinl x)) + nsum Y (\y. f (ixinr y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  SUBGOAL_THEN
   `nsum (IMAGE ixinl X UNION IMAGE ixinr Y) (f:idx->num) =
    nsum (IMAGE ixinl X) f + nsum (IMAGE ixinr Y) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_UNION THEN ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE;
     TR_BASIC_IXSUM_INJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_IMAGE; TR_BASIC_IXSUM_INJ; o_DEF]);;

let BEAL_WP_MUX_SOLO_TEST_SUM_IXSUM = prove
 (`!(k:K ring) A X Y (f:idx->beal_wp_test).
        FINITE X /\ FINITE Y /\
        (!i. i IN ixsum X Y ==> beal_wp_test k A (f i))
        ==> beal_wp_test_sum k A (ixsum X Y) f =
            beal_wp_test_add (beal_wp_test_sum k A X (\x. f (ixinl x)))
                             (beal_wp_test_sum k A Y (\y. f (ixinr y)))`,
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; TR_BASIC_FINITE_IXSUM;
    TR_BASIC_IXINL_IN_IXSUM; beal_wp_test_add; BEAL_WP_MUX_SOLO_NSUM_IXSUM]);;

(* The four cases of BEAL_WP_MUX_EXISTS_MATCH: the solo protocol of the      *)
(* empty test, of a literal tap, of a window, of a sum                       *)
let BEAL_WP_MUX_SOLO_MATCH_ZERO = prove
 (`!(k:K ring) A win base top.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> beal_wp_mux_match (:B) (:I) k A {}
              (beal_wp_mux_solo beal_wp_tap_list_zero win base top)
              beal_wp_test_zero`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_match; NOT_IN_EMPTY; SUM_CLAUSES;
              BEAL_WP_TEST_FEE_ZERO; BEAL_WP_MUX_SOLO_CLAUSES;
              beal_wp_mux_windows; BEAL_WP_TEST_SUM_CLAUSES;
              BEAL_WP_TEST_DISCOUNT_ZERO; BEAL_WP_TEST_SCALE_ZERO;
              BEAL_WP_TEST_READ_ZERO; BEAL_WP_TAP_LIST_SCALE_ZERO;
              BEAL_WP_TAP_LIST_READ_ZERO; BEAL_PC_READ_SUP_IDEM]);;

let BEAL_WP_MUX_SOLO_MATCH_TAP = prove
 (`!(k:K ring) A a h win base top.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap k A a /\ beal_wp_tap_literal a
        ==> beal_wp_mux_match (:B) (:I) k A {}
              (beal_wp_mux_solo
                 (beal_wp_tap_list_ask (beal_cone_env_carrier A)
                    (\x. beal_stap_mod_map k (beal_wp_tap_m a)
                                           (beal_wp_tap_x a x)) h)
                 win base top)
              (beal_wp_test_tap a h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_tap_literal] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_match; NOT_IN_EMPTY; SUM_CLAUSES;
              BEAL_WP_MUX_SOLO_CLAUSES; beal_wp_mux_windows;
              BEAL_WP_TEST_SUM_CLAUSES; BEAL_WP_TEST_READ_ZERO] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_wp_test_tap; BEAL_WP_TEST_FEE_RUN; beal_wp_cmd_fee];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_wp_test_tap; BEAL_WP_TEST_DISCOUNT_RUN;
              BEAL_WP_TEST_SCALE_RUN; beal_wp_cmd_discount;
              REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  REWRITE_TAC[GSYM beal_wp_test_tap] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_TAP; BEAL_WP_TAP_LIST_SCALE_ASK;
               BEAL_WP_TAP_LIST_READ_ASK] THEN
  REWRITE_TAC[beal_wp_tap_read] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_NE_ZERO] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_MASK_SELF; BEAL_PC_PROBE_READ_TAP; beal_pc_envs;
    RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP_IN; BEAL_WP_TAP_X_INTEGER;
    ALWAYS_EVENTUALLY; BEAL_WP_TAP_TYPED; beal_cone_env_typed;
    BEAL_PC_READ_SUP_BOT; BEAL_PC_READ_TAP; beal_pc_groups;
    ABELIAN_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_RING_FINITE]);;

let BEAL_WP_MUX_SOLO_MATCH_WIN = prove
 (`!(k:K ring) A w B h.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_win k A w
        ==> beal_wp_mux_match (:B) (:I) k A {ixunit}
              (beal_wp_mux_solo beal_wp_tap_list_zero (\i. w) (\i. B) (\i. h))
              (beal_wp_test_win w B h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_match; IN_SING; SUM_SING; BEAL_WP_MUX_SOLO_CLAUSES;
              beal_wp_mux_windows; BEAL_WP_TEST_ALL_WIN] THEN
  ASM_SMT_TAC[beal_wp_test_win; BEAL_WP_TEST_FEE_RUN;
    BEAL_WP_TAP_LIST_SCALE_ZERO; BEAL_WP_TAP_LIST_READ_ZERO; BEAL_WP_TEST_WIN;
    BEAL_WP_TEST_SUM_SING; BEAL_WP_TEST_DISCOUNT_RUN; BEAL_WP_TEST_SCALE_RUN;
    beal_wp_cmd_discount; BEAL_PC_READ_BOT_SUP; BEAL_WP_TEST_READ]);;

let BEAL_WP_MUX_SOLO_MATCH_ADD = prove
 (`!(k:K ring) A D1 P1 D2 P2 t1 t2.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D1 /\ FINITE D2 /\
        beal_wp_mux k A {ixunit} D1 1 P1 /\
        beal_wp_mux k A {ixunit} D2 1 P2 /\
        beal_wp_test k A t1 /\ beal_wp_test k A t2 /\
        beal_wp_mux_match (:B) (:I) k A D1 P1 t1 /\
        beal_wp_mux_match (:B) (:I) k A D2 P2 t2
        ==> beal_wp_mux_match (:B) (:I) k A (ixsum D1 D2)
              (beal_wp_mux_solo
                 (beal_wp_tap_list_add (beal_wp_mux_tap P1 ixunit)
                                       (beal_wp_mux_tap P2 ixunit))
                 (ixcase (beal_wp_mux_win P1) (beal_wp_mux_win P2))
                 (ixcase (beal_wp_mux_base P1) (beal_wp_mux_base P2))
                 (ixcase (\i. beal_wp_mux_top P1 i 0)
                         (\i. beal_wp_mux_top P2 i 0)))
              (beal_wp_test_add t1 t2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_mux_match; BEAL_WP_MUX_SOLO_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_multiset (t1:beal_wp_test) /\ beal_wp_multiset (t2:beal_wp_test)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_WP_TEST_MULTISET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_ALL_ADD; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ASM_SIMP_TAC[BEAL_CONE_LIMIT_RSUM_IXSUM; TR_BASIC_IXCASE;
                 BEAL_WP_TEST_FEE_ADD];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_wp_multiset (beal_wp_test_discount d (t1:beal_wp_test)) /\
    beal_wp_multiset (beal_wp_test_discount d (t2:beal_wp_test))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_WP_TEST_MULTISET; BEAL_WP_TEST_DISCOUNT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_multiset (beal_wp_mux_tap (P1:beal_wp_mux) ixunit) /\
    beal_wp_multiset (beal_wp_mux_tap (P2:beal_wp_mux) ixunit)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_TAP; BEAL_WP_TAP_LIST_MULTISET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT_ADD; BEAL_WP_TEST_SCALE_ADD;
               BEAL_WP_TEST_READ_ADD; BEAL_WP_TAP_LIST_SCALE_ADD;
               BEAL_WP_TAP_LIST_READ_ADD] THEN
  SUBGOAL_THEN
   `beal_wp_mux_windows (k:K ring) A (ixsum D1 D2)
      (beal_wp_mux_solo
         (beal_wp_tap_list_add (beal_wp_mux_tap P1 ixunit)
                               (beal_wp_mux_tap P2 ixunit))
         (ixcase (beal_wp_mux_win P1) (beal_wp_mux_win P2))
         (ixcase (beal_wp_mux_base P1) (beal_wp_mux_base P2))
         (ixcase (\i. beal_wp_mux_top P1 i 0) (\i. beal_wp_mux_top P2 i 0)))
      g d =
    beal_wp_test_add (beal_wp_mux_windows k A D1 P1 g d)
                     (beal_wp_mux_windows k A D2 P2 g d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_wp_mux_windows; BEAL_WP_MUX_SOLO_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) BEAL_WP_MUX_SOLO_TEST_SUM_IXSUM o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXCASE; BEAL_WP_TEST_WIN; BEAL_WP_MUX_WIN];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TR_BASIC_IXCASE]];
    REWRITE_TAC[BEAL_WP_TEST_READ_ADD; beal_pc_read_sup; FUN_EQ_THM] THEN
    REPEAT GEN_TAC THEN
    CONV_TAC TAUT]);;

(* A literal test is realized by a solo protocol. The index set D is a       *)
(* finite set of idx; the phantom types (:B) (:I) of the match are those of  *)
(* the statement.                                                            *)
let BEAL_WP_MUX_EXISTS_MATCH = prove
 (`!(k:K ring) A t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test_literal t
        ==> ?D P. FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
                  beal_wp_mux_match (:B) (:I) k A D P t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`t:beal_wp_test`,`t:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_EMPTY; BEAL_WP_MUX_SOLO; BEAL_WP_TAP_LIST_ZERO;
      BEAL_WP_MUX_SOLO_MATCH_ZERO];
    ASM_SMT_TAC[beal_wp_test_literal; beal_wp_test_tap; beal_wp_test_run;
      FINITE_EMPTY; BEAL_WP_MUX_SOLO; BEAL_WP_TAP_LIST_ASK;
      BEAL_WP_MUX_SOLO_MATCH_TAP];
    ASM_SMT_TAC[FINITE_SING; BEAL_WP_MUX_SOLO; BEAL_WP_TAP_LIST_ZERO;
      BEAL_WP_MUX_SOLO_MATCH_WIN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t1:beal_wp_test`; `t2:beal_wp_test`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `beal_wp_test_literal (t1:beal_wp_test) /\
                beal_wp_test_literal (t2:beal_wp_test)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_test_literal; beal_wp_test_add];
    ALL_TAC] THEN
  REMOVE_THEN "i2" MP_TAC THEN REMOVE_THEN "i1" MP_TAC THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`D1:idx->bool`; `P1:beal_wp_mux`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`D2:idx->bool`; `P2:beal_wp_mux`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ixsum D1 D2`;
    `beal_wp_mux_solo
       (beal_wp_tap_list_add (beal_wp_mux_tap (P1:beal_wp_mux) ixunit)
                             (beal_wp_mux_tap (P2:beal_wp_mux) ixunit))
       (ixcase (beal_wp_mux_win P1) (beal_wp_mux_win P2))
       (ixcase (beal_wp_mux_base P1) (beal_wp_mux_base P2))
       (ixcase (\i. beal_wp_mux_top P1 i 0)
               (\i. beal_wp_mux_top P2 i 0))`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_SOLO; BEAL_WP_TAP_LIST_ADD; BEAL_WP_MUX_TAP;
     TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE; BEAL_WP_MUX_WIN];
    MATCH_MP_TAC BEAL_WP_MUX_SOLO_MATCH_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling a solo protocol. (The three statements hold for protocols with    *)
(* any index sets and any number of slots.)                                  *)
(* ------------------------------------------------------------------------- *)

(* An equality of tuples; for every tuple P *)
let BEAL_WP_MUX_SOLO_SCALE_ONE = prove
 (`!P:beal_wp_mux. beal_wp_mux_scale P (&1) (&1) = P`,
  GEN_TAC THEN
  REWRITE_TAC[beal_wp_mux_scale; BEAL_BAND_SCALE_ONE; REAL_MUL_LID;
    beal_wp_tap_list_scale; beal_wp_bare_tap_f; beal_wp_bare_tap_h; ETA_AX;
    BEAL_WP_MULTISET_MAP_ID; beal_wp_mux_off; beal_wp_mux_tap; beal_wp_mux_win;
    beal_wp_mux_base; beal_wp_mux_start; beal_wp_mux_page; beal_wp_mux_top]);;

(* Scalings commute (the equality of protocols is beal_wp_mux_eq J D N) *)
let BEAL_WP_MUX_SOLO_SCALE_COMM = prove
 (`!(k:K ring) A J D (N:num) P g h d.
        beal_wp_mux k A J D N P /\ &0 < d
        ==> beal_wp_mux_eq J D N
              (beal_wp_mux_scale (beal_wp_mux_scale P h (&1)) g d)
              (beal_wp_mux_scale (beal_wp_mux_scale P g d) h (&1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_eq; BEAL_WP_MUX_OFF_SCALE; BEAL_WP_MUX_TAP_SCALE;
              BEAL_WP_MUX_WIN_SCALE; BEAL_WP_MUX_BASE_SCALE;
              BEAL_WP_MUX_START_SCALE; BEAL_WP_MUX_PAGE_SCALE;
              BEAL_WP_MUX_TOP_SCALE; BEAL_BAND_SCALE_ONE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `beal_wp_multiset (beal_wp_mux_tap (P:beal_wp_mux) s)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_WP_MUX_TAP; BEAL_WP_TAP_LIST_MULTISET]; ALL_TAC] THEN
    ASM_SIMP_TAC[beal_wp_tap_list_scale; BEAL_WP_MULTISET_MAP_MAP;
      beal_wp_bare_tap_f; beal_wp_bare_tap_h] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC]);;

(* For D = {} the scaling does not depend on d *)
let BEAL_WP_MUX_SOLO_SCALE_EMPTY = prove
 (`!J D (N:num) (P:beal_wp_mux) g d.
        D = {}
        ==> beal_wp_mux_eq J D N (beal_wp_mux_scale P g d)
                                 (beal_wp_mux_scale P g (&1))`,
  ASM_SMT_TAC[beal_wp_mux_eq; BEAL_WP_MUX_OFF_SCALE;
    BEAL_WP_MUX_TAP_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* The reading and the price of a solo protocol.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_SOLO_READ = prove
 (`!(k:K ring) v kappa A D P (Z:beal_sm) de.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P
        ==> beal_wp_mux_read k v kappa A D 1 P Z de ixunit =
            beal_pc_read_sup
              (beal_wp_tap_list_read (beal_sm_series Z) A
                 (beal_wp_mux_tap P ixunit))
              (beal_pc_read_fsup (beal_sm_series Z) (\z. A) D
                 (\i. beal_wp_win_read Z A (beal_wp_mux_win P i)
                        (beal_wp_mux_base P i) (beal_wp_mux_top P i 0)
                        (de i + beal_wp_win_slope k (beal_wp_mux_win P i)
                                                  v kappa)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_read] THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM; IN_ELIM_THM;
              ARITH_RULE `j < 1 <=> j = 0`; FORALL_UNWIND_THM2] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_PAGE; beal_wp_mux_slot; beal_wp_mux_band;
    BEAL_SENS_BAND_AT_ZERO]);;

(* For all arguments: the sum over the one sheet *)
let BEAL_WP_MUX_SOLO_COST = prove
 (`!(k:K ring) v kappa A D P (Z:beal_sm) de.
        beal_wp_mux_cost k v kappa A {ixunit} D 1 P Z de =
        beal_asym_st (beal_sm_uu Z)
          (beal_pc_read_cost (beal_sm_series Z) (\z. A)
             (beal_wp_mux_read k v kappa A D 1 P Z de ixunit))`,
  REWRITE_TAC[beal_wp_mux_cost; SUM_SING]);;

let BEAL_WP_MUX_MATCH_SCALED = prove
 (`!(k:K ring) v kappa A D P t (Z:beal_sm) g.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_wp_test k A t /\
        beal_wp_mux_match (:B) (:I) k A D P t
        ==> beal_wp_mux_cost k v kappa A {ixunit} D 1
              (beal_wp_mux_scale P g (&1)) Z (\i. &0) =
            beal_sm_test_price k v kappa Z A (beal_wp_test_scale g t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_WP_MUX_SOLO_COST; BEAL_SM_TEST_PRICE_COST] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(INST [`&0`,`d:real`] (SPEC_ALL BEAL_WP_MUX_MATCH_READ)) THEN
  ASM_REWRITE_TAC[BEAL_WP_FRAME_DISCOUNT_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_SOLO_READ; BEAL_WP_MUX_SCALE; BEAL_WP_MUX_TAP_SCALE;
    BEAL_WP_MUX_WIN_SCALE; BEAL_WP_MUX_BASE_SCALE; BEAL_WP_MUX_TOP_SCALE;
    BEAL_BAND_SCALE_ONE; REAL_ADD_LID; beal_wp_mux_windows; REAL_MUL_LZERO;
    REAL_SUB_RZERO; BEAL_WP_MUX_WIN; BEAL_WP_TEST_READ_SUM; BEAL_WP_TEST_WIN;
    beal_pc_read_fsup; BEAL_WP_TEST_READ_WIN]);;

(* The price of a matching protocol at de = 0 is the test price of the test *)
let BEAL_WP_MUX_MATCH_COST_0 = prove
 (`!(k:K ring) v kappa A D P t (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_wp_test k A t /\
        beal_wp_mux_match (:B) (:I) k A D P t
        ==> beal_wp_mux_cost k v kappa A {ixunit} D 1 P Z (\i. &0) =
            beal_sm_test_price k v kappa Z A t`,
  ASM_SMT_TAC[BEAL_WP_MUX_MATCH_SCALED; BEAL_WP_MUX_SOLO_SCALE_ONE;
    BEAL_WP_TEST_SCALE_ONE]);;

(* The arithmetic of asymptotic quantities from the assumptions of the forms *)
(* beal_asym_le, beal_asym_eq only                                           *)
let BEAL_WP_MUX_SOLO_ASYM_TAC : tactic =
  ASSUM_LIST(fun asl ->
    BEAL_ASYM_LINARITH_TAC
     (filter (fun th ->
        let h = fst(strip_comb(concl th)) in
        is_const h &&
        (let n = fst(dest_const h) in
         n = "beal_asym_le" || n = "beal_asym_eq")) asl));;

(* Uses the profile laws *)
let BEAL_WP_MUX_MATCH_DISCOUNT_LE = prove
 (`!(k:K ring) v kappa A D P t (Z:beal_sm) d.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_wp_test k A t /\
        beal_wp_mux_match (:B) (:I) k A D P t /\
        &0 <= d
        ==> beal_wp_mux_cost k v kappa A {ixunit} D 1 P Z
              (beal_wp_mux_discount P d) <=
            beal_sm_test_price k v kappa Z A (beal_wp_test_discount d t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_WP_MUX_SOLO_COST] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `beal_wp_test (k:K ring) A (beal_wp_test_discount d t)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_WP_TEST_DISCOUNT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN D
        ==> beal_wp_win (k:K ring) A (beal_wp_mux_win (P:beal_wp_mux) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_WP_MUX_WIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN D
        ==> beal_pc_read_le
             (beal_wp_win_read (Z:beal_sm) A (beal_wp_mux_win P i)
                (beal_wp_mux_base P i) (beal_wp_mux_top P i 0)
                (beal_wp_mux_discount P d i +
                 beal_wp_win_slope (k:K ring) (beal_wp_mux_win P i) v kappa))
             (beal_wp_test_read k v kappa Z A
                (beal_wp_test_win (beal_wp_mux_win P i) (beal_wp_mux_base P i)
                   (&1 * (beal_wp_mux_top P i 0 -
                          d * (beal_wp_win_tau (beal_wp_mux_win P i) /
                               beal_band_hi (beal_wp_mux_base P i))))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_WIN] THEN
    MATCH_MP_TAC BEAL_WP_WIN_READ_MONO_TOP THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_wp_mux_discount] THEN
    SUBGOAL_THEN
     `(d * beal_wp_win_tau (beal_wp_mux_win (P:beal_wp_mux) i)) *
      inv (beal_band_hi (beal_wp_mux_base P i)) <=
      (d * beal_wp_win_tau (beal_wp_mux_win P i)) * inv r`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; BEAL_WP_WIN_NONNEG; REAL_LE_INV2;
       BEAL_BAND_MEM_POS; BEAL_BAND_MEM_IFF];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_le
      (beal_wp_mux_read (k:K ring) v kappa A D 1 P (Z:beal_sm)
                        (beal_wp_mux_discount P d) ixunit)
      (beal_wp_test_read k v kappa Z A (beal_wp_test_discount d t))`
  ASSUME_TAC THENL
   [MP_TAC(INST [`&1`,`g:real`] (SPEC_ALL BEAL_WP_MUX_MATCH_READ)) THEN
    ASM_REWRITE_TAC[BEAL_WP_TEST_SCALE_ONE] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_SOLO_READ] THEN
    MP_TAC(ISPECL [`P:beal_wp_mux`; `&1`; `&1`; `ixunit`]
           BEAL_WP_MUX_TAP_SCALE) THEN
    ASM_SMT_TAC[BEAL_WP_MUX_SOLO_SCALE_ONE; BEAL_PC_READ_SUP_MONO;
      beal_wp_mux_windows; BEAL_WP_TEST_READ_SUM;
      BEAL_WP_TEST_WIN; beal_pc_read_le; beal_pc_read_fsup];
    ALL_TAC] THEN
  MP_TAC(INST [`{ixunit}`,`J:idx->bool`; `1`,`N:num`; `ixunit`,`s:idx`;
               `beal_wp_mux_discount (P:beal_wp_mux) d`,`de:idx->real`]
    (SPEC_ALL BEAL_WP_MUX_READ)) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
                 `beal_wp_mux_read (k:K ring) v kappa A D 1 P (Z:beal_sm)
                        (beal_wp_mux_discount P d) ixunit`;
                 `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A
                        (beal_wp_test_discount d t)`]
         BEAL_PC_READ_COST_MONO) THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
                 `beal_wp_mux_read (k:K ring) v kappa A D 1 P (Z:beal_sm)
                        (beal_wp_mux_discount P d) ixunit`]
         BEAL_PC_READ_COST_NONNEG) THEN
  MP_TAC(INST [`beal_wp_test_discount d (t:beal_wp_test)`,`t:beal_wp_test`]
    (SPEC_ALL BEAL_SM_CONST_TEST_PRICE)) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_WP_TEST_READ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_sm_uu (Z:beal_sm)`;
                 `beal_pc_read_cost (beal_sm_series Z) (\z:beal_sm_iota. A)
                    (beal_wp_mux_read (k:K ring) v kappa A D 1 P (Z:beal_sm)
                           (beal_wp_mux_discount P d) ixunit)`;
                 `beal_sm_test_price (k:K ring) v kappa (Z:beal_sm) A
                    (beal_wp_test_discount d t)`]
         BEAL_ASYM_CONST_ST_OF_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [BEAL_WP_MUX_SOLO_ASYM_TAC; ALL_TAC] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  BEAL_WP_MUX_SOLO_ASYM_TAC);;

type_invention_error := false;;
