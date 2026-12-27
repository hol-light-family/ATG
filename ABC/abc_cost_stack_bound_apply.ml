(* ========================================================================= *)
(* The uniform stack bounds as specialized to the master scale. The          *)
(* abstract stack bound (ABC/abc_cost_stack_bound_proof.ml) is applied to    *)
(* the stacks of the data: the masks at A are copies, a nontrivial stack     *)
(* U j has a full block from label 0 and C i has one by definition           *)
(* (transport matrices are invertible, probe left inverses come from         *)
(* abc_cost_data_decodable via ABC/abc_cost_data_basic.ml), the scene        *)
(* mirrors through the AT axis and the fee change from the zero placement    *)
(* is at most 3 n S^120 / 2.                                                 *)
(*                                                                           *)
(*   ABC_COST_BOUND_SPEC                  every stack U j with 0 < j and     *)
(*                                        every stack C i is in range        *)
(*                                                                           *)
(* Encoding: as in ABC/abc_cost_stack_bound_interface.ml.                    *)
(* - ABC_COST_BOUND_SPEC is polymorphic in A and quantifies over the rings   *)
(*   k:A ring; its hypotheses are field k, number_field k, a valid scale,    *)
(*   abc_cost_data k sc on the labels i < abc_scale_big_n sc,                *)
(*   rh_cold_price k H and abc_cost_data_decodable k sc d. The stacks are    *)
(*   abc_cost_data_u k sc d j for 0 < j and abc_cost_data_c k sc d i for     *)
(*   i < abc_scale_big_n sc.                                                 *)
(* - Internal lemmas (prefix ABC_COST_STACK_BOUND_APPLY_): _MIRROR (the      *)
(*   mirror condition for the scene), _POW_LEMMA and _FEE_LOSS (the fee      *)
(*   change), _BALANCED (balanced masks, for the componentwise masks on      *)
(*   ixpow codes), _TRANSPORT (the code-indexed transport matrix, a          *)
(*   reindexed tr_matrix_approx_pi_kronecker product, has a left inverse),   *)
(*   _BENCH (the benchmark is abc_cost_data_p sc d), _IN_RANGE (a stack is   *)
(*   in range: for a block z with a probe p agreeing with z i0 l on rows     *)
(*   and columns and a left inverse of p). Helpers: _MASK, _IXPOW, _RLOG,    *)
(*   _LOG_CARD_POS, _LOG_IXPOW, _IN_CROSS, _PAIR_EXT, _IXAPP_IN, _WORD,      *)
(*   _WORD_IXFUN, _WORD_IMAGE (the function of a code, RESTRICTION to the    *)
(*   j < n of ixapp), _DET_UNIT, _OI_SUBSET, _LAYOUT, _MAPS, _DET, _N_POS,   *)
(*   _ANOTHER.                                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_stack_bound_interface.ml";;
needs "ABC/abc_cost_stack_bound_proof.ml";;
needs "ABC/abc_cost_data_basic.ml";;
needs "ABC/abc_transport_even_fibers.ml";;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: formats, logs, the mirror of the scene.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_MASK = prove
 (`!(X:idx->bool) (Y:idx->bool) (m:idx->idx) n x.
        (!y. y IN X ==> m y IN Y) /\ x IN ixpow X n
        ==> ixfun {t | t < n} (\t. m (ixapp {t | t < n} x t)) IN ixpow Y n`,
  REPEAT STRIP_TAC THEN TR_IX_TAC);;

let ABC_COST_STACK_BOUND_APPLY_IXPOW = prove
 (`!X n. FINITE X /\ ~(X = {}) ==> FINITE (ixpow X n) /\ ~(ixpow X n = {})`,
  SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_IXPOW_EQ_EMPTY]);;

let ABC_COST_STACK_BOUND_APPLY_RLOG = prove
 (`!X:idx->bool. FINITE X /\ ~(X = {})
                 ==> lib_rlog(&(CARD X)) = log(&(CARD X))`,
  ASM_SMT_TAC[lib_rlog; CARD_EQ_0]);;

let ABC_COST_STACK_BOUND_APPLY_LOG_CARD_POS = prove
 (`!X:idx->bool. FINITE X /\ ~(X = {}) ==> &0 <= log(&(CARD X))`,
  ASM_SMT_TAC[LOG_POS; CARD_EQ_0]);;

let ABC_COST_STACK_BOUND_APPLY_LOG_IXPOW = prove
 (`!X:idx->bool n.
        FINITE X /\ ~(X = {})
        ==> lib_rlog(&(CARD (ixpow X n))) = &n * log(&(CARD X))`,
  ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_RLOG; ABC_COST_STACK_BOUND_APPLY_IXPOW;
    TR_BASIC_CARD_IXPOW; REAL_OF_NUM_POW; LOG_POW; CARD_EQ_0]);;

let ABC_COST_STACK_BOUND_APPLY_MIRROR = prove
 (`!s. abc_cost_stack_bound_mirror (abc_cost_scene_a s) (abc_cost_scene_l s)
         (abc_cost_scene_m s) (abc_cost_scene_t s)
         (abc_cost_scene_l (abc_cost_scene_flip s))
         (abc_cost_scene_m (abc_cost_scene_flip s))
         (abc_cost_scene_l0 s) (abc_cost_scene_m0 s)`,
  GEN_TAC THEN REWRITE_TAC[abc_cost_stack_bound_mirror] THEN
  SUBGOAL_THEN
   `abc_cost_scene_a (abc_cost_scene_flip s) = abc_cost_scene_a s /\
    abc_cost_scene_t (abc_cost_scene_flip s) = abc_cost_scene_t s /\
    abc_cost_scene_l (abc_cost_scene_flat s) = abc_cost_scene_l0 s /\
    abc_cost_scene_m (abc_cost_scene_flat s) = abc_cost_scene_m0 s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[abc_cost_scene_a; abc_cost_scene_t; abc_cost_scene_l;
                abc_cost_scene_m; abc_cost_scene_l0; abc_cost_scene_m0;
                ABC_COST_SCENE_FLIP; ABC_COST_SCENE_FLAT];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_COST_SCENE_DIST_FLIP_AL; ABC_COST_SCENE_DIST_LM;
    ABC_COST_SCENE_DIST_FLIP_MT; ABC_COST_SCENE_MID_L; ABC_COST_SCENE_MID_M;
    ABC_COST_SCENE_DIST_AT; ABC_COST_SCENE_DIST_AL0; ABC_COST_SCENE_DIST_M0T]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the fee change.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_POW_LEMMA = prove
 (`!S. &10 pow 10 <= S
       ==> &1 <= S /\ &1 <= S pow 20 /\ S pow 20 + &1 <= S pow 120 / &2 /\
           (&1 / S pow 40) pow 2 * S pow 200 = S pow 120`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= S` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= S pow 20` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `S <= S pow 100` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `S pow 20 * &4 <= S pow 20 * S pow 100` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `~(S pow 40 = &0)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(S pow 40 = &0)` THEN CONV_TAC REAL_FIELD]);;

let ABC_COST_STACK_BOUND_APPLY_FEE_LOSS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data).
        abc_scale sc /\ abc_cost_data k sc {i | i < abc_scale_big_n sc} d
        ==> &2 * (abc_cost_stack_bound_fee
                    (abc_cost_scene_a (abc_scale_scene sc))
                    (abc_cost_scene_l (abc_scale_scene sc))
                    (abc_cost_scene_m (abc_scale_scene sc))
                    (abc_cost_scene_t (abc_scale_scene sc))
                    (abc_cost_data_minus_n sc d) (abc_cost_data_dn sc d)
                    (abc_cost_data_plus_n sc d) -
                  abc_cost_stack_bound_fee
                    (abc_cost_scene_a (abc_scale_scene sc))
                    (abc_cost_scene_l0 (abc_scale_scene sc))
                    (abc_cost_scene_m0 (abc_scale_scene sc))
                    (abc_cost_scene_t (abc_scale_scene sc))
                    (abc_cost_data_minus_n sc d) (abc_cost_data_dn sc d)
                    (abc_cost_data_plus_n sc d) +
                  dist(abc_cost_scene_m (abc_scale_scene sc),
                       abc_cost_scene_t (abc_scale_scene sc)) *
                  (log(&(CARD (abc_loose_probe_data_row
                                 (abc_cost_data_to_loose_probe_data d)))) -
                   log(&(CARD (abc_loose_probe_data_col
                                 (abc_cost_data_to_loose_probe_data d))))))
            <= &3 * &(abc_scale_n sc) * abc_scale_s sc pow 120`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  SUBGOAL_THEN
   `log(&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data)))) <=
    abc_scale_s sc pow 200 /\
    log(&(CARD (abc_cost_data_plus_set d))) <=
    abc_scale_s sc pow 20 * abc_scale_s sc pow 200 /\
    log(&(CARD (abc_loose_probe_data_row
                  (abc_cost_data_to_loose_probe_data d)))) <=
    &(abc_scale_n sc) +
    log(&(CARD (abc_loose_probe_data_col
                  (abc_cost_data_to_loose_probe_data d))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_cost_data; abc_loose_probe_data; abc_scale_b; abc_scale_cmask];
    ALL_TAC] THEN
  MP_TAC(SPEC `abc_scale_s sc` ABC_COST_STACK_BOUND_APPLY_POW_LEMMA) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[abc_scale]; STRIP_TAC] THEN
  MP_TAC(SPEC `abc_scale_s sc` ABC_COST_SCENE_OF_SCALE) THEN
  ASM_REWRITE_TAC[GSYM abc_scale_scene] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[abc_cost_stack_bound_fee; ABC_COST_STACK_BOUND_APPLY_LOG_IXPOW;
    abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn] THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_DIST_AL0) THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_DIST_M0T) THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_DIST_LM) THEN
  MP_TAC(SPEC `abc_cost_scene_flat (abc_scale_scene sc)`
    ABC_COST_SCENE_DIST_LM) THEN
  REWRITE_TAC[abc_cost_scene_l; abc_cost_scene_m; abc_cost_scene_l0;
              abc_cost_scene_m0; ABC_COST_SCENE_FLAT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[GSYM abc_cost_scene_l; GSYM abc_cost_scene_m] THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_AL) THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_MT) THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_MT_PRIME) THEN
  MP_TAC(SPEC `abc_scale_scene sc` ABC_COST_SCENE_TH) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S = abc_scale_s sc` THEN
  ABBREV_TAC `nn = &(abc_scale_n sc)` THEN
  ABBREV_TAC `dal = dist(abc_cost_scene_a (abc_scale_scene sc),
                         abc_cost_scene_l (abc_scale_scene sc))` THEN
  ABBREV_TAC `dmt = dist(abc_cost_scene_m (abc_scale_scene sc),
                         abc_cost_scene_t (abc_scale_scene sc))` THEN
  ABBREV_TAC `lm = log(&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data))))` THEN
  ABBREV_TAC `lp = log(&(CARD (abc_cost_data_plus_set (d:(A,num)abc_cost_data))))` THEN
  ABBREV_TAC `lr = log(&(CARD (abc_loose_probe_data_row
                  (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))))` THEN
  ABBREV_TAC `lc = log(&(CARD (abc_loose_probe_data_col
                  (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))))` THEN
  ABBREV_TAC `h = &1 / S pow 40` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= nn /\ &0 <= lm /\ &0 <= lp` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_LOG_CARD_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `h pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(h pow 2 / &2) * (nn * S pow 200) = nn * S pow 120 / &2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `h pow 2 * S pow 200 = S pow 120` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(dal - &1) * (nn * lm) <= nn * S pow 120 / &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(dmt - S pow 20) * (nn * lp) <= nn * S pow 120 / &2`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(dmt - S pow 20) * (nn * (S pow 20 * S pow 200))` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `a * (n * (p * q)) = (a * p) * (n * q)`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `dmt <= S pow 120 / &2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `S pow 20 + &1` THEN
    SUBGOAL_THEN `h pow 2 / (&2 * S pow 20) <= &1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `dmt * (lr - lc) <= nn * S pow 120 / &2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `dmt * nn` THEN ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: balanced componentwise masks.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_IXAPP_IN = prove
 (`!X n x i. x IN ixpow X n /\ i < n ==> ixapp {j | j < n} x i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;
let ABC_COST_STACK_BOUND_APPLY_BALANCED = prove
 (`!(t:idx->bool) (s:idx->bool) (f:idx->idx) n.
        FINITE t /\ ~(t = {}) /\ FINITE s /\ abc_transport_even_fibers t s f
        ==> abc_cost_stack_bound_balanced (ixpow s n) (ixpow t n)
              (\x. ixfun {j | j < n} (\j. f (ixapp {j | j < n} x j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:idx->bool`; `s:idx->bool`; `f:idx->idx`]
    ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = CARD (t:idx->bool) DIV CARD (s:idx->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:idx->idx#num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [INJ]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SURJ]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CROSS_FST_SND;
                              IN_ELIM_THM]) THEN
  SUBGOAL_THEN `~(c = 0)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[abc_cost_stack_bound_balanced] THEN
  EXISTS_TAC `ixpow (IMAGE Ixn {k | k < c}) n` THEN
  EXISTS_TAC
   `\x. ixfun {j:num | j < n} (\j. (f:idx->idx) (ixapp {j | j < n} x j)),
        ixfun {j:num | j < n}
          (\j. Ixn (SND ((e0:idx->idx#num) (ixapp {j | j < n} x j))))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE (IMAGE Ixn {k | k < c}) /\ ~(IMAGE Ixn {k | k < c} = {})`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_APPLY_IXPOW] THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS_FST_SND; FORALL_PAIR_THM; PAIR_EQ] THEN
  SUBGOAL_THEN
   `!x. x IN ixpow t n
        ==> ixfun {j | j < n} (\j. (f:idx->idx) (ixapp {j | j < n} x j)) IN
            ixpow s n /\
            ixfun {j | j < n}
              (\j. Ixn (SND ((e0:idx->idx#num) (ixapp {j | j < n} x j)))) IN
            ixpow (IMAGE Ixn {k | k < c}) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_MASK];
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPOW; FUN_IN_IMAGE;
        ABC_COST_STACK_BOUND_APPLY_IXAPP_IN]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ_LT; TR_BASIC_IDX_INJ] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXPOW_EXT_EQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ASSUME
     `!x y. x IN t /\ y IN t /\ (e0:idx->idx#num) x = e0 y ==> x = y`) THEN
    ASM_SIMP_TAC[ABC_COST_STACK_BOUND_APPLY_IXAPP_IN] THEN
    MATCH_MP_TAC ABC_COST_STACK_BOUND_PROOF_PAIR_EXT_LEMMA THEN
    ASM_SIMP_TAC[ABC_COST_STACK_BOUND_APPLY_IXAPP_IN];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j < n ==> ?k. k < c /\ ixapp {j:num | j < n} p2 j = Ixn k`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`IMAGE Ixn {k | k < c}`; `n:num`; `p2:idx`; `j:num`]
        ABC_COST_STACK_BOUND_APPLY_IXAPP_IN) THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `kk:num->num` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    SUBGOAL_THEN
     `!j. j < n ==> ?y. y IN t /\
                        (e0:idx->idx#num) y = (ixapp {j:num | j < n} p1 j, kk j)`
    MP_TAC THENL
     [ASM_SIMP_TAC[ABC_COST_STACK_BOUND_APPLY_IXAPP_IN]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:num->idx` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    EXISTS_TAC `ixfun {j:num | j < n} g` THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPOW; TR_BASIC_IXFUN_EQ_IXAPP_LT;
                 TR_BASIC_IXAPP_IXFUN_LT] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: the transport matrix has a left inverse.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_WORD = prove
 (`!n X (c:idx).
        c IN ixpow X n
        ==> RESTRICTION {j | j < n} (ixapp {j | j < n} c) IN
            cartesian_product {j | j < n} (\j. X) /\
            ixfun {j | j < n} (RESTRICTION {j | j < n} (ixapp {j | j < n} c)) = c`,
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THENL
   [TR_IX_TAC;
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP_LT; RESTRICTION; IN_ELIM_THM]]);;

let ABC_COST_STACK_BOUND_APPLY_WORD_IXFUN = prove
 (`!n (w:num->idx).
        RESTRICTION {j | j < n} (ixapp {j | j < n} (ixfun {j | j < n} w)) =
        RESTRICTION {j | j < n} w`,
  SIMP_TAC[RESTRICTION_EXTENSION; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT]);;

let ABC_COST_STACK_BOUND_APPLY_WORD_IMAGE = prove
 (`!(X:idx->bool) n.
        IMAGE (\c. RESTRICTION {j | j < n} (ixapp {j | j < n} c)) (ixpow X n) =
        cartesian_product {j | j < n} (\j. X) /\
        (!x y. x IN ixpow X n /\ y IN ixpow X n /\
               RESTRICTION {j | j < n} (ixapp {j | j < n} x) =
               RESTRICTION {j | j < n} (ixapp {j | j < n} y) ==> x = y)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `g:num->idx` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[ABC_COST_STACK_BOUND_APPLY_WORD];
      DISCH_TAC THEN EXISTS_TAC `ixfun {j:num | j < n} g` THEN
      REWRITE_TAC[ABC_COST_STACK_BOUND_APPLY_WORD_IXFUN] THEN CONJ_TAC THENL
       [UNDISCH_TAC `g IN cartesian_product {j:num | j < n} (\j. (X:idx->bool))` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; RESTRICTION; FUN_EQ_THM;
                    IN_ELIM_THM] THEN
        MESON_TAC[];
        ASM_SMT_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
          IN_CARTESIAN_PRODUCT]]];
    MESON_TAC[ABC_COST_STACK_BOUND_APPLY_WORD]]);;

let ABC_COST_STACK_BOUND_APPLY_DET_UNIT = prove
 (`!(k:A ring) (Ds:idx->bool) (R:idx->idx->int).
        number_field k /\ FINITE Ds /\ ~(ring_det integer_ring Ds R = &0)
        ==> ring_unit k
              (ring_det k Ds (RESTRICTION Ds (\y. RESTRICTION Ds
                 (\x. ring_of_int k (R y x)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NUMBER_FIELD_ALT]) THEN
  SUBGOAL_THEN
   `ring_det (k:A ring) Ds (RESTRICTION Ds (\y. RESTRICTION Ds
      (\x. ring_of_int k ((R:idx->idx->int) y x)))) =
    ring_of_int k (ring_det integer_ring Ds R)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `k:A ring`; `ring_of_int (k:A ring)`;
                   `Ds:idx->bool`; `R:idx->idx->int`]
      RING_DET_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                    IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_SMT_TAC[FIELD_UNIT; RING_OF_INT; RING_OF_INT_EQ_0; int_divides]);;

let ABC_COST_STACK_BOUND_APPLY_TRANSPORT = prove
 (`!(k:A ring) (Ds:idx->bool) n (R:num->idx->idx->int).
        number_field k /\ FINITE Ds /\
        (!j. j < n ==> ~(ring_det integer_ring Ds (R j) = &0))
        ==> ?e. e IN rmatrix k (ixpow Ds n) (ixpow Ds n) /\
                (!y x. y IN ixpow Ds n /\ x IN ixpow Ds n
                       ==> e y x =
                           ring_product k {j | j < n}
                             (\j. ring_of_int k
                                    (R j (ixapp {j | j < n} y j)
                                         (ixapp {j | j < n} x j)))) /\
                abc_cost_stack_bound_has_left_inv k (ixpow Ds n) (ixpow Ds n) e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ds:idx->bool`; `n:num`] ABC_COST_STACK_BOUND_APPLY_WORD_IMAGE) THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `rmatrix_reindex (\c. RESTRICTION {j:num | j < n} (ixapp {j | j < n} c))
      (\c. RESTRICTION {j:num | j < n} (ixapp {j | j < n} c))
      (ixpow Ds n) (ixpow Ds n)
      (tr_matrix_approx_pi_kronecker (k:A ring) {j:num | j < n} (\j. Ds) (\j. Ds)
         (\j. RESTRICTION Ds (\y. RESTRICTION Ds
                (\x. ring_of_int k ((R:num->idx->idx->int) j y x)))))` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RMATRIX_REINDEX; TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_REINDEX_COMPONENT;
      tr_matrix_approx_pi_kronecker; RESTRICTION; ABC_COST_STACK_BOUND_APPLY_WORD] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION;
      ABC_COST_STACK_BOUND_APPLY_IXAPP_IN];
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`; `ixpow Ds n`; rand w]
       RMATRIX_LEFT_INVERTIBLE)) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN
    REWRITE_TAC[abc_cost_stack_bound_has_left_inv] THEN
    DISCH_THEN SUBST1_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`;
       `\c. RESTRICTION {j:num | j < n} (ixapp {j | j < n} c)`;
       `ixpow Ds n`; rand(rand(rand w))] RING_DET_RMATRIX_REINDEX)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_IS_UNIT_PI_KRONECKER THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RMATRIX_RESTRICTION; RING_OF_INT] THEN
    ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_DET_UNIT]]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the layout, the benchmark, one stack in range.           *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_OI_SUBSET = prove
 (`!(k:A ring) x. x IN ring_carrier (ring_of_integers k)
                  ==> x IN ring_carrier k`,
  REWRITE_TAC[GSYM SUBSET; RING_OF_INTEGERS_SUBSET]);;

let ABC_COST_STACK_BOUND_APPLY_LAYOUT = prove
 (`!sc (d:(A,L)abc_cost_data).
        abc_cost_data_layout sc d =
        abc_cost_stack_bound_layout (abc_cost_scene_a (abc_scale_scene sc))
          (abc_cost_scene_l (abc_scale_scene sc))
          (abc_cost_scene_m (abc_scale_scene sc))
          (abc_cost_scene_t (abc_scale_scene sc))
          (abc_cost_data_minus_n sc d) (abc_cost_data_dn sc d)
          (abc_cost_data_m_leg sc d) (abc_cost_data_plus_n sc d)
          (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))`,
  REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout;
              abc_cost_stack_bound_layout]);;

let ABC_COST_STACK_BOUND_APPLY_BENCH = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> abc_cost_stack_bound_benchmark
              (abc_cost_scene_a (abc_scale_scene sc))
              (abc_cost_scene_l (abc_scale_scene sc))
              (abc_cost_scene_m (abc_scale_scene sc))
              (abc_cost_scene_t (abc_scale_scene sc))
              (abc_cost_data_minus_n sc d) (abc_cost_data_dn sc d)
              (abc_cost_data_plus_n sc d)
              (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d)) =
            abc_cost_data_p sc d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  ASM_SIMP_TAC[abc_cost_stack_bound_benchmark; abc_cost_stack_bound_fee; abc_cost_data_p;
    abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn;
    ABC_COST_STACK_BOUND_APPLY_RLOG; ABC_COST_STACK_BOUND_APPLY_IXPOW] THEN
  REAL_ARITH_TAC);;

let ABC_COST_STACK_BOUND_APPLY_MAPS = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> (!x. x IN abc_cost_data_d d
                 ==> abc_cost_data_minus d x IN abc_cost_data_minus_set d /\
                     abc_cost_data_plus d x IN abc_cost_data_plus_set d) /\
            abc_transport_even_fibers (abc_cost_data_d d)
              (abc_cost_data_minus_set d) (abc_cost_data_minus d) /\
            abc_transport_even_fibers (abc_cost_data_d d)
              (abc_cost_data_plus_set d) (abc_cost_data_plus d)`,
  ASM_SMT_TAC[abc_cost_data; abc_transport_even_fibers]);;

let ABC_COST_STACK_BOUND_APPLY_DET = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data) i j.
        abc_cost_data k sc lab d /\ i IN lab /\ j < abc_scale_n sc
        ==> ~(ring_det integer_ring (abc_cost_data_d d)
                (abc_cost_data_r d i j) = &0)`,
  ASM_SMT_TAC[abc_cost_data]);;
let ABC_COST_STACK_BOUND_APPLY_IN_RANGE = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) H z i0 l (p:idx->idx->A).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ abc_cost_data_blocks k sc d z /\
        i0 < abc_scale_big_n sc /\
        l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        (!r c. r IN abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)
               ==> z i0 l r c = p r c) /\
        abc_cost_stack_bound_has_left_inv k
          (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
          (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)) p
        ==> abc_cost_data_in_range k sc d H (abc_cost_data_stack k sc d z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_STACK_BOUND_APPLY_MAPS) THEN
  SUBGOAL_THEN
   `!w. w IN abc_cost_data_x sc d
        ==> abc_cost_data_stack (k:A ring) sc d z w IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_OI_SUBSET;
     ABC_COST_STACK_BOUND_INTERFACE_STACK_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (abc_cost_data_minus_n sc (d:(A,num)abc_cost_data)) /\
    ~(abc_cost_data_minus_n sc d = {}) /\
    FINITE (abc_cost_data_dn sc d) /\ ~(abc_cost_data_dn sc d = {}) /\
    FINITE (abc_cost_data_plus_n sc d) /\ ~(abc_cost_data_plus_n sc d = {}) /\
    FINITE (abc_cost_data_m_leg sc d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_cost_data_minus_n; abc_cost_data_dn; abc_cost_data_plus_n;
      ABC_COST_STACK_BOUND_APPLY_IXPOW; abc_cost_data_m_leg] THEN
    ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
    `abc_cost_scene_a (abc_scale_scene sc)`;
    `abc_cost_scene_l (abc_scale_scene sc)`;
    `abc_cost_scene_m (abc_scale_scene sc)`;
    `abc_cost_scene_t (abc_scale_scene sc)`;
    `abc_cost_data_minus_n sc (d:(A,num)abc_cost_data)`;
    `abc_cost_data_dn sc (d:(A,num)abc_cost_data)`;
    `abc_cost_data_m_leg sc (d:(A,num)abc_cost_data)`;
    `abc_cost_data_plus_n sc (d:(A,num)abc_cost_data)`;
    `abc_loose_probe_data_row
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
    `abc_cost_data_stack (k:A ring) sc d z`;
    `\x. ixfun {j:num | j < abc_scale_n sc}
           (\j. abc_cost_data_minus (d:(A,num)abc_cost_data)
                  (ixapp {j | j < abc_scale_n sc} x j))`]
   ABC_COST_STACK_BOUND_STACK_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_PRICE; abc_cost_stack_bound_shape; GSYM abc_cost_data_base;
      GSYM abc_cost_data_x] THEN
    CONJ_TAC THENL
       [ASM_SMT_TAC[abc_cost_data_dn; abc_cost_data_minus_n;
         ABC_COST_STACK_BOUND_APPLY_MASK];
        REWRITE_TAC[abc_cost_stack_bound_copied; abc_cost_data_stack;
                    TR_BASIC_IXPAIR] THEN
        REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[GSYM ABC_COST_STACK_BOUND_APPLY_LAYOUT] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABC_COST_STACK_BOUND_APPLY_BENCH th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `abc_cost_data_d (d:(A,num)abc_cost_data)`;
                     `abc_scale_n sc`;
                     `\j. abc_cost_data_r (d:(A,num)abc_cost_data) i0 j`]
        ABC_COST_STACK_BOUND_APPLY_TRANSPORT) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_DET];
        DISCH_THEN(X_CHOOSE_THEN `e:idx->idx->A` STRIP_ASSUME_TAC)] THEN
    DISCH_THEN(MP_TAC o SPECL
       [`abc_cost_data_dn sc (d:(A,num)abc_cost_data)`;
        `abc_loose_probe_data_col
           (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
        `\y. ixfun {j:num | j < abc_scale_n sc}
               (\j. abc_cost_data_plus (d:(A,num)abc_cost_data)
                      (ixapp {j | j < abc_scale_n sc} y j))`;
        `e:idx->idx->A`; `p:idx->idx->A`;
        `\y c. ixpair (Ixn i0) (ixpair l (ixpair y c))`;
        `abc_cost_scene_l (abc_cost_scene_flip (abc_scale_scene sc))`;
        `abc_cost_scene_m (abc_cost_scene_flip (abc_scale_scene sc))`;
        `abc_cost_scene_l0 (abc_scale_scene sc)`;
        `abc_cost_scene_m0 (abc_scale_scene sc)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABC_COST_STACK_BOUND_APPLY_MIRROR;
                        abc_cost_stack_bound_block] THEN
        REPEAT CONJ_TAC THENL
       [REWRITE_TAC[abc_cost_data_dn; abc_cost_data_plus_n] THEN
         ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_MASK];
       ASM_SMT_TAC[abc_cost_data_m_leg; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS];
       ASM_SMT_TAC[abc_cost_data_dn; RMATRIX_ENTRY];
       ASM_SMT_TAC[ABC_COST_STACK_BOUND_APPLY_OI_SUBSET; abc_cost_data_blocks];
       ASM_SMT_TAC[abc_cost_data_dn; ABC_COST_DATA_STACK_APPLY];
       ASM_SIMP_TAC[abc_cost_data_minus_n; abc_cost_data_dn;
         ABC_COST_STACK_BOUND_APPLY_BALANCED; ETA_AX];
       ASM_SIMP_TAC[abc_cost_data_plus_n; abc_cost_data_dn;
         ABC_COST_STACK_BOUND_APPLY_BALANCED; ETA_AX];
       ASM_REWRITE_TAC[abc_cost_data_dn]];
      DISCH_TAC THEN
        MP_TAC(SPEC_ALL ABC_COST_STACK_BOUND_APPLY_FEE_LOSS) THEN
        REWRITE_TAC[abc_cost_data_in_range] THEN
        MAP_EVERY (MP_TAC o ISPECL
         [`k:A ring`; `rh_triv_av (k:A ring)`; `H:plane_price`;
          `abc_cost_data_layout sc (d:(A,num)abc_cost_data)`;
          `abc_cost_data_stack (k:A ring) sc d z`])
         [RH_FLEX_PRICE_VAL_EQ_REAL; RH_FLEX_PRICE_VAL_EQ_BOT] THEN
        ASM_SIMP_TAC[RH_COLD_PRICE_PRICE] THEN
        ASM_CASES_TAC
         `?x. x IN abc_cost_data_x sc d /\
              ~(abc_cost_data_stack (k:A ring) sc d z x = ring_0 k)` THEN
        ASM_REWRITE_TAC[] THENL
       [DISCH_THEN(K ALL_TAC) THEN
          DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
          RULE_ASSUM_TAC(REWRITE_RULE[RH_BOT_LE]) THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
           `!x. x IN abc_cost_data_x sc d
                ==> abc_cost_data_stack (k:A ring) sc d z x = ring_0 k`
          (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          ASM_SMT_TAC[RH_BOT_LE]]]]);;

(* ------------------------------------------------------------------------- *)
(* The uniform bounds.                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_APPLY_N_POS = prove
 (`!sc. 0 < abc_scale_big_n sc`,
  SIMP_TAC[abc_scale_big_n; ABC_NAT_CEIL_POS; REAL_EXP_POS_LT]);;

let ABC_COST_STACK_BOUND_APPLY_ANOTHER = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> ?l. l IN abc_loose_probe_data_alt
                       (abc_cost_data_to_loose_probe_data d) /\
                ~(l = abc_loose_probe_data_first
                        (abc_cost_data_to_loose_probe_data d))`,
  ASM_SMT_TAC[abc_cost_data; abc_loose_probe_data]);;

let ABC_COST_BOUND_SPEC = prove
 (`!(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
     (H:plane_price).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        rh_cold_price k H /\ abc_cost_data_decodable k sc d
        ==> (!j. 0 < j
                 ==> abc_cost_data_in_range k sc d H
                       (abc_cost_data_u k sc d j)) /\
            (!i. i < abc_scale_big_n sc
                 ==> abc_cost_data_in_range k sc d H
                       (abc_cost_data_c k sc d i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[abc_cost_data_u] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `l:idx` STRIP_ASSUME_TAC o
      MATCH_MP ABC_COST_STACK_BOUND_APPLY_ANOTHER) THEN
    MATCH_MP_TAC ABC_COST_STACK_BOUND_APPLY_IN_RANGE THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `l:idx`;
      `rmatrix_sub (k:A ring)
         (abc_loose_probe_data_row
            (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)))
         (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
         (abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d) 0
            (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d)))
         (abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d) 0 l)`] THEN
    ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_OLD_BLOCKS;
      ABC_COST_STACK_BOUND_APPLY_N_POS; abc_cost_data_old; rmatrix_sub; RESTRICTION;
      abc_cost_stack_bound_has_left_inv; ABC_COST_DATA_LEFT_INV_DIFF];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[abc_cost_data_c] THEN
    MATCH_MP_TAC ABC_COST_STACK_BOUND_APPLY_IN_RANGE THEN
    MAP_EVERY EXISTS_TAC
     [`i:num`;
      `abc_loose_probe_data_first
         (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
      `abc_loose_probe_data_probe
         (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i
         (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))`] THEN
    ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_FIRST_IN_ALT;
      ABC_COST_STACK_BOUND_INTERFACE_SPIKE_BLOCKS;
      ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL; abc_cost_data_spike;
      abc_cost_stack_bound_has_left_inv; ABC_COST_DATA_LEFT_INV_FIRST]]);;
