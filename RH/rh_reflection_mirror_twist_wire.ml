(* ========================================================================= *)
(* The wire witness (ERH paper). A twist price with the core laws costs at   *)
(* most twice the bits on the wire between the two copies of the tip         *)
(* (routing through the origin) and grows at most linearly with the bits of  *)
(* the alphabet; conversely, the restriction of systems                      *)
(* (RH_REFLECTION_MIRROR_TWIST_SYSTEMS of                                    *)
(* RH/rh_reflection_mirror_twist_matching.ml) and the capacity bound         *)
(* (RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS) give the matching      *)
(* lower bound, so the twist price of the wire is exactly twice its bits.    *)
(*                                                                           *)
(*   RH_REFLECTION_MIRROR_TWIST_WIRE_PRICE      the twist price of the wire  *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_mirror_twist_limit.ml and                *)
(* RH/rh_reflection_mirror_twist_matching.ml. The field is finite:           *)
(* FINITE (ring_carrier k); the capacity bound is no hypothesis: the proof   *)
(* cites the theorem RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS of     *)
(* RH/rh_reflection_mirror_capacity_main.ml; the hypothesis on S is          *)
(* rh_reflection_mirror_controls S; the distance of the price is the         *)
(* Euclidean one: tr_schanuel_tensor_price_price_d k p a b = dist(a,b) for   *)
(* all a, b; the alphabet is a finite nonempty set D of idx.                 *)
(* Internal lemmas: RH_REFLECTION_MIRROR_TWIST_WIRE_UPPER, _NONNEG,          *)
(* _COMPARE, _TYPE, _CV, _CV_EQ_CONTROLLED; _UPPER, _NONNEG, _POW and        *)
(* _COMPARE are stated for any t with the core laws. Other internal lemmas:  *)
(* _SPAN (the span wire is a raw pair on the pages), _POW (t of a power is   *)
(* at most n times t), _BITS_MONO, _NOT_NUMBER_FIELD (a field with finite    *)
(* carrier is not a number field), _IXSUM_NE (ixsum X Y is not empty if X    *)
(* is not), _BITS_SUM (bits of ixsum X X is 1 + bits X).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_limit.ml";;
needs "RH/rh_reflection_mirror_twist_matching.ml";;
needs "RH/rh_reflection_mirror_capacity_spec.ml";;
needs "RH/rh_reflection_mirror_routing.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "RH/rh_reflection_mirror_capacity_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN = prove
 (`!(k:A ring) (S:real^2->bool) D.
        FINITE D
        ==> tr_schanuel_tensor_price_raw k (rh_reflection_mirror_twist_span_wire k S D) /\
            tr_tensor_layout_supp (FST (rh_reflection_mirror_twist_span_wire k S D))
              SUBSET rh_reflection_mirror_pages S /\
            tr_schanuel_tensor_price_raw_obj k
              (rh_reflection_mirror_twist_span_wire k S D) IN
              rh_tensor_rate_objs k (rh_reflection_mirror_pages S)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_span_wire; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp
      (FST (tr_schanuel_tensor_price_raw_edge (k:A ring)
              (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
              (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) D))
    SUBSET rh_reflection_mirror_pages S`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw_edge; tr_tensor_layout_wire;
      TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_ATOM; SING_SUBSET;
      RH_REFLECTION_MIRROR_PAGES];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_RAW; tr_schanuel_tensor_price_raw_edge; tr_tensor_wire;
    TR_TENSOR_LAYOUT_COND_01]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_UPPER = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (t:(real^2+real^2)layout#(idx->A)->real) (D:idx->bool).
        rh_reflection_mirror_twist_core_laws k p S t /\
        tr_schanuel_tensor_price_is_price k p /\
        rh_reflection_mirror_controls S /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        FINITE D /\ ~(D = {})
        ==> t (tr_schanuel_tensor_price_raw_obj k
                 (rh_reflection_mirror_twist_span_wire k S D)) <=
            &2 * tr_tensor_bits D`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [rh_reflection_mirror_twist_core_laws]) THEN
  SUBGOAL_THEN `(vec 0:real^2) IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_controls]; ALL_TAC] THEN
  ABBREV_TAC
   `x = tr_schanuel_tensor_price_raw_obj (k:A ring)
          (tr_schanuel_tensor_price_raw_edge k rh_reflection_mirror_tip
             (vec 0:real^2) D)` THEN
  SUBGOAL_THEN
   `x IN tr_schanuel_tensor_price_obj (k:A ring) /\
    ~(x = tr_schanuel_tensor_price_obj_zero k) /\
    p (x:(real^2)layout#(idx->A)) = tr_tensor_bits (D:idx->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; TR_SCHANUEL_TENSOR_PRICE_PRICE_EDGE; DIST_0;
      RH_REFLECTION_MIRROR_NORM_TIP; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_map (k:A ring) rh_reflection_mirror_page1 x IN
      rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
    ~(tr_schanuel_tensor_price_obj_map k rh_reflection_mirror_page1 x =
      tr_schanuel_tensor_price_obj_zero k) /\
    tr_schanuel_tensor_price_obj_map (k:A ring) (rh_reflection_mirror_page2 S) x IN
      rh_tensor_rate_objs k (rh_reflection_mirror_pages S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO; rh_tensor_rate_objs; IN_ELIM_THM;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RH_REFLECTION_MIRROR_PAGES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(real^2+real^2)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_obj_map (k:A ring) rh_reflection_mirror_page1 x) =
    (p:(real^2)layout#(idx->A)->real) x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_EDGE;
    RH_REFLECTION_MIRROR_PAGE_EQ; rh_reflection_mirror_twist_span_wire;
    RH_REFLECTION_MIRROR_EDGE_ROUTE]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_NONNEG = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (t:(real^2+real^2)layout#(idx->A)->real) x.
        rh_reflection_mirror_twist_core_laws k p S t /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> &0 <= t x`,
  REWRITE_TAC[rh_reflection_mirror_twist_core_laws] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(t:(real^2+real^2)layout#(idx->A)->real)
    (tr_schanuel_tensor_price_obj_zero k)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RH_TENSOR_RATE_OBJS_CLAUSES] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_tensor_rate_objs; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_POW = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (t:(real^2+real^2)layout#(idx->A)->real) x n.
        rh_reflection_mirror_twist_core_laws k p S t /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> t (tr_schanuel_tensor_price_obj_pow k x n) <= &n * t x`,
  REWRITE_TAC[rh_reflection_mirror_twist_core_laws] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:(real^2+real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj (k:A ring)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_tensor_rate_objs; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; REAL_MUL_LZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; RH_TENSOR_RATE_OBJS_CLAUSES]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_COMPARE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (t:(real^2+real^2)layout#(idx->A)->real) (D:idx->bool) (E:idx->bool).
        rh_reflection_mirror_twist_core_laws k p S t /\ field k /\
        FINITE D /\ ~(D = {}) /\ &0 < tr_tensor_bits D /\
        FINITE E /\ ~(E = {})
        ==> t (tr_schanuel_tensor_price_raw_obj k
                 (rh_reflection_mirror_twist_span_wire k S E)) <=
            (tr_tensor_bits E + tr_tensor_bits D) *
            (t (tr_schanuel_tensor_price_raw_obj k
                  (rh_reflection_mirror_twist_span_wire k S D)) /
             tr_tensor_bits D)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `wD = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (rh_reflection_mirror_twist_span_wire k S D)` THEN
  ABBREV_TAC `wE = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (rh_reflection_mirror_twist_span_wire k S E)` THEN
  SUBGOAL_THEN
   `?b. tr_tensor_bits (E:idx->bool) / tr_tensor_bits (D:idx->bool) <= &b /\
        &b <= tr_tensor_bits E / tr_tensor_bits D + &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= tr_tensor_bits (E:idx->bool) / tr_tensor_bits (D:idx->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[TR_TENSOR_BITS_NONNEG];
      ALL_TAC] THEN
    MP_TAC(SPEC `tr_tensor_bits (E:idx->bool) / tr_tensor_bits (D:idx->bool)`
      REAL_ARCH_SIMPLE) THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b = 0` THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `(b:num) - 1`) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res (k:A ring)
      (tr_schanuel_tensor_price_obj_pow k wD b) (wE:(real^2+real^2)layout#(idx->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_twist_span_wire; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_POW;
     TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_LE_BITS;
     FINITE_BOOL; TR_TENSOR_FLAT_PROFILE_IXPOW_NE; TR_TENSOR_BITS_FUN; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `E:idx->bool`]
    RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:(real^2+real^2)layout#(idx->A)->real) wE <= &b * t wD /\ &0 <= t wD`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_twist_core_laws; RH_TENSOR_RATE_OBJS_CLAUSES;
      RH_REFLECTION_MIRROR_TWIST_WIRE_POW; RH_REFLECTION_MIRROR_TWIST_WIRE_NONNEG];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(tr_tensor_bits (E:idx->bool) / tr_tensor_bits (D:idx->bool) + &1) *
    (t:(real^2+real^2)layout#(idx->A)->real) wD` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&b * (t:(real^2+real^2)layout#(idx->A)->real) wD` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < tr_tensor_bits (D:idx->bool)` THEN CONV_TAC REAL_FIELD]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_IXSUM_NE = prove
 (`!X Y:idx->bool. ~(X = {}) ==> ~(ixsum X Y = {})`,
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_TYPE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Is:idx->bool) (X:idx->bool) (v:idx->idx->A) (n:num) (tt:idx->num).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE (ring_carrier k) /\ FINITE S /\ ~(S = {}) /\
        ~(rh_reflection_mirror_tip IN S) /\
        FINITE Is /\ FINITE X /\ ~(X = {}) /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        0 < n /\ ~(rh_reflection_mirror_twist_words_of Is n tt = {})
        ==> &2 * (p (rh_reflection_mirror_twist_cv_type k S Is X v n tt) -
                  rh_reflection_mirror_wid k p S *
                  tr_tensor_bits (rh_reflection_mirror_twist_words_of Is n tt)) <=
            &n * rh_reflection_mirror_twist_twist_price k p S
                   (tr_schanuel_tensor_price_raw_obj k
                      (rh_reflection_mirror_twist_span_wire k S (ixsum X X)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_SYSTEMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `As:(idx->idx->A)->bool`
   (X_CHOOSE_THEN `pm:idx->(idx->idx->A)#num->(idx->idx->A)#num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `W = rh_reflection_mirror_twist_words_of Is n tt` THEN
  SUBGOAL_THEN `FINITE (W:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[rh_reflection_mirror_twist_words_of] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixpi (As:(idx->idx->A)->bool) (\a. W)) /\ ~(ixpi As (\a. W) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `w0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ixfun (As:(idx->idx->A)->bool) (\a. w0)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI];
    ALL_TAC] THEN
  ABBREV_TAC `Cs = ixpi (As:(idx->idx->A)->bool) (\a. W)` THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `ixsum X X`]
    RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(tr_schanuel_tensor_price_raw_obj (k:A ring)
        (rh_reflection_mirror_twist_span_wire k S (ixsum X X)) =
      tr_schanuel_tensor_price_obj_zero k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_reflection_mirror_twist_span_wire; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE;
      TR_BASIC_FINITE_IXSUM; RH_REFLECTION_MIRROR_TWIST_WIRE_IXSUM_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE ((As:(idx->idx->A)->bool) CROSS {j:num | j < n}) /\
    ~(As CROSS {j:num | j < n} = {}) /\
    FINITE (ixprod Cs Cs) /\ ~(ixprod Cs Cs = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; TR_BASIC_FINITE_IXPROD;
                 CROSS_EQ_EMPTY; TR_BASIC_IXPROD_EQ_EMPTY] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `(As:(idx->idx->A)->bool) CROSS {j:num | j < n}`;
                 `ixprod Cs Cs`;
                 `pm:idx->(idx->idx->A)#num->(idx->idx->A)#num`;
                 `tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (rh_reflection_mirror_twist_span_wire k S (ixsum X X))`]
    RH_REFLECTION_MIRROR_TWIST_COST_LE) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_COST_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&2 * (&(CARD (As:(idx->idx->A)->bool)) *
          p (rh_reflection_mirror_twist_cv_type k S Is X v n tt)) <=
    (p:(real^2)layout#(idx->A)->real)
      (rh_reflection_mirror_twist_twist k S (As CROSS {j:num | j < n})
         (ixprod Cs Cs) pm (rh_reflection_mirror_twist_span_wire k S (ixsum X X)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_POW;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; rh_reflection_mirror_twist_cv_type;
                   RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      RH_REFLECTION_MIRROR_TWIST_COST_TWIST_IN; rh_reflection_mirror_twist_cv_type;
      RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_bits (ixprod Cs Cs) =
    &2 * &(CARD (As:(idx->idx->A)->bool)) * tr_tensor_bits (W:idx->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_BITS_PROD; TR_TENSOR_BITS_FUN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD ((As:(idx->idx->A)->bool) CROSS {j:num | j < n})) = &(CARD As) * &n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "real_le" &&
        not (can (find_term (fun u -> try fst(dest_const u) = "real_lt"
                                      with Failure _ -> false)) (concl th))
    with Failure _ -> false))) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  EXISTS_TAC `&(CARD (As:(idx->idx->A)->bool))` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0] THEN ASM_REAL_ARITH_TAC);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_BITS_MONO = prove
 (`!(X:A->bool) Y. FINITE Y /\ X SUBSET Y /\ ~(X = {})
                   ==> tr_tensor_bits X <= tr_tensor_bits Y`,
  ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_BITS_LE_IFF; CARD_SUBSET]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_CV = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Is:idx->bool) (X:idx->bool) (v:idx->idx->A).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE (ring_carrier k) /\ FINITE S /\ ~(S = {}) /\
        ~(rh_reflection_mirror_tip IN S) /\
        FINITE Is /\ FINITE X /\ ~(X = {}) /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        ~(rh_reflection_mirror_twist_cv k S Is X v =
          tr_schanuel_tensor_price_obj_zero k)
        ==> &2 * (p (rh_reflection_mirror_twist_cv k S Is X v) -
                  rh_reflection_mirror_wid k p S * tr_tensor_bits Is) <=
            rh_reflection_mirror_twist_twist_price k p S
              (tr_schanuel_tensor_price_raw_obj k
                 (rh_reflection_mirror_twist_span_wire k S (ixsum X X)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `T0 = rh_reflection_mirror_twist_twist_price (k:A ring) p S
                     (tr_schanuel_tensor_price_raw_obj k
                        (rh_reflection_mirror_twist_span_wire k S (ixsum X X)))` THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `Is:idx->bool`; `X:idx->bool`;
                 `v:idx->idx->A`; `p:(real^2)layout#(idx->A)->real`;
                 `(&2 * ((p:(real^2)layout#(idx->A)->real)
                          (rh_reflection_mirror_twist_cv k S Is X v) -
                         rh_reflection_mirror_wid (k:A ring) p S * tr_tensor_bits Is) -
                   T0) / &4`]
    RH_REFLECTION_MIRROR_TWIST_CV_SELECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `tt:idx->num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_WIRE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_bits (rh_reflection_mirror_twist_words_of Is n tt) <=
    &n * tr_tensor_bits (Is:idx->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 TR_TENSOR_BITS_FUN)] THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_WIRE_BITS_MONO THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; rh_reflection_mirror_twist_words_of] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_wid (k:A ring) (p:(real^2)layout#(idx->A)->real) S *
    tr_tensor_bits (rh_reflection_mirror_twist_words_of Is n tt) <=
    rh_reflection_mirror_wid k p S * (&n * tr_tensor_bits (Is:idx->bool))`
  ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[rh_reflection_mirror_wid;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_MUL]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_CV_EQ_CONTROLLED = prove
 (`!(k:A ring) (S:real^2->bool) (Ms:idx->bool) (Ds:idx->bool) (v:idx->idx->A).
        FINITE S /\ FINITE Ms /\ FINITE Ds
        ==> rh_reflection_mirror_twist_cv k S Ms Ds v =
            rh_reflection_mirror_capacity_controlled k S Ms Ds v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_cv; rh_reflection_mirror_twist_tag_obj;
              rh_reflection_mirror_capacity_controlled] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\z:idx. ixpair (ixsnd z) (ixfst z)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_layout_shared; TR_TENSOR_LAYOUT_REL_PI;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
    EXISTS_TAC `\z:idx. ixpair (ixsnd z) (ixfst z)` THEN
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
    REWRITE_TAC[TR_BASIC_IXPAIR;
                rh_reflection_mirror_twist_tag]]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_NOT_NUMBER_FIELD = prove
 (`!k:A ring. FINITE (ring_carrier k) ==> ~(number_field k)`,
  REWRITE_TAC[number_field] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (IMAGE (ring_of_num (k:A ring)) (:num))` MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier (k:A ring)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_OF_NUM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FINITE_IMAGE_INJ_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ; IN_UNIV] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM INFINITE; num_INFINITE]]);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_BITS_SUM = prove
 (`!X. FINITE X /\ ~(X = {})
       ==> tr_tensor_bits (ixsum X X) = &1 + tr_tensor_bits X`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_BITS_EQ; TR_BASIC_CARD_IXSUM; TR_BASIC_FINITE_IXSUM;
    RH_REFLECTION_MIRROR_TWIST_WIRE_IXSUM_NE; GSYM REAL_OF_NUM_ADD; REAL_ARITH `x + x = &2 * x`;
    LOG_MUL; REAL_ARITH `&0 < &2`; REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0] THEN
  MP_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN CONV_TAC REAL_FIELD);;

let RH_REFLECTION_MIRROR_TWIST_WIRE_PRICE = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real)
    (D:idx->bool).
        FINITE (ring_carrier k) /\ rh_reflection_mirror_controls S /\
        tr_schanuel_tensor_price_is_price k p /\
        (!a b. tr_schanuel_tensor_price_price_d k p a b = dist(a,b)) /\
        FINITE D /\ ~(D = {})
        ==> rh_reflection_mirror_twist_twist_price k p S
              (tr_schanuel_tensor_price_raw_obj k
                 (rh_reflection_mirror_twist_span_wire k S D)) =
            &2 * tr_tensor_bits D`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN
   `FINITE (S:real^2->bool) /\ ~(S = {}) /\ ~(rh_reflection_mirror_tip IN S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_CONTROLS_TIP_NOT_MEM; rh_reflection_mirror_controls];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LAWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_WIRE_UPPER];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REWRITE_RULE[REAL_LE_LT] (ISPEC `D:idx->bool` TR_TENSOR_BITS_NONNEG)) THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_WIRE_NONNEG;
      RH_REFLECTION_MIRROR_TWIST_WIRE_SPAN]] THEN
  ABBREV_TAC
   `r = rh_reflection_mirror_twist_twist_price (k:A ring) p S
          (tr_schanuel_tensor_price_raw_obj k
             (rh_reflection_mirror_twist_span_wire k S D)) /
        tr_tensor_bits (D:idx->bool)` THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_twist_twist_price (k:A ring) p S
      (tr_schanuel_tensor_price_raw_obj k
         (rh_reflection_mirror_twist_span_wire k S D)) =
    r * tr_tensor_bits (D:idx->bool)`
  SUBST1_TAC THENL
   [EXPAND_TAC "r" THEN UNDISCH_TAC `&0 < tr_tensor_bits (D:idx->bool)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `e = (&2 - r) / &4` THEN
  SUBGOAL_THEN `&0 < e /\ &0 < &2 * (&1 - e) - r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `bound = ((&1 + tr_tensor_bits (D:idx->bool)) * r) / (&2 * (&1 - e) - r)` THEN
  MP_TAC(SPEC `&2 rpow bound` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPECL
    [`k:A ring`; `S:real^2->bool`; `p:(real^2)layout#(idx->A)->real`; `e:real`;
     `N + 1`]
    RH_REFLECTION_MIRROR_CAPACITY_CONTROLLED_VECTORS) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_WIRE_NOT_NUMBER_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ms:idx->bool` (X_CHOOSE_THEN `Ds:idx->bool`
    (X_CHOOSE_THEN `v:idx->idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(&1 + tr_tensor_bits (D:idx->bool)) * r <
    tr_tensor_bits (Ds:idx->bool) * (&2 * (&1 - e) - r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LDIV_EQ; REAL_NOT_LE; TR_TENSOR_BITS_LE_IFF];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_WIRE_CV_EQ_CONTROLLED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `Ms:idx->bool`; `Ds:idx->bool`; `v:idx->idx->A`]
    RH_REFLECTION_MIRROR_TWIST_WIRE_CV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `rh_reflection_mirror_twist_twist_price (k:A ring) p S`;
                 `D:idx->bool`; `ixsum (Ds:idx->bool) Ds`]
    RH_REFLECTION_MIRROR_TWIST_WIRE_COMPARE) THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_WIRE_BITS_SUM; TR_BASIC_FINITE_IXSUM;
    RH_REFLECTION_MIRROR_TWIST_WIRE_IXSUM_NE]);;
