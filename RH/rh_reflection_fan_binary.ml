(* ========================================================================= *)
(* The binary split (the exact split lemma of the ERH paper). Fix a lattice  *)
(* pad with efficient alphabets (RH/rh_reflection_fan_pad.ml); against any   *)
(* context copy the two pieces out to A = U sup wall Q v and                 *)
(* B = U sup wall Q (-v): the fresh label itself on the vertices of A, the   *)
(* tag of the reduced second piece on the vertices of B. The lower bound of  *)
(* the price increment is the two-share read in the pad group (one           *)
(* direction of the binary baseline formula, from the diagonal); the upper   *)
(* bound starts with a diagonal on A and reveals the second piece, already   *)
(* available on the old cell. This is a birth by the fresh criterion,        *)
(* uniformly in the old cell and the context, for all Q beyond a constant.   *)
(*                                                                           *)
(*   RH_FAN_BINARY           binary splits are available for all Q beyond    *)
(*                           a constant                                      *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_fan_splitting.ml: K = Q, signals of      *)
(* integers, and the binary split is rh_fan_binary Q A B kty lty with the    *)
(* phantom cold price types (:K) and (:L) of rh_birth_can. The theorem is    *)
(* polymorphic in the two phantom types and the constant C may depend on     *)
(* them in form only (the pad constant of RH_FAN_PADS_EXIST does not). The   *)
(* vector v is v:real^2 with ~(v = vec 0); the walls are rh_fan_wall Q v     *)
(* and rh_fan_wall Q (--v). The gadget is the definition                     *)
(* rh_fan_binary_gadget D Av Bv rep tag x; the lemmas of the proof are       *)
(* RH_FAN_BINARY_... (among them _ZERO_SHARES, _GADGET_REL,                  *)
(* _READ_LE_GADGET, _DIAGONAL_LE_READ, _BASELINE, _COMBINE, _LOWER and       *)
(* _UPPER).                                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_reflection_fan_wall.ml";;
needs "RH/rh_reflection_fan_pad.ml";;
needs "RH/rh_label_mask_convexity.ml";;
needs "RH/rh_label_reveal.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: numerics, the gadget, lower and upper bounds.           *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_BINARY_POW_LEMMA = prove
 (`!Q. &10000 <= Q
       ==> &9 / Q pow 190 * Q pow 6 + (&8 * Q pow 210) * (&1 / Q pow 496) <=
           &1 / Q pow 160`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `t = inv(Q:real)` THEN
  SUBGOAL_THEN `&0 < t /\ t <= inv(&10000)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_LE_INV2];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q = inv t` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_POW_INV; REAL_INV_INV; REAL_MUL_LID] THEN
  SUBGOAL_THEN `~(t pow 6 = &0) /\ ~(t pow 210 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&9 * t pow 190) * inv(t pow 6) = &9 * t pow 160 * t pow 24 /\
    (&8 * inv(t pow 210)) * t pow 496 = &8 * t pow 160 * t pow 126`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(t pow 6 = &0)` THEN CONV_TAC REAL_FIELD;
      UNDISCH_TAC `~(t pow 210 = &0)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `t pow 24 <= t pow 1 /\ t pow 126 <= t pow 1` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&9 * t pow 24 + &8 * t pow 126 <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t pow 160`; `&9 * t pow 24 + &8 * t pow 126`; `&1`]
           REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;
let RH_FAN_BINARY_COMBINE = prove
 (`!Q u a b j g hh.
        &10000 <= Q /\ u <= b /\ b - u <= &8 * Q pow 210 /\
        a + b - u - j <= &9 / Q pow 190 /\
        &0 <= g /\ g <= Q pow 6 /\ hh <= g + &1 / Q pow 496
        ==> a * g + (b - u) * hh <= j * g + &1 / Q pow 160`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a + b - u - j) * g <= &9 / Q pow 190 * Q pow 6`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&9 / Q pow 190 * g` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b - u) * (hh - g) <= (&8 * Q pow 210) * (&1 / Q pow 496)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(b - u) * (&1 / Q pow 496)` THEN ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_DIV;
      REAL_POW_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_FAN_BINARY_POW_LEMMA]);;
let rh_fan_binary_gadget = new_definition
 `rh_fan_binary_gadget (D:idx->bool) (Av:real^2->bool) (Bv:real^2->bool)
                       (rep:idx->int) (tag:int->idx) (x:idx->int) =
    rh_view_sup (rh_view_copies D Av ixsnd)
                (rh_view_copies D Bv (\z. tag (x (ixfst z) - rep (ixsnd z))))`;;

let RH_FAN_BINARY_GADGET_REL = prove
 (`!(D:idx->bool) Av Bv rep tag (x:idx->int).
        FINITE Av /\ FINITE Bv
        ==> rh_view_carrier (rh_fan_binary_gadget D Av Bv rep tag x) = D /\
            !t a b. rh_view_rel (rh_fan_binary_gadget D Av Bv rep tag x) t a b <=>
                    a IN D /\ b IN D /\
                    (t IN Av ==> ixsnd a = ixsnd b) /\
                    (t IN Bv ==> tag (x (ixfst a) - rep (ixsnd a)) =
                                 tag (x (ixfst b) - rep (ixsnd b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_fan_binary_gadget; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES;
               INTER_IDEMPOT] THEN
  SMT_TAC[]);;

let RH_FAN_BINARY_SUM2 = prove
 (`!(G:idx group) (f:num->idx).
        abelian_group G /\ f 0 IN group_carrier G /\ f 1 IN group_carrier G
        ==> group_sum G {0,1} f = group_mul G (f 0) (f 1)`,
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING; IN_SING; ARITH_EQ;
    GROUP_SUM_SING]);;
let RH_FAN_BINARY_ZERO_SHARES = prove
 (`!(G:idx group) g.
        abelian_group G /\ g IN group_carrier G
        ==> ixpair ixunit
              (ixfun {0,1} (\i:num. if i = 0 then g else group_inv G g)) IN
            rh_shares {0,1} G {ixunit} (\e. group_id G) /\
            rh_shares_base
              (ixpair ixunit
                 (ixfun {0,1} (\i:num. if i = 0 then g else group_inv G g))) =
            ixunit /\
            rh_shares_part {0,1}
              (ixpair ixunit
                 (ixfun {0,1} (\i:num. if i = 0 then g else group_inv G g))) 0 =
            g /\
            rh_shares_part {0,1}
              (ixpair ixunit
                 (ixfun {0,1} (\i:num. if i = 0 then g else group_inv G g))) 1 =
            group_inv G g`,
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; RH_SHARES_IN; rh_shares_base; rh_shares_part;
    TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; GROUP_INV; RH_FAN_BINARY_SUM2; GROUP_MUL_RINV;
    TR_BASIC_IXFUN_EQ]);;
let RH_FAN_BINARY_DIAGONAL_LE_READ = prove
 (`!(G:idx group) (Av:real^2->bool) Bv Vab.
        abelian_group G /\ FINITE Av /\ FINITE Bv /\ FINITE Vab /\
        Vab SUBSET Av UNION Bv
        ==> rh_view_le (rh_view_copies (group_carrier G) Vab (\g. g))
              (rh_view_comap (group_carrier G)
                 (rh_view_read {0,1} G (rh_view_bot {ixunit}) (\e. group_id G)
                    (\i:num. if i = 0 then Av else Bv))
                 (\g. ixpair ixunit
                        (ixfun {0,1}
                           (\i:num. if i = 0 then g else group_inv G g))))`,
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; RH_VIEW_LE_DEF; RH_VIEW_REL_COPIES; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_READ; RH_FAN_BINARY_ZERO_SHARES; GROUP_INV_EQ]);;
let RH_FAN_BINARY_SECOND = prove
 (`!Q h (G:idx group) H red rep tag (E:idx->bool) (x:idx->int) z.
        rh_fan_pad Q h G H red rep tag /\
        z IN rh_shares {0,1} G E (\e. red (x e))
        ==> rh_shares_part {0,1} z 1 =
            red (x (rh_shares_base z) - rep (rh_shares_part {0,1} z 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_fan_pad] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {0,1}` ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MATCH_MP RH_SHARES_IN
    (ASSUME `FINITE {0,1}`)]) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ABBREV_TAC `p0 = rh_shares_part {0,1} z 0` THEN
  ABBREV_TAC `p1 = rh_shares_part {0,1} z 1` THEN
  ABBREV_TAC `b = rh_shares_base z` THEN
  SUBGOAL_THEN `(p0:idx) IN group_carrier (G:idx group) /\ (p1:idx) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_FAN_BINARY_SUM2; INT_SUB; INTEGER_GROUP; GROUP_HOMOMORPHISM_MUL;
    GROUP_HOMOMORPHISM_INV; abelian_group; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
    GROUP_MUL_RID]);;
let RH_FAN_BINARY_READ_LE_GADGET = prove
 (`!(V:(real^2)view) Q h (G:idx group) H red rep tag (x:idx->int) Av Bv.
        rh_fan_pad Q h G H red rep tag /\ FINITE Av /\ FINITE Bv /\
        (!e. e IN rh_view_carrier V ==> rh_width_le (x e) h)
        ==> rh_view_le
              (rh_view_read {0,1} G V (\e. red (x e))
                 (\i:num. if i = 0 then Av else Bv))
              (rh_view_center
                 (rh_view_comap
                    (rh_shares {0,1} G (rh_view_carrier V) (\e. red (x e)))
                    (rh_view_sup
                       (rh_view_comap
                          (ixprod (rh_view_carrier V) (group_carrier G)) V ixfst)
                       (rh_fan_binary_gadget
                          (ixprod (rh_view_carrier V) (group_carrier G))
                          Av Bv rep tag x))
                    (\z. ixpair (rh_shares_base z) (rh_shares_part {0,1} z 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {0,1} /\
                (!i:num. i IN {0,1}
                         ==> FINITE (if i = 0 then (Av:real^2->bool) else Bv))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP;
               RH_VIEW_REL_SUP; RH_FAN_BINARY_GADGET_REL; RH_VIEW_REL_READ;
               TR_BASIC_IXPAIR] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `z:idx`; `z':idx`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN rh_shares {0,1} G (rh_view_carrier V)
               (\e. (red:int->idx) ((x:idx->int) e))
        ==> rh_shares_base w IN rh_view_carrier (V:(real^2)view) /\
            rh_shares_part {0,1} w 0 IN group_carrier G /\
            rh_shares_part {0,1} w 1 =
            red (x (rh_shares_base w) - (rep:idx->int) (rh_shares_part {0,1} w 0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Q:real`; `h:real`; `G:idx group`; `H:idx->bool`;
                   `red:int->idx`; `rep:idx->int`; `tag:int->idx`;
                   `rh_view_carrier (V:(real^2)view)`; `x:idx->int`; `w:idx`]
           RH_FAN_BINARY_SECOND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `w IN rh_shares {0,1} G (rh_view_carrier (V:(real^2)view))
                   (\e. (red:int->idx) ((x:idx->int) e))` THEN
    ASM_SIMP_TAC[RH_SHARES_IN; IN_INSERT];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_fan_pad]);;
let RH_FAN_BINARY_PRICE_FACTS = prove
 (`!(k:A ring) P.
        rh_cold_price k P
        ==> rh_plane_price k (rh_triv_av k) P /\ rh_flex_price k (rh_triv_av k) P`,
  SIMP_TAC[rh_cold_price; rh_plane_price; rh_price]);;

let RH_FAN_BINARY_PAD_FACTS = prove
 (`!Q h (G:idx group) H red rep tag.
        rh_fan_pad Q h G H red rep tag
        ==> abelian_group G /\ FINITE (group_carrier G) /\
            ~(group_carrier G = {}) /\ FINITE H /\ (!x. tag x IN H) /\
            (!n. red n IN group_carrier G) /\
            &1 <= &(CARD (group_carrier G)) /\
            lib_rlog (&(CARD (group_carrier G))) =
            log (&(CARD (group_carrier G))) /\
            &0 <= log (&(CARD (group_carrier G)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_fan_pad] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(group_carrier (G:idx group) = {})` ASSUME_TAC THENL
   [MESON_TAC[GROUP_ID; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(CARD (group_carrier (G:idx group)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[INTEGER_GROUP; SUBSET; FORALL_IN_IMAGE; IN_UNIV];
    MATCH_MP_TAC LIB_RLOG_POS THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]]);;
let RH_FAN_BINARY_CARRIERS = prove
 (`!(V:(real^2)view) (G:idx group) (red:int->idx) (x:idx->int)
    (Av:real^2->bool) Bv rep tag (s:num->real^2->bool).
        FINITE (rh_view_carrier V) /\ FINITE (group_carrier G) /\
        FINITE Av /\ FINITE Bv /\ (!i. i IN {0,1} ==> FINITE (s i))
        ==> rh_view_carrier
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (rh_fan_binary_gadget
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    Av Bv rep tag x)) =
            ixprod (rh_view_carrier V) (group_carrier G) /\
            rh_view_carrier (rh_view_read {0,1} G V (\e. red (x e)) s) =
            rh_shares {0,1} G (rh_view_carrier V) (\e. red (x e)) /\
            FINITE (rh_shares {0,1} G (rh_view_carrier V) (\e. red (x e))) /\
            (!z. z IN rh_shares {0,1} G (rh_view_carrier V) (\e. red (x e))
                 ==> ixpair (rh_shares_base z) (rh_shares_part {0,1} z 0) IN
                     ixprod (rh_view_carrier V) (group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {0,1}` ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_FAN_BINARY_GADGET_REL] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[RH_VIEW_REL_READ];
    MATCH_MP_TAC RH_SHARES_FINITE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:idx` THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I
      [MATCH_MP RH_SHARES_IN (ASSUME `FINITE {0,1}`)]) THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD]]);;

(* The baseline of the two-share read on the vertices of two cells is at     *)
(* least the width of their hull times the logarithm of the group order.     *)
let RH_FAN_BINARY_BASELINE = prove
 (`!(k:A ring) P (G:idx group) Ac Bc.
        rh_cold_price k P /\ abelian_group G /\ FINITE (group_carrier G) /\
        rh_cell Ac /\ rh_cell Bc
        ==> rh_cell_width (rh_cell_sup Ac Bc) *
            lib_rlog (&(CARD (group_carrier G))) <=
            rh_price_baseline k P {0,1} G
              (\i. if i = 0 then rh_cell_vertices Ac else rh_cell_vertices Bc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PRICE_FACTS) THEN
  ABBREV_TAC `Av = rh_cell_vertices (Ac:real^2->bool)` THEN
  ABBREV_TAC `Bv = rh_cell_vertices (Bc:real^2->bool)` THEN
  ABBREV_TAC `Vab = rh_cell_vertices (rh_cell_sup Ac Bc:real^2->bool)` THEN
  SUBGOAL_THEN `FINITE (Av:real^2->bool) /\ FINITE (Bv:real^2->bool) /\
                FINITE (Vab:real^2->bool) /\ Vab SUBSET Av UNION Bv`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CELL_SUP; RH_CELL_FINITE_VERTICES; RH_CELL_VERTICES_SUP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `s = \i:num. if i = 0 then (Av:real^2->bool) else Bv` THEN
  SUBGOAL_THEN `FINITE {0,1} /\
                (!i:num. i IN {0,1} ==> FINITE ((s:num->real^2->bool) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) (P:plane_price)
      (rh_view_copies (group_carrier (G:idx group)) (Vab:real^2->bool) (\x. x)) =
    rh_cell_width (rh_cell_sup Ac Bc) * lib_rlog (&(CARD (group_carrier G)))`
  (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[RH_PRICE_CENTER_COPIES_WIDTH; RH_CELL_HULL_VERTICES; RH_CELL_SUP];
    ALL_TAC] THEN
  ABBREV_TAC `zs = \g. ixpair ixunit
                   (ixfun {0,1} (\i:num. if i = 0 then g else group_inv G g))` THEN
  ABBREV_TAC `R0 = rh_view_read {0,1} G (rh_view_bot {ixunit})
                     (\e. group_id G) (s:num->real^2->bool)` THEN
  SUBGOAL_THEN
   `rh_view_carrier (R0:(real^2)view) =
    rh_shares {0,1} G {ixunit} (\e. group_id G) /\
    FINITE (rh_view_carrier R0) /\
    (!g. g IN group_carrier G ==> (zs:idx->idx) g IN rh_view_carrier R0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_BOT; RH_SHARES_FINITE; FINITE_SING;
     RH_FAN_BINARY_ZERO_SHARES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_price_baseline] THEN
  TRANS_TAC REAL_LE_TRANS
   `rh_price_center (k:A ring) (P:plane_price)
      (rh_view_comap (group_carrier (G:idx group)) (R0:(real^2)view) zs)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_CENTER_MONO THEN
    EXISTS_TAC `rh_triv_av (k:A ring)` THEN
    ASM_SIMP_TAC[RH_VIEW_REL_COPIES; RH_VIEW_REL_COMAP] THEN
    ASM_SMT_TAC[RH_FAN_BINARY_DIAGONAL_LE_READ];
    ASM_SIMP_TAC[RH_PRICE_CENTER_COMAP_LE]]);;

let RH_FAN_BINARY_LOWER = prove
 (`!(k:A ring) P (V:(real^2)view) Q h (G:idx group) H red rep tag
    (x:idx->int) Ac Bc.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_fan_pad Q h G H red rep tag /\
        (!e. e IN rh_view_carrier V ==> rh_width_le (x e) h) /\
        rh_cell Ac /\ rh_cell Bc
        ==> rh_cell_width (rh_cell_sup Ac Bc) *
            lib_rlog (&(CARD (group_carrier G))) <=
            rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (rh_fan_binary_gadget
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)) -
            rh_price_center k P V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PRICE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PAD_FACTS) THEN
  MP_TAC(SPEC_ALL RH_FAN_BINARY_BASELINE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Av = rh_cell_vertices (Ac:real^2->bool)` THEN
  ABBREV_TAC `Bv = rh_cell_vertices (Bc:real^2->bool)` THEN
  SUBGOAL_THEN `FINITE (Av:real^2->bool) /\ FINITE (Bv:real^2->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CELL_FINITE_VERTICES]; ALL_TAC] THEN
  ABBREV_TAC `s = \i:num. if i = 0 then (Av:real^2->bool) else Bv` THEN
  SUBGOAL_THEN `FINITE {0,1} /\ ~({0,1} = {}) /\
                (!i:num. i IN {0,1} ==> FINITE ((s:num->real^2->bool) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `D = ixprod (rh_view_carrier (V:(real^2)view)) (group_carrier G)` THEN
  SUBGOAL_THEN `FINITE (D:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_baseline (k:A ring) (P:plane_price)
      {0,1} (G:idx group) (s:num->real^2->bool) <=
    rh_price_center k P
      (rh_view_read {0,1} G V (\e. (red:int->idx) ((x:idx->int) e)) s) -
    rh_price_center k P V`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_COLD_PRICE_MASK_COST_NONNEG; rh_price_mask_cost];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_FAN_BINARY_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) (P:plane_price)
      (rh_view_read {0,1} G (V:(real^2)view)
         (\e. (red:int->idx) ((x:idx->int) e)) s) <=
    rh_price_center k P
      (rh_view_sup (rh_view_comap D V ixfst)
         (rh_fan_binary_gadget D Av Bv rep tag x))`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_price_center (k:A ring) (P:plane_price)
      (rh_view_center (rh_view_comap (rh_shares {0,1} G (rh_view_carrier (V:(real^2)view)) (\e.
      (red:int->idx) ((x:idx->int) e))) (rh_view_sup (rh_view_comap D V ixfst)
      (rh_fan_binary_gadget D Av Bv rep tag x)) (\z. ixpair (rh_shares_base z) (rh_shares_part
      {0,1} z 0))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_PRICE_CENTER_MONO THEN
      EXISTS_TAC `rh_triv_av (k:A ring)` THEN
      ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP] THEN
      ASM_SMT_TAC[RH_FAN_BINARY_READ_LE_GADGET];
      ASM_SIMP_TAC[RH_PRICE_CENTER_CENTER; RH_PRICE_CENTER_COMAP_LE]];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;
let RH_FAN_BINARY_SUP_RIGHT = prove
 (`!U B:real^2->bool. rh_cell B /\ U SUBSET B ==> rh_cell_sup U B = B`,
  ASM_SMT_TAC[RH_CELL_SUP_LE; RH_CELL_LE_SUP]);;

let RH_FAN_BINARY_PROD_EQ = prove
 (`!(V:(real^2)view) (G:idx group) Av Bv rep tag (x:idx->int).
        FINITE Av /\ FINITE Bv
        ==> rh_view_sup
              (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                 V ixfst)
              (rh_fan_binary_gadget
                 (ixprod (rh_view_carrier V) (group_carrier G))
                 Av Bv rep tag x) =
            rh_view_sup
              (rh_view_prod V (rh_view_copies (group_carrier G) Av (\g. g)))
              (rh_view_copies (ixprod (rh_view_carrier V) (group_carrier G)) Bv
                 (\z. tag (x (ixfst z) - rep (ixsnd z))))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_FAN_BINARY_GADGET_REL;
    RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND]);;
let RH_FAN_BINARY_HOLDS_TAG = prove
 (`!(V:(real^2)view) (G:idx group) (rep:idx->int) (tag:int->idx) (x:idx->int) U Ac.
        rh_cell U /\ rh_cell Ac /\ U SUBSET Ac /\
        rh_view_holds_on (rh_view_center V) U x
        ==> rh_view_holds_on
              (rh_view_center
                 (rh_view_prod V
                    (rh_view_copies (group_carrier G) (rh_cell_vertices Ac)
                       (\g. g))))
              U (\z. tag (x (ixfst z) - rep (ixsnd z)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W0 = rh_view_prod (V:(real^2)view)
                     (rh_view_copies (group_carrier (G:idx group))
                        (rh_cell_vertices Ac) (\g. g))` THEN
  SUBGOAL_THEN `rh_view_holds_on (rh_view_center W0) Ac (ixsnd:idx->idx)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `Ac = rh_cell_hull (rh_cell_vertices (Ac:real^2->bool))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RH_CELL_HULL_VERTICES]; ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_HOLDS_ON_OF_COPIES THEN
    EXISTS_TAC `rh_view_carrier (W0:(real^2)view)` THEN
    ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_CENTER; RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES;
      RH_CELL_FINITE_VERTICES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_holds_on (rh_view_center W0) U (\z. (x:idx->int) (ixfst z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL THEN
    EXISTS_TAC `rh_view_center (V:(real^2)view)` THEN ASM_SMT_TAC[RH_VIEW_LE_DEF;
      RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_view_center (W0:(real^2)view)`; `U:real^2->bool`;
                 `\z. (x:idx->int) (ixfst z)`; `ixsnd:idx->idx`;
                 `\a g. (tag:int->idx) (a - (rep:idx->int) g)`]
         RH_VIEW_HOLDS_ON_MAP2) THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_SUBSET]);;
let RH_FAN_BINARY_UPPER = prove
 (`!(k:A ring) P (V:(real^2)view) Q h (G:idx group) H red rep tag
    (x:idx->int) U Ac Bc.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_fan_pad Q h G H red rep tag /\
        rh_cell U /\ rh_cell Ac /\ rh_cell Bc /\ U SUBSET Ac /\ U SUBSET Bc /\
        rh_view_holds_on (rh_view_center V) U x
        ==> rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (rh_fan_binary_gadget
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)) -
            rh_price_center k P V <=
            rh_cell_width Ac * lib_rlog (&(CARD (group_carrier G))) +
            (rh_cell_width Bc - rh_cell_width U) * lib_rlog (&(CARD H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PRICE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PAD_FACTS) THEN
  ASM_SIMP_TAC[RH_FAN_BINARY_PROD_EQ; RH_CELL_FINITE_VERTICES] THEN
  SUBGOAL_THEN
   `rh_price_center (k:A ring) (P:plane_price)
      (rh_view_prod (V:(real^2)view)
         (rh_view_copies (group_carrier (G:idx group)) (rh_cell_vertices Ac)
            (\g. g))) =
    rh_price_center k P V +
    rh_cell_width Ac * lib_rlog (&(CARD (group_carrier G)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_CENTER_PROD; RH_VIEW_REL_COPIES; RH_CELL_FINITE_VERTICES;
      RH_PRICE_CENTER_COPIES_WIDTH; RH_CELL_HULL_VERTICES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `rh_view_prod (V:(real^2)view)
                    (rh_view_copies (group_carrier (G:idx group))
                       (rh_cell_vertices Ac) (\g. g))`;
                 `\z. (tag:int->idx) ((x:idx->int) (ixfst z) -
                                      (rep:idx->int) (ixsnd z))`;
                 `H:idx->bool`; `U:real^2->bool`;
                 `rh_cell_vertices (Bc:real^2->bool)`]
         RH_PRICE_CENTER_REVEAL_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; RH_VIEW_REL_PROD;
      RH_VIEW_REL_COPIES; RH_CELL_FINITE_VERTICES; RH_FAN_BINARY_HOLDS_TAG];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CELL_HULL_VERTICES; RH_FAN_BINARY_SUP_RIGHT; RH_VIEW_REL_PROD;
    RH_VIEW_REL_COPIES; RH_CELL_FINITE_VERTICES]);;
let RH_FAN_BINARY_INCREMENT = prove
 (`!(k:A ring) P (V:(real^2)view) Q h (G:idx group) H red rep tag
    (x:idx->int) U (v:real^2).
        &10000 <= Q /\ ~(v = vec 0) /\
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_fan_pad Q h G H red rep tag /\
        (!e. e IN rh_view_carrier V ==> rh_width_le (x e) h) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (rh_fan_binary_gadget
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q v)))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q (--v))))
                    rep tag x)) -
            rh_price_center k P V IN
            real_interval
             [rh_cell_width
                (rh_cell_sup (rh_cell_sup U (rh_fan_wall Q v))
                             (rh_cell_sup U (rh_fan_wall Q (--v)))) *
              lib_rlog (&(CARD (group_carrier G))),
              rh_cell_width
                (rh_cell_sup (rh_cell_sup U (rh_fan_wall Q v))
                             (rh_cell_sup U (rh_fan_wall Q (--v)))) *
              lib_rlog (&(CARD (group_carrier G))) + &1 / Q pow 160]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PAD_FACTS) THEN
  ABBREV_TAC `Ac = rh_cell_sup U (rh_fan_wall Q (v:real^2))` THEN
  ABBREV_TAC `Bc = rh_cell_sup U (rh_fan_wall Q (--(v:real^2)))` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FAN_BINARY_LOWER; RH_CELL_SUP; RH_FAN_WALL_CELL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_cell_width (Ac:real^2->bool) * lib_rlog (&(CARD (group_carrier
    (G:idx group)))) + (rh_cell_width (Bc:real^2->bool) - rh_cell_width (U:real^2->bool)) *
    lib_rlog (&(CARD (H:idx->bool)))` THEN
  ASM_SMT_TAC[RH_FAN_BINARY_UPPER; RH_FAN_BINARY_COMBINE; rh_fan_pad; LIB_RLOG_POS; CARD_EQ_0;
    RH_CELL_WIDTH_MONO; RH_FAN_WALL_WIDTH;
    VECTOR_NEG_EQ_0; RH_FAN_WALL_DEFECT; RH_CELL_SUP; RH_FAN_WALL_CELL; RH_CELL_LE_SUP]);;
let RH_FAN_BINARY_GADGET_COMAP = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (G:idx group) (f:idx->idx) Av Bv
    rep tag (x:idx->int).
        FINITE Av /\ FINITE Bv /\
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_view_carrier S)
        ==> rh_view_comap (ixprod (rh_view_carrier Tv) (group_carrier G))
              (rh_fan_binary_gadget
                 (ixprod (rh_view_carrier S) (group_carrier G))
                 Av Bv rep tag x)
              (\z. ixpair (f (ixfst z)) (ixsnd z)) =
            rh_fan_binary_gadget (ixprod (rh_view_carrier Tv) (group_carrier G))
              Av Bv rep tag (\e. x (f e))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_FAN_BINARY_GADGET_REL; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND]);;

let RH_FAN_BINARY_HOLDS_FRESH = prove
 (`!Q h (G:idx group) H red rep tag (S:(real^2)view) (x:idx->int) Ac Bc.
        rh_fan_pad Q h G H red rep tag /\ rh_cell Ac /\ rh_cell Bc /\
        (!e. e IN rh_view_carrier S ==> rh_width_le (x e) h)
        ==> rh_view_holds_on
              (rh_view_center
                 (rh_birth_state_fresh S (group_carrier G)
                    (rh_fan_binary_gadget
                       (ixprod (rh_view_carrier S) (group_carrier G))
                       (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)))
              Ac (\z. rep (ixsnd z)) /\
            rh_view_holds_on
              (rh_view_center
                 (rh_birth_state_fresh S (group_carrier G)
                    (rh_fan_binary_gadget
                       (ixprod (rh_view_carrier S) (group_carrier G))
                       (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)))
              Bc (\z. x (ixfst z) - rep (ixsnd z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `Ac = rh_cell_hull (rh_cell_vertices (Ac:real^2->bool))`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [ASM_SIMP_TAC[RH_CELL_HULL_VERTICES]; ALL_TAC];
    SUBGOAL_THEN `Bc = rh_cell_hull (rh_cell_vertices (Bc:real^2->bool))`
    (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [ASM_SIMP_TAC[RH_CELL_HULL_VERTICES]; ALL_TAC]] THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_ON_OF_COPIES THEN
  EXISTS_TAC `ixprod (rh_view_carrier (S:(real^2)view)) (group_carrier (G:idx group))` THEN
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_CENTER; RH_BIRTH_OPS_FRESH_REL;
    RH_FAN_BINARY_GADGET_REL; RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND; rh_fan_pad;
    RH_CELL_FINITE_VERTICES]);;

let RH_FAN_BINARY_INCREMENT_ALL = prove
 (`!(kty:K->bool) (Tv:(real^2)view) Q h (G:idx group) H red rep tag
    (x:idx->int) U (v:real^2).
        &10000 <= Q /\ ~(v = vec 0) /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        rh_fan_pad Q h G H red rep tag /\
        (!e. e IN rh_view_carrier Tv ==> rh_width_le (x e) h) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center Tv) U x
        ==> rh_birth_increment Tv
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier Tv) (group_carrier G))
                    Tv ixfst)
                 (rh_fan_binary_gadget
                    (ixprod (rh_view_carrier Tv) (group_carrier G))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q v)))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q (--v))))
                    rep tag x))
              (rh_cell_width
                 (rh_cell_sup (rh_cell_sup U (rh_fan_wall Q v))
                              (rh_cell_sup U (rh_fan_wall Q (--v)))) *
               lib_rlog (&(CARD (group_carrier G))))
              (&1 / Q pow 160) kty`,
  ASM_SMT_TAC[rh_birth_increment; RH_FAN_BINARY_INCREMENT]);;

(* ------------------------------------------------------------------------- *)
(* Uniform availability of binary splits beyond a constant.                  *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_BINARY = prove
 (`!(kty:K->bool) (lty:L->bool).
        ?C. !Q. C <= Q
                ==> !v:real^2.
                        ~(v = vec 0)
                        ==> rh_fan_binary Q (rh_fan_wall Q v)
                                            (rh_fan_wall Q (--v)) kty lty`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `C0:real` RH_FAN_PADS_EXIST THEN
  EXISTS_TAC `max (&10000) C0` THEN
  X_GEN_TAC `Q:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_fan_binary] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Q:real`; `h:real`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  ABBREV_TAC `Ac = rh_cell_sup U (rh_fan_wall Q (v:real^2))` THEN
  ABBREV_TAC `Bc = rh_cell_sup U (rh_fan_wall Q (--(v:real^2)))` THEN
  SUBGOAL_THEN `rh_cell (Ac:real^2->bool) /\ rh_cell (Bc:real^2->bool) /\
                (U:real^2->bool) SUBSET Ac /\ U SUBSET Bc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ac"; "Bc"] THEN
    ASM_SIMP_TAC[RH_CELL_SUP; RH_FAN_WALL_CELL; RH_CELL_LE_SUP];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PAD_FACTS) THEN
  ABBREV_TAC `Vg = rh_fan_binary_gadget
                     (ixprod (rh_view_carrier (S:(real^2)view))
                             (group_carrier (G:idx group)))
                     (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag
                     (x:idx->int)` THEN
  SUBGOAL_THEN `rh_view_carrier (Vg:(real^2)view) =
                ixprod (rh_view_carrier (S:(real^2)view)) (group_carrier (G:idx group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Vg" THEN
    ASM_SIMP_TAC[RH_FAN_BINARY_GADGET_REL; RH_CELL_FINITE_VERTICES];
    ALL_TAC] THEN
  REWRITE_TAC[rh_birth_can] THEN
  EXISTS_TAC `rh_birth_state_fresh (S:(real^2)view) (group_carrier (G:idx group)) Vg` THEN
  EXISTS_TAC `ixfst:idx->idx` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_birth_born; RH_BIRTH_STATE_FRESH; RH_BIRTH_HOM_FRESH;
      RH_BIRTH_HOM_SURJECTIVE_FRESH] THEN
    EXISTS_TAC `rh_cell_width (rh_cell_sup Ac Bc:real^2->bool) *
                lib_rlog (&(CARD (group_carrier (G:idx group))))` THEN
    MATCH_MP_TAC RH_BIRTH_NOMINAL_FRESH THEN ASM_SIMP_TAC[] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_birth_state; rh_birth_hom] THEN STRIP_TAC THEN
    EXPAND_TAC "Vg" THEN
    ASM_SIMP_TAC[RH_FAN_BINARY_GADGET_COMAP; RH_CELL_FINITE_VERTICES] THEN
    REWRITE_TAC[GSYM(ASSUME `lib_rlog (&(CARD (group_carrier (G:idx group)))) =
                             log (&(CARD (group_carrier G)))`)] THEN
    MAP_EVERY EXPAND_TAC ["Ac"; "Bc"] THEN
    CONJ_TAC THEN MATCH_MP_TAC RH_FAN_BINARY_INCREMENT_ALL THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `H:idx->bool`; `red:int->idx`] THEN
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PULL; RH_VIEW_REL_CENTER];
    EXISTS_TAC `\z:idx. ((rep:idx->int) (ixsnd z),
                         (x:idx->int) (ixfst z) - rep (ixsnd z))` THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_birth_hom; o_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_FAN_BINARY_HOLDS_FRESH) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o
      SPECL [`rh_view_center (U':(real^2)view)`; `g:idx->idx`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_VIEW_HOLDS_ON_PULL))) THEN
    ASM_SMT_TAC[RH_VIEW_REL_CENTER; rh_fan_pad;
      RH_BIRTH_OPS_FRESH_CARRIER; TR_BASIC_IXPROD_FST_SND; LIB_RLOG_POS]]);;
