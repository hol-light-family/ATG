(* ========================================================================= *)
(* The binary split (the exact split lemma of the ERH paper) for a general   *)
(* number field K. Fix a lattice pad with efficient alphabets                *)
(* (RH/erh_reflection_fan_pad.ml); against any context copy the two pieces   *)
(* out to A = U sup wall Q v and B = U sup wall Q (-v): the fresh label      *)
(* itself on the vertices of A, the tag of the reduced second piece on the   *)
(* vertices of B. The lower bound of the price increment is the two-share    *)
(* read in the pad group (one direction of the binary baseline formula, from *)
(* the diagonal); the upper bound starts with a diagonal on A and reveals    *)
(* the second piece, already available on the old cell. This is a birth by   *)
(* the fresh criterion, uniformly in the old cell and the context, for all Q *)
(* beyond a constant depending on K. General version of                      *)
(* RH/rh_reflection_fan_binary.ml (K = Q there).                             *)
(*                                                                           *)
(*   ERH_FAN_BINARY           binary splits are available for all Q beyond   *)
(*                            a constant                                     *)
(*                                                                           *)
(* Encoding: as in RH/erh_reflection_fan_splitting.ml: the number field K    *)
(* is k:A ring with number_field k (which implies field k), signals have     *)
(* values in ring_of_integers k, and the binary split is                     *)
(* erh_fan_binary k Q A B kty lty with the phantom cold price types (:K) and *)
(* (:L) of rh_birth_can. The theorem is polymorphic in the two phantom types *)
(* and the constant C may depend on them in form only (the pad constant of   *)
(* ERH_FAN_PADS_EXIST does not). The vector v is v:real^2 with               *)
(* ~(v = vec 0); the walls are rh_fan_wall Q v and rh_fan_wall Q (--v). The  *)
(* gadget is the internal definition                                         *)
(* erh_fan_binary_gadget kf D Av Bv rep tag x (on the label set D of the     *)
(* products of the old labels and the pad group, the second piece            *)
(* ring_sub (ring_of_integers kf) (x e) (rep g)); the internal lemmas are    *)
(* ERH_FAN_BINARY_GADGET_REL, _SECOND, _READ_LE_GADGET, _LOWER, _PROD_EQ,    *)
(* _HOLDS_TAG, _UPPER, _PAD_FACTS, _CARRIERS, _INCREMENT, _GADGET_COMAP,     *)
(* _HOLDS_FRESH, _INCREMENT_ALL and _ADD_SUB. The lemmas of                  *)
(* RH/rh_reflection_fan_binary.ml that do not depend on K are used as they   *)
(* are: RH_FAN_BINARY_BASELINE (the lower bound of the baseline, from        *)
(* RH_FAN_BINARY_ZERO_SHARES and RH_FAN_BINARY_DIAGONAL_LE_READ),            *)
(* RH_FAN_BINARY_COMBINE, RH_FAN_BINARY_SUM2, RH_FAN_BINARY_PRICE_FACTS,     *)
(* RH_FAN_BINARY_SUP_RIGHT. In the internal lemmas the number field is       *)
(* kf:A ring and the cold price coefficients are k:B ring.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/rh_reflection_fan_wall.ml";;
needs "RH/erh_reflection_fan_pad.ml";;
needs "RH/rh_label_mask_convexity.ml";;
needs "RH/rh_label_reveal.ml";;
needs "RH/rh_resonance_birth_ops.ml";;
needs "RH/rh_reflection_fan_binary.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal: the gadget, the read in the pad group, the lower bound.         *)
(* ------------------------------------------------------------------------- *)

let erh_fan_binary_gadget = new_definition
 `erh_fan_binary_gadget (kf:A ring) (D:idx->bool) (Av:real^2->bool)
                        (Bv:real^2->bool) (rep:idx->A) (tag:A->idx)
                        (x:idx->A) =
    rh_view_sup (rh_view_copies D Av ixsnd)
                (rh_view_copies D Bv
                   (\z. tag (ring_sub (ring_of_integers kf) (x (ixfst z))
                                      (rep (ixsnd z)))))`;;

let ERH_FAN_BINARY_GADGET_REL = prove
 (`!(kf:A ring) (D:idx->bool) Av Bv (rep:idx->A) (tag:A->idx) (x:idx->A).
        FINITE Av /\ FINITE Bv
        ==> rh_view_carrier (erh_fan_binary_gadget kf D Av Bv rep tag x) = D /\
            !t a b.
              rh_view_rel (erh_fan_binary_gadget kf D Av Bv rep tag x) t a b <=>
              a IN D /\ b IN D /\
              (t IN Av ==> ixsnd a = ixsnd b) /\
              (t IN Bv
               ==> tag (ring_sub (ring_of_integers kf) (x (ixfst a))
                                 (rep (ixsnd a))) =
                   tag (ring_sub (ring_of_integers kf) (x (ixfst b))
                                 (rep (ixsnd b))))`,
  ASM_SMT_TAC[erh_fan_binary_gadget; RH_VIEW_REL_SUP; RH_VIEW_REL_COPIES]);;

let ERH_FAN_BINARY_SECOND = prove
 (`!(kf:A ring) Q h (G:idx group) H red rep tag (E:idx->bool) (x:idx->A) z.
        erh_fan_pad kf Q h G H red rep tag /\
        (!e. e IN E ==> x e IN ring_carrier(ring_of_integers kf)) /\
        z IN rh_shares {0,1} G E (\e. red (x e))
        ==> rh_shares_part {0,1} z 1 =
            red (ring_sub (ring_of_integers kf) (x (rh_shares_base z))
                          (rep (rh_shares_part {0,1} z 0)))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[erh_fan_pad; RH_SHARES_IN; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN
  STRIP_TAC THEN
  ABBREV_TAC `p0 = rh_shares_part {0,1} z 0` THEN
  ABBREV_TAC `p1 = rh_shares_part {0,1} z 1` THEN
  ABBREV_TAC `b = rh_shares_base z` THEN
  SUBGOAL_THEN
   `group_mul (G:idx group) p0 p1 = (red:A->idx) ((x:idx->A) b) /\
    red (ring_sub (ring_of_integers (kf:A ring)) (x b) ((rep:idx->A) p0)) =
    group_div G (red (x b)) (red (rep p0))`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [ASM_SMT_TAC[RH_FAN_BINARY_SUM2; group_div; ring_sub; RING_ADDITIVE_GROUP;
      GROUP_HOMOMORPHISM_DIV; erh_width_le];
    ALL_TAC] THEN
  ASM_SMT_TAC[abelian_group; group_div; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
    GROUP_MUL_RID]);;

let ERH_FAN_BINARY_READ_LE_GADGET = prove
 (`!(V:(real^2)view) (kf:A ring) Q h (G:idx group) H red rep tag (x:idx->A)
    Av Bv.
        erh_fan_pad kf Q h G H red rep tag /\ FINITE Av /\ FINITE Bv /\
        (!e. e IN rh_view_carrier V
             ==> erh_width_le (ring_of_integers kf) (x e) h)
        ==> rh_view_le
              (rh_view_read {0,1} G V (\e. red (x e))
                 (\i:num. if i = 0 then Av else Bv))
              (rh_view_center
                 (rh_view_comap
                    (rh_shares {0,1} G (rh_view_carrier V) (\e. red (x e)))
                    (rh_view_sup
                       (rh_view_comap
                          (ixprod (rh_view_carrier V) (group_carrier G)) V ixfst)
                       (erh_fan_binary_gadget kf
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
               RH_VIEW_REL_SUP; ERH_FAN_BINARY_GADGET_REL; RH_VIEW_REL_READ;
               TR_BASIC_IXPAIR] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `z:idx`; `z':idx`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN rh_shares {0,1} G (rh_view_carrier V)
               (\e. (red:A->idx) ((x:idx->A) e))
        ==> rh_shares_base w IN rh_view_carrier (V:(real^2)view) /\
            rh_shares_part {0,1} w 0 IN group_carrier G /\
            rh_shares_part {0,1} w 1 =
            red (ring_sub (ring_of_integers (kf:A ring)) (x (rh_shares_base w))
                          ((rep:idx->A) (rh_shares_part {0,1} w 0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kf:A ring`; `Q:real`; `h:real`; `G:idx group`; `H:idx->bool`;
                   `red:A->idx`; `rep:idx->A`; `tag:A->idx`;
                   `rh_view_carrier (V:(real^2)view)`; `x:idx->A`; `w:idx`]
           ERH_FAN_BINARY_SECOND) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[erh_width_le]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `w IN rh_shares {0,1} G (rh_view_carrier (V:(real^2)view))
                   (\e. (red:A->idx) ((x:idx->A) e))` THEN
    ASM_SIMP_TAC[RH_SHARES_IN; IN_INSERT];
    ALL_TAC] THEN
  ASM_SMT_TAC[erh_fan_pad]);;

let ERH_FAN_BINARY_PAD_FACTS = prove
 (`!(kf:A ring) Q h (G:idx group) H red rep tag.
        erh_fan_pad kf Q h G H red rep tag
        ==> abelian_group G /\ FINITE (group_carrier G) /\
            ~(group_carrier G = {}) /\ FINITE H /\
            (!x. x IN ring_carrier(ring_of_integers kf) ==> tag x IN H) /\
            (!n. n IN ring_carrier(ring_of_integers kf)
                 ==> red n IN group_carrier G) /\
            (!g. g IN group_carrier G
                 ==> rep g IN ring_carrier(ring_of_integers kf)) /\
            &1 <= &(CARD (group_carrier G)) /\
            lib_rlog (&(CARD (group_carrier G))) =
            log (&(CARD (group_carrier G))) /\
            &0 <= log (&(CARD (group_carrier G)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_fan_pad] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n IN ring_carrier(ring_of_integers (kf:A ring))
                    ==> (red:A->idx) n IN group_carrier (G:idx group)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[erh_width_le; LIB_RLOG_POS; LOG_POS; CARD_EQ_0; GROUP_ID]);;

let ERH_FAN_BINARY_CARRIERS = prove
 (`!(V:(real^2)view) (kf:A ring) (G:idx group) (red:A->idx) (x:idx->A)
    (Av:real^2->bool) Bv rep tag (s:num->real^2->bool).
        FINITE (rh_view_carrier V) /\ FINITE (group_carrier G) /\
        FINITE Av /\ FINITE Bv /\ (!i. i IN {0,1} ==> FINITE (s i))
        ==> rh_view_carrier
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (erh_fan_binary_gadget kf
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
   [ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; ERH_FAN_BINARY_GADGET_REL] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[RH_VIEW_REL_READ];
    MATCH_MP_TAC RH_SHARES_FINITE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:idx` THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I
      [MATCH_MP RH_SHARES_IN (ASSUME `FINITE {0,1}`)]) THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD]]);;

let ERH_FAN_BINARY_LOWER = prove
 (`!(k:B ring) P (V:(real^2)view) (kf:A ring) Q h (G:idx group) H red rep tag
    (x:idx->A) Ac Bc.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        erh_fan_pad kf Q h G H red rep tag /\
        (!e. e IN rh_view_carrier V ==> erh_width_le (ring_of_integers kf) (x e) h) /\
        rh_cell Ac /\ rh_cell Bc
        ==> rh_cell_width (rh_cell_sup Ac Bc) *
            lib_rlog (&(CARD (group_carrier G))) <=
            rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (erh_fan_binary_gadget kf
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)) -
            rh_price_center k P V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PRICE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_FAN_BINARY_PAD_FACTS) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (V:(real^2)view)
                    ==> (red:A->idx) ((x:idx->A) e) IN group_carrier (G:idx group)`
  ASSUME_TAC THENL [ASM_SMT_TAC[erh_width_le]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL [`k:B ring`; `P:plane_price_b`] RH_FAN_BINARY_BASELINE)) THEN
  ASM_REWRITE_TAC[] THEN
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
   `rh_price_baseline (k:B ring) (P:plane_price_b)
      {0,1} (G:idx group) (s:num->real^2->bool) <=
    rh_price_center k P
      (rh_view_read {0,1} G V (\e. (red:A->idx) ((x:idx->A) e)) s) -
    rh_price_center k P V`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_COLD_PRICE_MASK_COST_NONNEG; rh_price_mask_cost];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_FAN_BINARY_CARRIERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_price_center (k:B ring) (P:plane_price_b)
      (rh_view_read {0,1} G (V:(real^2)view)
         (\e. (red:A->idx) ((x:idx->A) e)) s) <=
    rh_price_center k P
      (rh_view_sup (rh_view_comap D V ixfst)
         (erh_fan_binary_gadget kf D Av Bv rep tag x))`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_price_center (k:B ring) (P:plane_price_b)
      (rh_view_center (rh_view_comap (rh_shares {0,1} G (rh_view_carrier (V:(real^2)view)) (\e.
      (red:A->idx) ((x:idx->A) e))) (rh_view_sup (rh_view_comap D V ixfst) (erh_fan_binary_gadget
      kf D Av Bv rep tag x)) (\z. ixpair (rh_shares_base z) (rh_shares_part {0,1} z 0))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_PRICE_CENTER_MONO THEN
      EXISTS_TAC `rh_triv_av (k:B ring)` THEN
      ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MP_TAC(SPEC_ALL ERH_FAN_BINARY_READ_LE_GADGET) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RH_PRICE_CENTER_CENTER; RH_PRICE_CENTER_COMAP_LE]];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Internal: the diagonal and reveal upper bound, the price increment.       *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_BINARY_PROD_EQ = prove
 (`!(V:(real^2)view) (kf:A ring) (G:idx group) Av Bv (rep:idx->A) (tag:A->idx) (x:idx->A).
        FINITE Av /\ FINITE Bv
        ==> rh_view_sup
              (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                 V ixfst)
              (erh_fan_binary_gadget kf
                 (ixprod (rh_view_carrier V) (group_carrier G))
                 Av Bv rep tag x) =
            rh_view_sup
              (rh_view_prod V (rh_view_copies (group_carrier G) Av (\g. g)))
              (rh_view_copies (ixprod (rh_view_carrier V) (group_carrier G)) Bv
                 (\z. tag (ring_sub (ring_of_integers kf) (x (ixfst z))
                                    (rep (ixsnd z)))))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; ERH_FAN_BINARY_GADGET_REL;
    RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND]);;

let ERH_FAN_BINARY_HOLDS_TAG = prove
 (`!(V:(real^2)view) (kf:A ring) (G:idx group) (rep:idx->A) (tag:A->idx) (x:idx->A) U Ac.
        rh_cell U /\ rh_cell Ac /\ U SUBSET Ac /\
        rh_view_holds_on (rh_view_center V) U x
        ==> rh_view_holds_on
              (rh_view_center
                 (rh_view_prod V
                    (rh_view_copies (group_carrier G) (rh_cell_vertices Ac)
                       (\g. g))))
              U (\z. tag (ring_sub (ring_of_integers kf) (x (ixfst z))
                                   (rep (ixsnd z))))`,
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
   `rh_view_holds_on (rh_view_center W0) U (\z. (x:idx->A) (ixfst z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_VIEW_HOLDS_ON_PULL THEN
    EXISTS_TAC `rh_view_center (V:(real^2)view)` THEN ASM_SMT_TAC[RH_VIEW_LE_DEF;
      RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_view_center (W0:(real^2)view)`; `U:real^2->bool`;
                 `\z. (x:idx->A) (ixfst z)`; `ixsnd:idx->idx`;
                 `\a g. (tag:A->idx) (ring_sub (ring_of_integers (kf:A ring)) a ((rep:idx->A) g))`]
         RH_VIEW_HOLDS_ON_MAP2) THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_ON_SUBSET]);;

let ERH_FAN_BINARY_UPPER = prove
 (`!(k:B ring) P (V:(real^2)view) (kf:A ring) Q h (G:idx group) H red rep tag
    (x:idx->A) U Ac Bc.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        erh_fan_pad kf Q h G H red rep tag /\
        (!e. e IN rh_view_carrier V ==> erh_width_le (ring_of_integers kf) (x e) h) /\
        rh_cell U /\ rh_cell Ac /\ rh_cell Bc /\ U SUBSET Ac /\ U SUBSET Bc /\
        rh_view_holds_on (rh_view_center V) U x
        ==> rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (erh_fan_binary_gadget kf
                    (ixprod (rh_view_carrier V) (group_carrier G))
                    (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)) -
            rh_price_center k P V <=
            rh_cell_width Ac * lib_rlog (&(CARD (group_carrier G))) +
            (rh_cell_width Bc - rh_cell_width U) * lib_rlog (&(CARD H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_FAN_BINARY_PRICE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_FAN_BINARY_PAD_FACTS) THEN
  ASM_SIMP_TAC[ERH_FAN_BINARY_PROD_EQ; RH_CELL_FINITE_VERTICES] THEN
  SUBGOAL_THEN
   `rh_price_center (k:B ring) (P:plane_price_b)
      (rh_view_prod (V:(real^2)view)
         (rh_view_copies (group_carrier (G:idx group)) (rh_cell_vertices Ac)
            (\g. g))) =
    rh_price_center k P V +
    rh_cell_width Ac * lib_rlog (&(CARD (group_carrier G)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_CENTER_PROD; RH_VIEW_REL_COPIES; RH_CELL_FINITE_VERTICES;
      RH_PRICE_CENTER_COPIES_WIDTH; RH_CELL_HULL_VERTICES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `P:plane_price_b`;
                 `rh_view_prod (V:(real^2)view)
                    (rh_view_copies (group_carrier (G:idx group))
                       (rh_cell_vertices Ac) (\g. g))`;
                 `\z. (tag:A->idx) (ring_sub (ring_of_integers (kf:A ring))
                                      ((x:idx->A) (ixfst z)) ((rep:idx->A) (ixsnd z)))`;
                 `H:idx->bool`; `U:real^2->bool`;
                 `rh_cell_vertices (Bc:real^2->bool)`]
         RH_PRICE_CENTER_REVEAL_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY; RH_VIEW_REL_PROD;
      RH_VIEW_REL_COPIES; RH_CELL_FINITE_VERTICES] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; RING_SUB; erh_width_le];
      MATCH_MP_TAC ERH_FAN_BINARY_HOLDS_TAG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CELL_HULL_VERTICES; RH_FAN_BINARY_SUP_RIGHT; RH_VIEW_REL_PROD; RH_VIEW_REL_COPIES;
    RH_CELL_FINITE_VERTICES]);;

let ERH_FAN_BINARY_INCREMENT = prove
 (`!(k:B ring) P (V:(real^2)view) (kf:A ring) Q h (G:idx group) H red rep tag
    (x:idx->A) U (v:real^2).
        &10000 <= Q /\ ~(v = vec 0) /\
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        erh_fan_pad kf Q h G H red rep tag /\
        (!e. e IN rh_view_carrier V ==> erh_width_le (ring_of_integers kf) (x e) h) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center V) U x
        ==> rh_price_center k P
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier V) (group_carrier G))
                    V ixfst)
                 (erh_fan_binary_gadget kf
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_FAN_BINARY_PAD_FACTS) THEN
  ABBREV_TAC `Ac = rh_cell_sup U (rh_fan_wall Q (v:real^2))` THEN
  ABBREV_TAC `Bc = rh_cell_sup U (rh_fan_wall Q (--(v:real^2)))` THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_FAN_BINARY_LOWER; RH_CELL_SUP; RH_FAN_WALL_CELL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_cell_width (Ac:real^2->bool) * lib_rlog (&(CARD (group_carrier (G:idx
    group)))) + (rh_cell_width (Bc:real^2->bool) - rh_cell_width (U:real^2->bool)) * lib_rlog
    (&(CARD (H:idx->bool)))` THEN
  ASM_SMT_TAC[ERH_FAN_BINARY_UPPER; RH_FAN_BINARY_COMBINE; erh_fan_pad; LIB_RLOG_POS;
    CARD_EQ_0; RH_CELL_WIDTH_MONO; RH_FAN_WALL_WIDTH; VECTOR_NEG_EQ_0; RH_FAN_WALL_DEFECT;
      RH_CELL_SUP; RH_FAN_WALL_CELL; RH_CELL_LE_SUP]);;

let ERH_FAN_BINARY_GADGET_COMAP = prove
 (`!(kf:A ring) (S:(real^2)view) (Tv:(real^2)view) (G:idx group) (f:idx->idx)
    Av Bv (rep:idx->A) (tag:A->idx) (x:idx->A).
        FINITE Av /\ FINITE Bv /\
        (!e. e IN rh_view_carrier Tv ==> f e IN rh_view_carrier S)
        ==> rh_view_comap (ixprod (rh_view_carrier Tv) (group_carrier G))
              (erh_fan_binary_gadget kf
                 (ixprod (rh_view_carrier S) (group_carrier G))
                 Av Bv rep tag x)
              (\z. ixpair (f (ixfst z)) (ixsnd z)) =
            erh_fan_binary_gadget kf (ixprod (rh_view_carrier Tv) (group_carrier G))
              Av Bv rep tag (\e. x (f e))`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; ERH_FAN_BINARY_GADGET_REL; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND]);;

let ERH_FAN_BINARY_HOLDS_FRESH = prove
 (`!(kf:A ring) Q h (G:idx group) H red rep tag (S:(real^2)view) (x:idx->A)
    Ac Bc.
        erh_fan_pad kf Q h G H red rep tag /\ rh_cell Ac /\ rh_cell Bc /\
        (!e. e IN rh_view_carrier S ==> erh_width_le (ring_of_integers kf) (x e) h)
        ==> rh_view_holds_on
              (rh_view_center
                 (rh_birth_state_fresh S (group_carrier G)
                    (erh_fan_binary_gadget kf
                       (ixprod (rh_view_carrier S) (group_carrier G))
                       (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)))
              Ac (\z. rep (ixsnd z)) /\
            rh_view_holds_on
              (rh_view_center
                 (rh_birth_state_fresh S (group_carrier G)
                    (erh_fan_binary_gadget kf
                       (ixprod (rh_view_carrier S) (group_carrier G))
                       (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag x)))
              Bc (\z. ring_sub (ring_of_integers kf) (x (ixfst z)) (rep (ixsnd z)))`,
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
    ERH_FAN_BINARY_GADGET_REL; RH_VIEW_REL_COPIES; TR_BASIC_IXPROD_FST_SND; erh_fan_pad;
    RH_CELL_FINITE_VERTICES]);;

let ERH_FAN_BINARY_INCREMENT_ALL = prove
 (`!(kty:K->bool) (Tv:(real^2)view) (kf:A ring) Q h (G:idx group) H red rep tag
    (x:idx->A) U (v:real^2).
        &10000 <= Q /\ ~(v = vec 0) /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        erh_fan_pad kf Q h G H red rep tag /\
        (!e. e IN rh_view_carrier Tv ==> erh_width_le (ring_of_integers kf) (x e) h) /\
        rh_cell U /\ rh_view_holds_on (rh_view_center Tv) U x
        ==> rh_birth_increment Tv
              (rh_view_sup
                 (rh_view_comap (ixprod (rh_view_carrier Tv) (group_carrier G))
                    Tv ixfst)
                 (erh_fan_binary_gadget kf
                    (ixprod (rh_view_carrier Tv) (group_carrier G))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q v)))
                    (rh_cell_vertices (rh_cell_sup U (rh_fan_wall Q (--v))))
                    rep tag x))
              (rh_cell_width
                 (rh_cell_sup (rh_cell_sup U (rh_fan_wall Q v))
                              (rh_cell_sup U (rh_fan_wall Q (--v)))) *
               lib_rlog (&(CARD (group_carrier G))))
              (&1 / Q pow 160) kty`,
  ASM_SMT_TAC[rh_birth_increment; ERH_FAN_BINARY_INCREMENT]);;

(* ------------------------------------------------------------------------- *)
(* Uniform availability of binary splits beyond a constant.                  *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_BINARY_ADD_SUB = prove
 (`!(r:A ring) a b. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> ring_add r b (ring_sub r a b) = a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_RULE
   `!r:A ring. ring_add r b (ring_sub r a b) = a`]);;

let ERH_FAN_BINARY = prove
 (`!(k:A ring) (kty:K->bool) (lty:L->bool).
        number_field k
        ==> ?C. !Q. C <= Q
                    ==> !v:real^2.
                            ~(v = vec 0)
                            ==> erh_fan_binary k Q (rh_fan_wall Q v)
                                               (rh_fan_wall Q (--v)) kty lty`,
  MAP_EVERY X_GEN_TAC [`kf:A ring`; `kty:K->bool`; `lty:L->bool`] THEN
  DISCH_THEN(X_CHOOSE_TAC `C0:real` o MATCH_MP ERH_FAN_PADS_EXIST) THEN
  EXISTS_TAC `max (&10000) C0` THEN
  X_GEN_TAC `Q:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[erh_fan_binary] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Q:real`; `h:real`]) THEN ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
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
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_FAN_BINARY_PAD_FACTS) THEN
  ABBREV_TAC `Vg = erh_fan_binary_gadget (kf:A ring)
                     (ixprod (rh_view_carrier (S:(real^2)view))
                             (group_carrier (G:idx group)))
                     (rh_cell_vertices Ac) (rh_cell_vertices Bc) rep tag
                     (x:idx->A)` THEN
  SUBGOAL_THEN `rh_view_carrier (Vg:(real^2)view) =
                ixprod (rh_view_carrier (S:(real^2)view))
                       (group_carrier (G:idx group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Vg" THEN ASM_SIMP_TAC[ERH_FAN_BINARY_GADGET_REL; RH_CELL_FINITE_VERTICES];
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
    EXPAND_TAC "Vg" THEN ASM_SIMP_TAC[ERH_FAN_BINARY_GADGET_COMAP; RH_CELL_FINITE_VERTICES] THEN
    REWRITE_TAC[GSYM(ASSUME `lib_rlog (&(CARD (group_carrier (G:idx group)))) =
                             log (&(CARD (group_carrier G)))`)] THEN
    MAP_EVERY EXPAND_TAC ["Ac"; "Bc"] THEN
    CONJ_TAC THEN MATCH_MP_TAC ERH_FAN_BINARY_INCREMENT_ALL THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `H:idx->bool`; `red:A->idx`] THEN
    ASM_SIMP_TAC[RH_VIEW_HOLDS_ON_PULL; RH_VIEW_REL_CENTER];
    EXISTS_TAC `\z:idx. ((rep:idx->A) (ixsnd z),
                         ring_sub (ring_of_integers (kf:A ring)) ((x:idx->A) (ixfst z))
                                  (rep (ixsnd z)))` THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_birth_hom; o_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL ERH_FAN_BINARY_HOLDS_FRESH) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o
      SPECL [`rh_view_center (U':(real^2)view)`; `g:idx->idx`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_VIEW_HOLDS_ON_PULL))) THEN
    ASM_SMT_TAC[RH_VIEW_REL_CENTER; ERH_FAN_BINARY_ADD_SUB; erh_width_le; erh_fan_pad;
      RH_BIRTH_OPS_FRESH_CARRIER; TR_BASIC_IXPROD_FST_SND]]);;
