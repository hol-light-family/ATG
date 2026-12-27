(* ========================================================================= *)
(* Moving legs. A nonempty layout splits off the leg at any site (an atom    *)
(* times a layout without that site, up to an equivalence:                   *)
(* TR_TENSOR_LAYOUT_EXISTS_SPLIT); the logs of the leg sizes sum to the log  *)
(* of the size of the format (TR_TENSOR_LAYOUT_SUM_LOG_CARD_LEG);            *)
(* collapsing all sites gives an atom (TR_TENSOR_LAYOUT_MAP_CONST). For a    *)
(* price, moving one leg of size N from a to b changes the real value by at  *)
(* most W {a,b} log N (via a wire: RH_PRICE_MOVE_LEG_LEFT,                   *)
(* RH_PRICE_MOVE_LEG); moving all legs costs at most the sum over the        *)
(* support (RH_PRICE_MOVE); on the plane the real value is continuous in     *)
(* the placement of the sites (RH_PRICE_CONTINUOUS_REAL_MAP).                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - TR_TENSOR_LAYOUT_EXISTS_SPLIT: the leg is a FINITE nonempty set A of    *)
(*   idx and the rest a layout R; the equivalence is a bijection e from the  *)
(*   format of L to ixprod A (tr_tensor_layout_fmt R), with L =              *)
(*   tr_tensor_layout_comap (tr_tensor_layout_fmt L)                         *)
(*   (tr_tensor_layout_prod (tr_tensor_layout_atom i A) R) e; the size of    *)
(*   the leg is CARD (tr_tensor_layout_leg L i); that L is nonempty is       *)
(*   ~(tr_tensor_layout_fmt L = {}). The three theorems on layouts alone     *)
(*   have the prefix TR_TENSOR_LAYOUT_.                                      *)
(* - The support of L is tr_tensor_layout_supp L (a finite set).             *)
(* - A price is rh_price k W v P; RH_PRICE_REAL_ON_COMAP uses only the laws  *)
(*   of a flexible price (rh_flex_price k v P), and the inverse of e is an   *)
(*   explicit e'. The real value is rh_flex_price_real P. Tensors take       *)
(*   values in ring_carrier k on the format.                                 *)
(* - The log of a size is lib_rlog(&(CARD X)) of Tensor/lib_real_log.ml (0   *)
(*   at an empty X), in TR_TENSOR_LAYOUT_SUM_LOG_CARD_LEG and all move       *)
(*   lemmas, with no nonemptiness hypotheses.                                *)
(* - RH_PRICE_MOVE_ONE, _MOVE_ON, _MOVE, _MOVE_LE: the layout is             *)
(*   L:(I)layout, the placements are f, g:I->S and the placed layout is      *)
(*   tr_tensor_layout_map L f.                                               *)
(* - RH_PRICE_CONTINUOUS_REAL_MAP: a price on the plane is                   *)
(*   rh_plane_price k v P; the space of the placements is                    *)
(*   product_topology (:I) (\i. euclidean) (all functions I -> real^2), the  *)
(*   reals are euclideanreal.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Layouts: splitting a leg, leg sizes, collapsing all sites.                *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_MOVEMENT_BIJ_CARD_LEMMA = prove
 (`!(e:A->B) s t. BIJ e s t ==> FINITE s ==> CARD t = CARD s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (e:A->B) s` SUBST1_TAC THENL
   [ASM SET_TAC[]; MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]]);;

let TR_TENSOR_LAYOUT_EXISTS_SPLIT = prove
 (`!(L:(S)layout) i.
        ~(tr_tensor_layout_fmt L = {})
        ==> ?(A:idx->bool) (R:(S)layout) e.
              FINITE A /\ ~(A = {}) /\
              BIJ e (tr_tensor_layout_fmt L)
                    (ixprod A (tr_tensor_layout_fmt R)) /\
              CARD (tr_tensor_layout_leg L i) = CARD A /\
              ~(i IN tr_tensor_layout_supp R) /\
              L = tr_tensor_layout_comap (tr_tensor_layout_fmt L)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom i A) R) e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = tr_tensor_layout_supp (L:(S)layout) DELETE i` THEN
  SUBGOAL_THEN `FINITE (B:S->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_DELETE; TR_TENSOR_LAYOUT_FINITE_SUPP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_leg (L:(S)layout) i`;
    `tr_tensor_layout_pi (B:S->bool)
       (\j. tr_tensor_layout_atom j (tr_tensor_layout_leg (L:(S)layout) j))`;
    `\x. ixpair (tr_tensor_layout_coord (L:(S)layout) i x)
                (ixfun (B:S->bool) (\j. tr_tensor_layout_coord L j x))`] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt
      (tr_tensor_layout_pi (B:S->bool)
        (\j. tr_tensor_layout_atom j (tr_tensor_layout_leg (L:(S)layout) j))) =
    ixpi B (\j. tr_tensor_layout_leg L j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM;
                 TR_TENSOR_LAYOUT_LEG_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `BIJ (\x. ixpair (tr_tensor_layout_coord (L:(S)layout) i x)
                (ixfun (B:S->bool) (\j. tr_tensor_layout_coord L j x)))
        (tr_tensor_layout_fmt L)
        (ixprod (tr_tensor_layout_leg L i)
                (ixpi B (\j. tr_tensor_layout_leg L j)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BIJ; INJ; SURJ; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
      TR_TENSOR_LAYOUT_COORD_IN_LEG; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_COORD_EQ_IFF;
        TR_TENSOR_LAYOUT_REL_OF_NOT_MEM];
      ALL_TAC] THEN
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      TR_BASIC_FORALL_IN_IXPI] THEN
    X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `h:S->idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `x0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    MP_TAC(ISPECL [`L:(S)layout`;
                   `\s:S. if s = i then a else if s IN B then (h:S->idx) s
                          else x0`] TR_TENSOR_LAYOUT_GLUE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_COORD_OUT]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:idx` THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_TENSOR_LAYOUT_COORD_EQ_IFF;
      TR_TENSOR_LAYOUT_COORD_OUT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LEG_SUBSET; TR_TENSOR_LAYOUT_LEG_EQ_EMPTY] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`B:S->bool`;
                   `\j. tr_tensor_layout_atom j
                          (tr_tensor_layout_leg (L:(S)layout) j)`]
           TR_TENSOR_LAYOUT_SUPP_PI) THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_ATOM; TR_TENSOR_LAYOUT_LEG_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_EXT] THEN
  MP_TAC(ISPECL [`tr_tensor_layout_fmt (L:(S)layout)`;
     `tr_tensor_layout_prod
        (tr_tensor_layout_atom i (tr_tensor_layout_leg (L:(S)layout) i))
        (tr_tensor_layout_pi (B:S->bool)
          (\j. tr_tensor_layout_atom j (tr_tensor_layout_leg (L:(S)layout) j)))`;
     `\x. ixpair (tr_tensor_layout_coord (L:(S)layout) i x)
                 (ixfun (B:S->bool) (\j. tr_tensor_layout_coord L j x))`]
     TR_TENSOR_LAYOUT_REL_COMAP) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_LEG_SUBSET; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPAIR;
    TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
    TR_TENSOR_LAYOUT_COORD_IN_LEG; TR_TENSOR_LAYOUT_REL_IN;
    TR_TENSOR_LAYOUT_COORD_EQ_IFF; TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]);;

let TR_TENSOR_LAYOUT_SUM_LOG_CARD_LEG = prove
 (`!L:(S)layout.
        sum (tr_tensor_layout_supp L)
            (\i. lib_rlog(&(CARD (tr_tensor_layout_leg L i)))) =
        lib_rlog(&(CARD (tr_tensor_layout_fmt L)))`,
  GEN_TAC THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(S)layout) = {}` THENL
   [SUBGOAL_THEN `tr_tensor_layout_supp (L:(S)layout) = {}` SUBST1_TAC THENL
     [REWRITE_TAC[tr_tensor_layout_supp] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[SUM_CLAUSES; CARD_CLAUSES; LIB_RLOG_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `tr_tensor_layout_supp (L:(S)layout)`]
    TR_TENSOR_LAYOUT_LEG_EQUIV_ON) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; SUBSET_REFL] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRICE_MOVEMENT_BIJ_CARD_LEMMA) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; TR_TENSOR_LAYOUT_FINITE_SUPP;
    TR_TENSOR_LAYOUT_LEG_SUBSET; REAL_OF_NUM_NPRODUCT; CARD_EQ_0;
    TR_TENSOR_LAYOUT_LEG_EQ_EMPTY; PRODUCT_POS_LT; LIB_RLOG_POS; REAL_OF_NUM_LT; LT_NZ;
    LOG_PRODUCT]);;

let TR_TENSOR_LAYOUT_MAP_CONST = prove
 (`!(L:(S)layout) (a:S').
        tr_tensor_layout_map L (\s. a) =
        tr_tensor_layout_atom a (tr_tensor_layout_fmt L)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_FINITE;
    TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Real values on comaps; moving one leg.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_REAL_ON_COMAP = prove
 (`!(k:A ring) v (P:flex_price) L Y e e' TT.
        rh_flex_price k v P /\ BIJ e Y (tr_tensor_layout_fmt L) /\
        (!x. x IN tr_tensor_layout_fmt L ==> e' x IN Y /\ e (e' x) = x) /\
        (!y. y IN Y ==> TT y IN ring_carrier k)
        ==> rh_flex_price_real P (tr_tensor_layout_comap Y L e) TT =
            rh_flex_price_real P L (\x. TT (e' x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `L:(S)layout`; `\x. (TT:idx->A) ((e':idx->idx) x)`;
                 `Y:idx->bool`; `e:idx->idx`] RH_FLEX_PRICE_REAL_COMAP) THEN
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR;
    TR_TENSOR_LAYOUT_REL_COMAP; BIJ; INJ]);;

let RH_PRICE_MOVEMENT_VIA_WIRE_LEMMA = prove
 (`!(k:A ring) W v (P:flex_price) (X:idx->bool) L TT
    a b.
        rh_price k W v P /\ FINITE X /\
        (!p. p IN ixprod X (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k)
        ==> rh_bot_le
              (P (tr_tensor_layout_prod (tr_tensor_layout_atom b X) L) TT)
              (rh_bot_add
                 (P (tr_tensor_layout_prod (tr_tensor_layout_atom a X) L) TT)
                 (P (tr_tensor_layout_wire a b X) (tr_tensor_wire k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
     `tr_tensor_layout_prod (tr_tensor_layout_atom (a:S) X) (L:(S)layout)`;
     `tr_tensor_layout_wire (a:S) b X`; `TT:idx->A`; `tr_tensor_wire (k:A ring)`]
     RH_FLEX_PRICE_VAL_TMUL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FORALL_IN_IXPROD;
               TR_TENSOR_WIRE_APPLY] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `tr_tensor_layout_atom (a:S) X`;
    `\q. ixpair (ixpair (ixsnd q) (ixsnd (ixfst q))) (ixpair (ixsnd q) (ixfst (ixfst
    q)))`; `\p:idx. ring_1 (k:A ring)`] THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FORALL_IN_IXPROD;
      TR_TENSOR_WIRE_APPLY; TR_TENSOR_LAYOUT_PURE_CONST; RING_1; REAL_LE_REFL;
      TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_0; RING_1];
    ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_wire;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPROD_FST_SND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k X (\c. if c = x then (TT:idx->A) (ixpair c y)
                        else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA_GEN; TR_BASIC_IXPAIR_IN_IXPROD];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO; RING_0;
        TR_BASIC_IXPAIR_IN_IXPROD]]]);;

let RH_PRICE_MOVE_LEG_LEFT = prove
 (`!(k:A ring) W v (P:flex_price) (X:idx->bool) L TT
    a b.
        rh_price k W v P /\ FINITE X /\
        (!p. p IN ixprod X (tr_tensor_layout_fmt L) ==> TT p IN ring_carrier k)
        ==> abs(rh_flex_price_real P
                  (tr_tensor_layout_prod (tr_tensor_layout_atom a X) L) TT -
                rh_flex_price_real P
                  (tr_tensor_layout_prod (tr_tensor_layout_atom b X) L) TT)
            <= W {a,b} * lib_rlog(&(CARD X))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  ASM_CASES_TAC
   `!p. p IN ixprod X (tr_tensor_layout_fmt (L:(S)layout))
        ==> (TT:idx->A) p = ring_0 k` THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT;
     REAL_LE_MUL; RH_PRICE_WIDTH_NONNEG; FINITE_INSERT; FINITE_EMPTY;
     LIB_RLOG_NUM; LOG_POS; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `lib_rlog(&(CARD(X:idx->bool))) = log(&(CARD X))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIB_RLOG_POS; CARD_EQ_0; TR_BASIC_IN_IXPROD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_MOVEMENT_VIA_WIRE_LEMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `X:idx->bool`;
                 `L:(S)layout`; `TT:idx->A`; `b:S`; `a:S`]
         RH_PRICE_MOVEMENT_VIA_WIRE_LEMMA) THEN
  ASM_SMT_TAC[RH_PRICE_VAL_WIRE; RH_BOT_ADD; RH_BOT_LE; INSERT_AC;
    RH_FLEX_PRICE_VAL_EQ_REAL; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_BASIC_IN_IXPROD]);;

let RH_PRICE_MOVEMENT_SWAP_LEMMA = prove
 (`!A B. BIJ (\p. ixpair (ixsnd p) (ixfst p)) (ixprod A B) (ixprod B A) /\
         (!p. p IN ixprod A B
              ==> ixpair (ixsnd p) (ixfst p) IN ixprod B A /\
                  ixpair (ixsnd (ixpair (ixsnd p) (ixfst p)))
                         (ixfst (ixpair (ixsnd p) (ixfst p))) = p)`,
  REWRITE_TAC[BIJ; INJ; SURJ; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_EXISTS_IN_IXPROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  SMT_TAC[]);;

let RH_PRICE_MOVE_LEG = prove
 (`!(k:A ring) W v (P:flex_price) L (Y:idx->bool) TT
    a b.
        rh_price k W v P /\ FINITE Y /\
        (!p. p IN ixprod (tr_tensor_layout_fmt L) Y ==> TT p IN ring_carrier k)
        ==> abs(rh_flex_price_real P
                  (tr_tensor_layout_prod L (tr_tensor_layout_atom a Y)) TT -
                rh_flex_price_real P
                  (tr_tensor_layout_prod L (tr_tensor_layout_atom b Y)) TT)
            <= W {a,b} * lib_rlog(&(CARD Y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN
   `!c:S. tr_tensor_layout_prod L (tr_tensor_layout_atom c Y) =
          tr_tensor_layout_comap (ixprod (tr_tensor_layout_fmt L) Y)
            (tr_tensor_layout_prod (tr_tensor_layout_atom c Y) L)
            (\p. ixpair (ixsnd p) (ixfst p))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[TR_TENSOR_LAYOUT_EXT] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_COMAP; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_ATOM; RH_PRICE_MOVEMENT_SWAP_LEMMA; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (tr_tensor_layout_atom (a:S) Y)
                    (L:(S)layout)`;
                 `ixprod (tr_tensor_layout_fmt (L:(S)layout)) Y`;
                 `\p. ixpair (ixsnd p) (ixfst p)`;
                 `\p. ixpair (ixsnd p) (ixfst p)`; `TT:idx->A`]
         RH_PRICE_REAL_ON_COMAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod (tr_tensor_layout_atom (b:S) Y)
                    (L:(S)layout)`;
                 `ixprod (tr_tensor_layout_fmt (L:(S)layout)) Y`;
                 `\p. ixpair (ixsnd p) (ixfst p)`;
                 `\p. ixpair (ixsnd p) (ixfst p)`; `TT:idx->A`]
         RH_PRICE_REAL_ON_COMAP) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    RH_PRICE_MOVEMENT_SWAP_LEMMA; RH_PRICE_MOVE_LEG_LEFT]);;

(* ------------------------------------------------------------------------- *)
(* Moving several legs.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_MOVEMENT_RLOG_NUM_POS = prove
 (`!n. &0 <= lib_rlog(&n)`,
  ASM_SMT_TAC[LIB_RLOG_NUM; LOG_POS]);;

let RH_PRICE_MOVE_ONE = prove
 (`!(k:A ring) W v (P:flex_price) (L:(I)layout) TT
    (f:I->S) g i.
        rh_price k W v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!j. ~(j = i) ==> f j = g j)
        ==> abs(rh_flex_price_real P (tr_tensor_layout_map L f) TT -
                rh_flex_price_real P (tr_tensor_layout_map L g) TT)
            <= W {f i, g i} * lib_rlog(&(CARD (tr_tensor_layout_leg L i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(I)layout) = {}` THENL
   [ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_MAP;
     TR_TENSOR_LAYOUT_LEG_EQ_EMPTY; CARD_CLAUSES;
     LIB_RLOG_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(I)layout`; `i:I`] TR_TENSOR_LAYOUT_EXISTS_SPLIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:idx->bool`; `R:(I)layout`; `e:idx->idx`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:I->S. tr_tensor_layout_map (L:(I)layout) h =
             tr_tensor_layout_comap (tr_tensor_layout_fmt L)
               (tr_tensor_layout_prod (tr_tensor_layout_atom (h i) X)
                  (tr_tensor_layout_map (R:(I)layout) h)) e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_COMAP; TR_TENSOR_LAYOUT_MAP_PROD;
     TR_TENSOR_LAYOUT_MAP_ATOM; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq (concl th) && lhs (concl th) = `L:(I)layout`)) THEN
  SUBGOAL_THEN `tr_tensor_layout_map (R:(I)layout) (g:I->S) =
                tr_tensor_layout_map R f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_CONGR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e'. !y. y IN ixprod X (tr_tensor_layout_fmt (R:(I)layout))
             ==> e' y IN tr_tensor_layout_fmt (L:(I)layout) /\
                 (e:idx->idx) (e' y) = y`
  STRIP_ASSUME_TAC THENL
   [
    ASM_SMT_TAC[BIJ; SURJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
     `tr_tensor_layout_prod (tr_tensor_layout_atom ((f:I->S) i) X)
        (tr_tensor_layout_map (R:(I)layout) f)`;
     `tr_tensor_layout_fmt (L:(I)layout)`; `e:idx->idx`; `e':idx->idx`;
     `TT:idx->A`] RH_PRICE_REAL_ON_COMAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
     `tr_tensor_layout_prod (tr_tensor_layout_atom ((g:I->S) i) X)
        (tr_tensor_layout_map (R:(I)layout) f)`;
     `tr_tensor_layout_fmt (L:(I)layout)`; `e:idx->idx`; `e':idx->idx`;
     `TT:idx->A`] RH_PRICE_REAL_ON_COMAP) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_REL_MAP; RH_PRICE_MOVE_LEG_LEFT]);;

let RH_PRICE_MOVE_ON = prove
 (`!(k:A ring) W v (P:flex_price) (L:(I)layout) TT
    (f:I->S) g s.
        rh_price k W v P /\ FINITE s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!i. i IN tr_tensor_layout_supp L /\ ~(i IN s) ==> f i = g i)
        ==> abs(rh_flex_price_real P (tr_tensor_layout_map L f) TT -
                rh_flex_price_real P (tr_tensor_layout_map L g) TT)
            <= sum s (\i. W {f i, g i} *
                          lib_rlog(&(CARD (tr_tensor_layout_leg L i))))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `!i. i IN tr_tensor_layout_supp (L:(I)layout) /\ ~(i IN s)
        ==> (f:I->S) i = g i` THEN
  SPEC_TAC(`g:I->S`,`g:I->S`) THEN
  UNDISCH_TAC `FINITE (s:I->bool)` THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_CLAUSES; TR_TENSOR_LAYOUT_MAP_CONGR]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `g:I->S` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\j:I. if j = a then (f:I->S) a else g j`) THEN
  ASM_SMT_TAC[RH_PRICE_MOVE_ONE; SUM_CLAUSES; SUM_EQ]);;

let RH_PRICE_MOVE = prove
 (`!(k:A ring) W v (P:flex_price) (L:(I)layout) TT
    (f:I->S) g.
        rh_price k W v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> abs(rh_flex_price_real P (tr_tensor_layout_map L f) TT -
                rh_flex_price_real P (tr_tensor_layout_map L g) TT)
            <= sum (tr_tensor_layout_supp L)
                   (\i. W {f i, g i} *
                        lib_rlog(&(CARD (tr_tensor_layout_leg L i))))`,
  ASM_SMT_TAC[RH_PRICE_MOVE_ON; TR_TENSOR_LAYOUT_FINITE_SUPP]);;

let RH_PRICE_MOVE_LE = prove
 (`!(k:A ring) W v (P:flex_price) (L:(I)layout) TT
    (f:I->S) g d.
        rh_price k W v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!i. i IN tr_tensor_layout_supp L ==> W {f i, g i} <= d)
        ==> abs(rh_flex_price_real P (tr_tensor_layout_map L f) TT -
                rh_flex_price_real P (tr_tensor_layout_map L g) TT)
            <= d * lib_rlog(&(CARD (tr_tensor_layout_fmt L)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_MOVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUM_LOG_CARD_LEG; SUM_LMUL; SUM_LE;
    TR_TENSOR_LAYOUT_FINITE_SUPP; REAL_LE_RMUL; RH_PRICE_MOVEMENT_RLOG_NUM_POS]);;

(* ------------------------------------------------------------------------- *)
(* Continuity in the placement (plane prices).                               *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_CONTINUOUS_REAL_MAP = prove
 (`!(k:A ring) v (P:plane_price) (L:(I)layout) TT.
        rh_plane_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> continuous_map
              (product_topology (:I) (\i. (euclidean:(real^2)topology)),
               euclideanreal)
              (\f. rh_flex_price_real P (tr_tensor_layout_map L f) TT)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_plane_price]) THEN
  ABBREV_TAC
   `C = sum (tr_tensor_layout_supp (L:(I)layout))
            (\i. lib_rlog(&(CARD (tr_tensor_layout_leg L i))))` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; RH_PRICE_MOVEMENT_RLOG_NUM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC; IN_MBALL;
    REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
  X_GEN_TAC `f0:I->real^2` THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < r / (C + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `cartesian_product (:I)
      (\i. if i IN tr_tensor_layout_supp (L:(I)layout)
           then ball((f0:I->real^2) i, r / (C + &1)) else (:real^2))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN ASM_SMT_TAC[FINITE_SUBSET;
      TR_TENSOR_LAYOUT_FINITE_SUPP; TOPSPACE_EUCLIDEAN; OPEN_IN; OPEN_BALL; OPEN_UNIV];
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL_UNIV; CENTRE_IN_BALL];
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL_UNIV; IN_UNIV] THEN
    X_GEN_TAC `f:I->real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`;
                   `P:plane_price`; `L:(I)layout`;
                   `TT:idx->A`; `f0:I->real^2`; `f:I->real^2`]
           RH_PRICE_MOVE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_PAIR] THEN
    MATCH_MP_TAC(REAL_ARITH
     `s <= r / (C + &1) * C /\ r / (C + &1) * C < r
      ==> abs(a - b) <= s ==> abs(b - a) < r`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE; TR_TENSOR_LAYOUT_FINITE_SUPP; REAL_LE_RMUL;
       RH_PRICE_MOVEMENT_RLOG_NUM_POS; IN_BALL; SUM_LMUL];
      ASM_SMT_TAC[REAL_FIELD `&0 < c + &1 ==> r / (c + &1) * c = r - r / (c + &1)`]]]);;
