(* ========================================================================= *)
(* Boundary coupons. A penalty (a difference of pay functions of two menus,  *)
(* zero at a reference price, large on a compact set of prices away from     *)
(* it; TR_SCHANUEL_TENSOR_HEIGHT_PENALTY), the inner/outer alternative for   *)
(* a boundary price in terms of three menus (demand, credit, yield), its     *)
(* invariance under scaling                                                  *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_BOUND_UNSCALE) and its extension      *)
(* from a normalized cross section to all prices (_BOUNDARY_BOUND_ALL), and  *)
(* the existence of coupons near a reference price with a unit wire          *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_COUPONS).                                      *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_boundary_bound k Bs U gm R D C Y q            *)
(*                     the inner/outer alternative for the boundary price q  *)
(*                                                                           *)
(* Encoding (menus and pay of Tensor/tr_schanuel_tensor_price_menu.ml;       *)
(* prices, scaling, widths and the price topology of                         *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - A menu is a set in tr_schanuel_tensor_price_menu k                      *)
(*   (tr_schanuel_tensor_price_menu_on k s for menus supported in a site     *)
(*   set s); the pay of the price p on the menu m is                         *)
(*   tr_schanuel_tensor_price_price_pay p m; products, powers and sup of     *)
(*   menus are tr_schanuel_tensor_price_set_mul,                             *)
(*   tr_schanuel_tensor_price_set_pow, UNION.                                *)
(* - The boundary is a finite site set Bs:S->bool; the width of q is the     *)
(*   width over Bs with the identity; menus are supported in Bs.             *)
(* - The scaling of q by t is tr_schanuel_tensor_price_price_scale k q t;    *)
(*   U is a set of prices; that U is a neighbourhood of p is the             *)
(*   basic-neighbourhood form of Tensor/tr_schanuel_cube_basic.ml (finite    *)
(*   set Fs of objects supported in Bs, e > 0); compactness and continuity   *)
(*   are compact_in and continuous_map for the price topology                *)
(*   tr_schanuel_tensor_price_price_topology k.                              *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_PENALTY: that p is away from R is stated as:  *)
(*   every q in R differs from p on a menu supported in the site set s of    *)
(*   the menus (for s = UNIV this is p not in R); the penalty menus are      *)
(*   supported in s.                                                         *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_COUPONS: no law of prices is a hypothesis;    *)
(*   the quantifier over the prices q ranges over the prices on the type S.  *)
(* - The lemmas whose names end in _LEMMA are internal to the proofs.        *)
(* - The proofs use theorems of Tensor/tr_schanuel_tensor_price_labels.ml:   *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT, _PRICE_D_WIDTH, _PRICE_COST,    *)
(*   _COIN_NE and _LABELS_TOPSPACE_PRICE. The proof of                       *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_COUPONS applies                               *)
(*   TR_SCHANUEL_TENSOR_HEIGHT_PENALTY to a compact set of prices with       *)
(*   bounded wire distances on all sites, reached by pulling a price back    *)
(*   along a retraction onto Bs.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_menu.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEPARATE_LT_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) q base x.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_is_price k q /\
        base IN tr_schanuel_tensor_price_menu_on k s /\
        x IN tr_schanuel_tensor_price_menu_on k s /\
        tr_schanuel_tensor_price_price_pay q base =
        tr_schanuel_tensor_price_price_pay p base /\
        &0 < tr_schanuel_tensor_price_price_pay p base /\
        tr_schanuel_tensor_price_price_pay p x <
        tr_schanuel_tensor_price_price_pay q x
        ==> ?y z. y IN tr_schanuel_tensor_price_menu_on k s /\
                  z IN tr_schanuel_tensor_price_menu_on k s /\
                  tr_schanuel_tensor_price_price_pay p y <
                  tr_schanuel_tensor_price_price_pay p z /\
                  tr_schanuel_tensor_price_price_pay q z <
                  tr_schanuel_tensor_price_price_pay q y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                 `x:(S)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_NONNEG) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN DISCH_TAC THEN
  ABBREV_TAC `P = tr_schanuel_tensor_price_price_pay
                    (p:(S)layout#(idx->A)->real) base` THEN
  ABBREV_TAC `a = tr_schanuel_tensor_price_price_pay
                    (p:(S)layout#(idx->A)->real) x` THEN
  ABBREV_TAC `b = tr_schanuel_tensor_price_price_pay
                    (q:(S)layout#(idx->A)->real) x` THEN
  MP_TAC(SPEC `P / (b - a)` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  MP_TAC(SPEC `(&d * a) / P` FLOOR_POS) THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE];
    DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_pow k (x:(S)layout#(idx->A)->bool) d`;
    `tr_schanuel_tensor_price_set_pow k (base:(S)layout#(idx->A)->bool) (n + 1)`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_POW; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW;
    REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS; FLOOR]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEPARATE_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) q base m.
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_is_price k q /\
        base IN tr_schanuel_tensor_price_menu_on k s /\
        m IN tr_schanuel_tensor_price_menu_on k s /\
        tr_schanuel_tensor_price_price_pay q base =
        tr_schanuel_tensor_price_price_pay p base /\
        &0 < tr_schanuel_tensor_price_price_pay p base /\
        ~(tr_schanuel_tensor_price_price_pay q m =
          tr_schanuel_tensor_price_price_pay p m)
        ==> ?y z. y IN tr_schanuel_tensor_price_menu_on k s /\
                  z IN tr_schanuel_tensor_price_menu_on k s /\
                  tr_schanuel_tensor_price_price_pay p y <
                  tr_schanuel_tensor_price_price_pay p z /\
                  tr_schanuel_tensor_price_price_pay q z <
                  tr_schanuel_tensor_price_price_pay q y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEPARATE_LT_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_LOCAL_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) q base (f:((S)layout#(idx->A)->real)->real).
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_is_price k q /\
        base IN tr_schanuel_tensor_price_menu_on k s /\
        &0 < tr_schanuel_tensor_price_price_pay p base /\
        tr_schanuel_tensor_price_price_pay q base =
        tr_schanuel_tensor_price_price_pay p base /\
        (?m. m IN tr_schanuel_tensor_price_menu_on k s /\
             ~(tr_schanuel_tensor_price_price_pay q m =
               tr_schanuel_tensor_price_price_pay p m))
        ==> ?x y. x IN tr_schanuel_tensor_price_menu_on k s /\
                  y IN tr_schanuel_tensor_price_menu_on k s /\
                  tr_schanuel_tensor_price_price_pay p x =
                  tr_schanuel_tensor_price_price_pay p y /\
                  (!q'. tr_schanuel_tensor_price_is_price k q'
                        ==> tr_schanuel_tensor_price_price_pay q' x <=
                            tr_schanuel_tensor_price_price_pay q' y) /\
                  f q < tr_schanuel_tensor_price_price_pay q y -
                        tr_schanuel_tensor_price_price_pay q x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEPARATE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(S)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `v:(S)layout#(idx->A)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `(f:((S)layout#(idx->A)->real)->real) q /
               (tr_schanuel_tensor_price_price_pay q u -
                tr_schanuel_tensor_price_price_pay q v)` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `(f:((S)layout#(idx->A)->real)->real) q <
    &n * (tr_schanuel_tensor_price_price_pay q u -
          tr_schanuel_tensor_price_price_pay q v)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_SUB_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_set_pow k (u:(S)layout#(idx->A)->bool) n IN
    tr_schanuel_tensor_price_menu k /\
    tr_schanuel_tensor_price_set_pow k (v:(S)layout#(idx->A)->bool) n IN
    tr_schanuel_tensor_price_menu k /\
    u IN tr_schanuel_tensor_price_menu k /\
    v IN tr_schanuel_tensor_price_menu k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS; TR_SCHANUEL_TENSOR_PRICE_MENU_POW];
      ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_pow k (v:(S)layout#(idx->A)->bool) n`;
    `tr_schanuel_tensor_price_set_pow k (v:(S)layout#(idx->A)->bool) n UNION
     tr_schanuel_tensor_price_set_pow k (u:(S)layout#(idx->A)->bool) n`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SUP;
               TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SUP; TR_SCHANUEL_TENSOR_PRICE_MENU_POW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= a ==> a = max a b`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    REWRITE_TAC[REAL_ARITH `a <= max a b`];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_COMBINE_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real)
    (Cs:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->bool).
        field k /\ tr_schanuel_tensor_price_is_price k p /\ FINITE Cs /\
        (!c. c IN Cs
             ==> FST c IN tr_schanuel_tensor_price_menu_on k s /\
                 SND c IN tr_schanuel_tensor_price_menu_on k s /\
                 tr_schanuel_tensor_price_price_pay p (FST c) =
                 tr_schanuel_tensor_price_price_pay p (SND c) /\
                 (!q. tr_schanuel_tensor_price_is_price k q
                      ==> tr_schanuel_tensor_price_price_pay q (FST c) <=
                          tr_schanuel_tensor_price_price_pay q (SND c)))
        ==> ?x y. x IN tr_schanuel_tensor_price_menu_on k s /\
                  y IN tr_schanuel_tensor_price_menu_on k s /\
                  tr_schanuel_tensor_price_price_pay p x =
                  tr_schanuel_tensor_price_price_pay p y /\
                  (!q. tr_schanuel_tensor_price_is_price k q
                       ==> tr_schanuel_tensor_price_price_pay q x <=
                           tr_schanuel_tensor_price_price_pay q y) /\
                  (!c q. c IN Cs /\ tr_schanuel_tensor_price_is_price k q
                         ==> tr_schanuel_tensor_price_price_pay q (SND c) -
                             tr_schanuel_tensor_price_price_pay q (FST c) <=
                             tr_schanuel_tensor_price_price_pay q y -
                             tr_schanuel_tensor_price_price_pay q x)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  ONCE_REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    REPEAT(EXISTS_TAC `{tr_schanuel_tensor_price_obj_one (k:A ring)
                         :(S)layout#(idx->A)}`) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ONE; REAL_LE_REFL; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)`;
    `Cs:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "H")) THEN
  USE_THEN "H" (fun h -> REMOVE_THEN "ih" (fun ih -> MP_TAC(MP ih h))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(S)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `y:(S)layout#(idx->A)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "dom"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul k (x:(S)layout#(idx->A)->bool)
       (FST(c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)))`;
    `tr_schanuel_tensor_price_set_mul k (y:(S)layout#(idx->A)->bool)
       (SND(c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)))`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL;
    TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PENALTY = prove
 (`!(k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) base R f.
        tr_schanuel_tensor_price_is_price k p /\
        base IN tr_schanuel_tensor_price_menu_on k s /\
        &0 < tr_schanuel_tensor_price_price_pay p base /\
        compact_in (tr_schanuel_tensor_price_price_topology k) R /\
        (!q. q IN R
             ==> tr_schanuel_tensor_price_price_pay q base =
                 tr_schanuel_tensor_price_price_pay p base) /\
        (!q. q IN R
             ==> ?m. m IN tr_schanuel_tensor_price_menu_on k s /\
                     ~(tr_schanuel_tensor_price_price_pay q m =
                       tr_schanuel_tensor_price_price_pay p m)) /\
        continuous_map (tr_schanuel_tensor_price_price_topology k,euclideanreal) f
        ==> ?x y. x IN tr_schanuel_tensor_price_menu_on k s /\
                  y IN tr_schanuel_tensor_price_menu_on k s /\
                  tr_schanuel_tensor_price_price_pay p x =
                  tr_schanuel_tensor_price_price_pay p y /\
                  (!q. tr_schanuel_tensor_price_is_price k q
                       ==> tr_schanuel_tensor_price_price_pay q x <=
                           tr_schanuel_tensor_price_price_pay q y) /\
                  (!q. q IN R
                       ==> f q <= tr_schanuel_tensor_price_price_pay q y -
                                 tr_schanuel_tensor_price_price_pay q x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN R ==> tr_schanuel_tensor_price_is_price (k:A ring)
                     (q:(S)layout#(idx->A)->real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
     TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = {c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool) |
         FST c IN tr_schanuel_tensor_price_menu_on k s /\
         SND c IN tr_schanuel_tensor_price_menu_on k s /\
         tr_schanuel_tensor_price_price_pay p (FST c) =
         tr_schanuel_tensor_price_price_pay p (SND c) /\
         (!q. tr_schanuel_tensor_price_is_price k q
              ==> tr_schanuel_tensor_price_price_pay q (FST c) <=
                  tr_schanuel_tensor_price_price_pay q (SND c))}` THEN
  ABBREV_TAC
   `V = \c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool).
          {q | q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
               (f:((S)layout#(idx->A)->real)->real) q <
               tr_schanuel_tensor_price_price_pay q (SND c) -
               tr_schanuel_tensor_price_price_pay q (FST c)}` THEN
  UNDISCH_TAC `compact_in (tr_schanuel_tensor_price_price_topology k)
                 (R:((S)layout#(idx->A)->real)->bool)` THEN
  REWRITE_TAC[compact_in] THEN
  DISCH_THEN(MP_TAC o SPEC
    `IMAGE (V:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->
              ((S)layout#(idx->A)->real)->bool) G` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN EXPAND_TAC "G" THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)` THEN
      STRIP_TAC THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_REAL_LT THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_SUB;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `q:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_LOCAL_LEMMA) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      EXISTS_TAC `(x:(S)layout#(idx->A)->bool,y:(S)layout#(idx->A)->bool)` THEN
      EXPAND_TAC "G" THEN EXPAND_TAC "V" THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
        TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ws:(((S)layout#(idx->A)->real)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`V:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->
       ((S)layout#(idx->A)->real)->bool`;
    `G:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->bool`;
    `Ws:(((S)layout#(idx->A)->real)->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `Cs:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_COMBINE_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)) IN G`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:(S)layout#(idx->A)->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:(S)layout#(idx->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dom"))))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?c. c IN Cs /\
        (q:(S)layout#(idx->A)->real) IN
        (V:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->
             ((S)layout#(idx->A)->real)->bool) c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(R:((S)layout#(idx->A)->real)->bool) SUBSET UNIONS Ws` THEN
    UNDISCH_TAC
     `Ws = IMAGE (V:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->
                    ((S)layout#(idx->A)->real)->bool) Cs` THEN
    UNDISCH_TAC `(q:(S)layout#(idx->A)->real) IN R` THEN SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(q:(S)layout#(idx->A)->real) IN
    (V:((S)layout#(idx->A)->bool)#((S)layout#(idx->A)->bool)->
         ((S)layout#(idx->A)->real)->bool) c` THEN
  EXPAND_TAC "V" THEN ASM_SMT_TAC[]);;

let tr_schanuel_tensor_height_boundary_bound = new_definition
 `tr_schanuel_tensor_height_boundary_bound (k:A ring) (Bs:S->bool)
     (U:((S)layout#(idx->A)->real)->bool) (gm:real) (R:real)
     (D:(S)layout#(idx->A)->bool) (C:(S)layout#(idx->A)->bool)
     (Y:(S)layout#(idx->A)->bool) (q:(S)layout#(idx->A)->real) <=>
    (?t. &0 < t /\ tr_schanuel_tensor_price_price_scale k q t IN U /\
         t * tr_schanuel_tensor_price_price_pay q D <=
         t * tr_schanuel_tensor_price_price_pay q C + (gm - &1) /\
         t * tr_schanuel_tensor_price_price_pay q C + (gm - &10) <=
         t * tr_schanuel_tensor_price_price_pay q Y) \/
    (tr_schanuel_tensor_price_price_pay q D <=
     tr_schanuel_tensor_price_price_pay q C /\
     tr_schanuel_tensor_price_price_pay q C +
     R * tr_schanuel_tensor_price_price_width k q Bs (\a. a) <=
     tr_schanuel_tensor_price_price_pay q Y)`;;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SCALE_SCALE_LEMMA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) t u.
        tr_schanuel_tensor_price_price_scale k
          (tr_schanuel_tensor_price_price_scale k p t) u =
        tr_schanuel_tensor_price_price_scale k p (u * t)`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_scale; RESTRICTION; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_ASSOC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SCALE_ONE_LEMMA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_scale k p (&1) = p`,
  REWRITE_TAC[tr_schanuel_tensor_price_is_price; IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_scale; RESTRICTION; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_BOUND_UNSCALE = prove
 (`!(k:A ring) (Bs:S->bool) U gm R D C Y p t.
        FINITE Bs /\ tr_schanuel_tensor_price_is_price k p /\ &0 < t /\
        D IN tr_schanuel_tensor_price_menu k /\
        C IN tr_schanuel_tensor_price_menu k /\
        Y IN tr_schanuel_tensor_price_menu k /\
        tr_schanuel_tensor_height_boundary_bound k Bs U gm R D C Y
          (tr_schanuel_tensor_price_price_scale k p t)
        ==> tr_schanuel_tensor_height_boundary_bound k Bs U gm R D C Y p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_boundary_bound;
              TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SCALE_SCALE_LEMMA;
              TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_SCALE] THEN
  SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SCALE] THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    DISJ2_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_ARITH
      `t * c + r * (t * w) = t * (c + r * w)`]) THEN
    ASM_MESON_TAC[REAL_LE_LMUL_EQ]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_ZERO_WIDTH_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) (p:(S)layout#(idx->A)->real) x.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Bs /\
        tr_schanuel_tensor_price_price_width k p Bs (\a. a) = &0 /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET Bs
        ==> p x = &0`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; TR_SCHANUEL_TENSOR_PRICE_PRICE_COST; IMAGE_ID;
    tr_schanuel_tensor_price_obj_supp]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_BOUND_ALL = prove
 (`!(k:A ring) (Bs:S->bool) U gm R D C Y w.
        field k /\ FINITE Bs /\ &0 < w /\
        D IN tr_schanuel_tensor_price_menu_on k Bs /\
        C IN tr_schanuel_tensor_price_menu_on k Bs /\
        Y IN tr_schanuel_tensor_price_menu_on k Bs /\
        (!q. tr_schanuel_tensor_price_is_price k q /\
             tr_schanuel_tensor_price_price_width k q Bs (\a. a) = w
             ==> tr_schanuel_tensor_height_boundary_bound k Bs U gm R D C Y q)
        ==> !p. tr_schanuel_tensor_price_is_price k p
                ==> tr_schanuel_tensor_height_boundary_bound k Bs U gm R D C Y p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `p:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `Bs:S->bool`; `\a:S. a`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= x <=> x = &0 \/ &0 < x`] THEN STRIP_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_height_boundary_bound; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_NONNEG; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE;
      TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_ZERO_WIDTH_LEMMA; REAL_MUL_RZERO; REAL_ADD_RID];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_BOUND_UNSCALE THEN
    EXISTS_TAC `w / tr_schanuel_tensor_price_price_width k
                      (p:(S)layout#(idx->A)->real) Bs (\a:S. a)` THEN
    ASM_SMT_TAC[REAL_LT_DIV; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_SCALE;
        REAL_DIV_RMUL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_EDGE_SUPP_LEMMA = prove
 (`!(k:A ring) (a:S) b X.
        FINITE X
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b X)) SUBSET {a,b}`,
  MATCH_ACCEPT_TAC TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_OPEN_CONJ_LEMMA = prove
 (`!(top:B topology) P Q.
        open_in top {x | x IN topspace top /\ P x} /\
        open_in top {x | x IN topspace top /\ Q x}
        ==> open_in top {x | x IN topspace top /\ P x /\ Q x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN topspace top /\ P x /\ Q x} =
                {x | x IN topspace top /\ P x} INTER
                {x:B | x IN topspace top /\ Q x}`
  SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[OPEN_IN_INTER]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_AGREE_PAY_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) (q1:(S)layout#(idx->A)->real) q2 m.
        (!x. x IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k x SUBSET Bs
             ==> q1 x = q2 x) /\
        m IN tr_schanuel_tensor_price_menu_on k Bs
        ==> tr_schanuel_tensor_price_price_pay q1 m =
            tr_schanuel_tensor_price_price_pay q2 m`,
  MATCH_ACCEPT_TAC TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_AGREE_PAY_LEMMA);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SINGLE_AGREE_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) (q1:(S)layout#(idx->A)->real) q2.
        tr_schanuel_tensor_price_is_price k q1 /\
        tr_schanuel_tensor_price_is_price k q2 /\
        (!m. m IN tr_schanuel_tensor_price_menu_on k Bs
             ==> tr_schanuel_tensor_price_price_pay q1 m =
                 tr_schanuel_tensor_price_price_pay q2 m)
        ==> !x. x IN tr_schanuel_tensor_price_obj k /\
                tr_schanuel_tensor_price_obj_supp k x SUBSET Bs
                ==> q1 x = q2 x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_RETRACT_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) (q:(S)layout#(idx->A)->real) a.
        tr_schanuel_tensor_price_is_price k q /\ FINITE Bs /\ a IN Bs
        ==> ?q'. tr_schanuel_tensor_price_is_price k q' /\
                 (!x. x IN tr_schanuel_tensor_price_obj k /\
                      tr_schanuel_tensor_price_obj_supp k x SUBSET Bs
                      ==> q' x = q x) /\
                 (!a' b'. tr_schanuel_tensor_price_price_d k q' a' b' <=
                          tr_schanuel_tensor_price_price_width k q Bs (\s. s))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_pull k (q:(S)layout#(idx->A)->real)
                (\s:S. if s IN Bs then s else a)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
               TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:(S)layout#(idx->A)->real`; `Bs:S->bool`; `\s:S. s`;
                   `if (a':S) IN Bs then a' else a`; `if (b':S) IN Bs then b' else a`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH) THEN
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_ANCHOR_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) a b.
        field k /\ a IN Bs /\ b IN Bs
        ==> ?A0:(S)layout#(idx->A)->bool.
              A0 IN tr_schanuel_tensor_price_menu_on k Bs /\
              !q. tr_schanuel_tensor_price_price_pay q A0 =
                  tr_schanuel_tensor_price_price_d k q a b`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{tr_schanuel_tensor_price_raw_obj (k:A ring)
                 (tr_schanuel_tensor_price_raw_edge k (a:S) b (ixnums 2))
               :(S)layout#(idx->A)}` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE; tr_schanuel_tensor_price_price_d;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE; TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2;
      TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_EDGE_SUPP_LEMMA]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_RULER_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool).
        field k /\ FINITE Bs
        ==> ?B0:(S)layout#(idx->A)->bool.
              B0 IN tr_schanuel_tensor_price_menu_on k Bs /\
              !q. tr_schanuel_tensor_price_price_pay q B0 =
                  tr_schanuel_tensor_price_price_width k q Bs (\s. s)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE; tr_schanuel_tensor_price_price_width;
    tr_schanuel_tensor_price_coin; TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE;
    TR_SCHANUEL_TENSOR_PRICE_COIN_NE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEED_LEMMA = prove
 (`!(k:A ring) (Bs:S->bool) (p:(S)layout#(idx->A)->real) a b gm.
        field k /\ a IN Bs /\ b IN Bs /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_d k p a b = &1 /\ &0 <= gm
        ==> ?dd cc yy.
              dd IN tr_schanuel_tensor_price_menu_on k Bs /\
              cc IN tr_schanuel_tensor_price_menu_on k Bs /\
              yy IN tr_schanuel_tensor_price_menu_on k Bs /\
              tr_schanuel_tensor_price_price_pay p yy <
              tr_schanuel_tensor_price_price_pay p dd /\
              tr_schanuel_tensor_price_price_pay p dd <
              tr_schanuel_tensor_price_price_pay p cc + (gm - &1) /\
              tr_schanuel_tensor_price_price_pay p cc + (gm - &10) <
              tr_schanuel_tensor_price_price_pay p yy`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_ANCHOR_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:(S)layout#(idx->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `gm:real` FLOOR_POS) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_pow k (A0:(S)layout#(idx->A)->bool) (n + 1)`;
    `tr_schanuel_tensor_price_set_pow k (A0:(S)layout#(idx->A)->bool) 4`;
    `tr_schanuel_tensor_price_set_pow k (A0:(S)layout#(idx->A)->bool) n`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_POW; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW; FLOOR;
    TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_NBHD_OPEN_LEMMA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) Fs e dd cc yy gm.
        FINITE Fs /\
        dd IN tr_schanuel_tensor_price_menu k /\
        cc IN tr_schanuel_tensor_price_menu k /\
        yy IN tr_schanuel_tensor_price_menu k
        ==> open_in (tr_schanuel_tensor_price_price_topology k)
              {q | q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
                   (!x. x IN Fs ==> abs(q x - p x) < e) /\
                   tr_schanuel_tensor_price_price_pay q dd <
                   tr_schanuel_tensor_price_price_pay q cc + (gm - &1) /\
                   tr_schanuel_tensor_price_price_pay q cc + (gm - &10) <
                   tr_schanuel_tensor_price_price_pay q yy}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_OPEN_CONJ_LEMMA THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_FORALL_IN THEN ASM_SIMP_TAC[OPEN_IN_CONTINUOUS_MAP_REAL_LT;
      CONTINUOUS_MAP_REAL_ABS; CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_CONST;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_OPEN_CONJ_LEMMA THEN
    ASM_SIMP_TAC[OPEN_IN_CONTINUOUS_MAP_REAL_LT; CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_CONST;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_COUPONS = prove
 (`!(k:A ring) (Bs:S->bool) (p:(S)layout#(idx->A)->real) a b U gm R.
        field k /\ FINITE Bs /\ a IN Bs /\ b IN Bs /\
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_d k p a b = &1 /\
        (?(Fs:(S)layout#(idx->A)->bool) e.
            FINITE Fs /\ &0 < e /\
            (!x. x IN Fs
                 ==> x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET Bs) /\
            (!q. tr_schanuel_tensor_price_is_price k q /\
                 (!x. x IN Fs ==> abs(q x - p x) < e)
                 ==> q IN U)) /\
        &0 <= gm
        ==> ?D C Y. D IN tr_schanuel_tensor_price_menu_on k Bs /\
                    C IN tr_schanuel_tensor_price_menu_on k Bs /\
                    Y IN tr_schanuel_tensor_price_menu_on k Bs /\
                    tr_schanuel_tensor_price_price_pay p Y <
                    tr_schanuel_tensor_price_price_pay p D /\
                    !q. tr_schanuel_tensor_price_is_price k q
                        ==> tr_schanuel_tensor_height_boundary_bound k Bs U
                              gm R D C Y q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:(S)layout#(idx->A)->bool` (X_CHOOSE_THEN `e:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "Fs") (LABEL_TAC "U")))))) THEN
  ABBREV_TAC `w = tr_schanuel_tensor_price_price_width k
                    (p:(S)layout#(idx->A)->real) Bs (\s:S. s)` THEN
  SUBGOAL_THEN `&1 <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_WIDTH];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SEED_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:(S)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `cc:(S)layout#(idx->A)->bool`
      (X_CHOOSE_THEN `yy:(S)layout#(idx->A)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_RULER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:(S)layout#(idx->A)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B0"))) THEN
  SUBGOAL_THEN
   `(dd:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (cc:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (yy:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k /\
    (B0:(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]; ALL_TAC] THEN
  ABBREV_TAC
   `N0 = {q | q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
              (!x. x IN Fs ==> abs(q x - (p:(S)layout#(idx->A)->real) x) < e) /\
              tr_schanuel_tensor_price_price_pay q dd <
              tr_schanuel_tensor_price_price_pay q cc + (gm - &1) /\
              tr_schanuel_tensor_price_price_pay q cc + (gm - &10) <
              tr_schanuel_tensor_price_price_pay q yy}` THEN
  SUBGOAL_THEN `open_in (tr_schanuel_tensor_price_price_topology k)
                  (N0:((S)layout#(idx->A)->real)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_NBHD_OPEN_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q1 q2. tr_schanuel_tensor_price_is_price k q1 /\
            tr_schanuel_tensor_price_is_price k q2 /\
            (!x. x IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET Bs
                 ==> q1 x = q2 x)
            ==> (q1 IN N0 <=> (q2:(S)layout#(idx->A)->real) IN N0)`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "N0" THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC; TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_AGREE_PAY_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(S)layout#(idx->A)->real) IN N0` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
    ALL_TAC] THEN
  ABBREV_TAC
   `Rc = ({q:(S)layout#(idx->A)->real | q IN tr_schanuel_tensor_price_price k /\
               !a b. tr_schanuel_tensor_price_price_d k q a b <= w} INTER
          {q:(S)layout#(idx->A)->real |
               q IN topspace (tr_schanuel_tensor_price_price_topology k) /\
               tr_schanuel_tensor_price_price_pay q B0 IN {w}}) DIFF
         (N0:((S)layout#(idx->A)->real)->bool)` THEN
  SUBGOAL_THEN `compact_in (tr_schanuel_tensor_price_price_topology k)
                  (Rc:((S)layout#(idx->A)->real)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `\a:S b:S. (w:real)`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT) THEN
    ASM_SMT_TAC[CLOSED_COMPACT_IN; CLOSED_IN_DIFF; CLOSED_IN_INTER; COMPACT_IN_IMP_CLOSED_IN;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_HAUSDORFF; TR_SCHANUEL_TENSOR_PRICE_BASIC_CLOSED_IN_PREIMAGE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS; REAL_CLOSED_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN Rc <=>
        tr_schanuel_tensor_price_is_price k q /\
        (!a b. tr_schanuel_tensor_price_price_d k q a b <= w) /\
        tr_schanuel_tensor_price_price_width k q Bs (\s:S. s) = w /\
        ~((q:(S)layout#(idx->A)->real) IN N0)`
  (LABEL_TAC "Rc") THENL
   [EXPAND_TAC "Rc" THEN
    REWRITE_TAC[IN_DIFF; IN_INTER; IN_ELIM_THM; IN_SING;
                TR_SCHANUEL_TENSOR_PRICE_LABELS_TOPSPACE_PRICE;
                TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f0 = \q:(S)layout#(idx->A)->real.
           max (tr_schanuel_tensor_price_price_pay q dd -
                tr_schanuel_tensor_price_price_pay q cc)
               (tr_schanuel_tensor_price_price_pay q cc +
                R * tr_schanuel_tensor_price_price_pay q B0 -
                tr_schanuel_tensor_price_price_pay q yy)` THEN
  MP_TAC(ISPECL [`k:A ring`; `Bs:S->bool`; `p:(S)layout#(idx->A)->real`;
                 `B0:(S)layout#(idx->A)->bool`;
                 `Rc:((S)layout#(idx->A)->real)->bool`;
                 `f0:((S)layout#(idx->A)->real)->real`]
    TR_SCHANUEL_TENSOR_HEIGHT_PENALTY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SINGLE_AGREE_LEMMA];
      EXPAND_TAC "f0" THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
      CONJ_TAC THEN
      REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC) ORELSE
             (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) ORELSE
             MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL) THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:(S)layout#(idx->A)->bool`
    (X_CHOOSE_THEN `z0:(S)layout#(idx->A)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mono")
          (LABEL_TAC "big"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul k
       (tr_schanuel_tensor_price_set_mul k dd x0)
       (x0:(S)layout#(idx->A)->bool)`;
    `tr_schanuel_tensor_price_set_mul k
       (tr_schanuel_tensor_price_set_mul k cc x0)
       (z0:(S)layout#(idx->A)->bool)`;
    `tr_schanuel_tensor_price_set_mul k
       (tr_schanuel_tensor_price_set_mul k yy z0)
       (z0:(S)layout#(idx->A)->bool)`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL;
               TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_BOUND_ALL THEN
  EXISTS_TAC `w:real` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_MUL;
               REAL_ARITH `&1 <= w ==> &0 < w`] THEN
  X_GEN_TAC `q:(S)layout#(idx->A)->real` THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_boundary_bound] THEN
  ASM_CASES_TAC `(q:(S)layout#(idx->A)->real) IN N0` THENL
   [DISJ1_TAC THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_SCALE_ONE_LEMMA;
                 REAL_LT_01; REAL_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL;
                 TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL;
                   TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN
    UNDISCH_TAC `(q:(S)layout#(idx->A)->real) IN N0` THEN
    EXPAND_TAC "N0" THEN ASM_SMT_TAC[];
    DISJ2_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_RETRACT_LEMMA) THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_BOUNDARY_AGREE_PAY_LEMMA;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL; TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL;
        TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]]);;
