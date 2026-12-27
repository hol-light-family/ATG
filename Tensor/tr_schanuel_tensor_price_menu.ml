(* ========================================================================= *)
(* The menu semiring. A menu is a finite live set of objects; menus form a   *)
(* commutative monoid (pointwise products, unit the singleton of 1) with     *)
(* joins (unions) over which products distribute, the asymptotic order is a  *)
(* compatible preorder on menus, and the cost of a menu at a price (the      *)
(* maximum over the menu) is a tropical price. Conversely every tropical     *)
(* price on menus is the cost of a price, and the tropical comparison        *)
(* principle gives transactions between menus from price comparisons when a  *)
(* power order unit is available.                                            *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_menu k          the set of the menus           *)
(*   tr_schanuel_tensor_price_menu_on k s     the menus supported in s       *)
(*   tr_schanuel_tensor_price_menu_ops k s    the tuple of the monoid with   *)
(*                                            join on the menus supported    *)
(*                                            in s                           *)
(*   tr_schanuel_tensor_price_menu_r k        the asymptotic order on menus  *)
(*   tr_schanuel_tensor_price_price_pay p m   the cost of the menu m at the  *)
(*                                            price p                        *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml, and                   *)
(* Tensor/tr_tensor_tropical_separation.ml for the tropical notions).        *)
(* - The menus are the elements of the set tr_schanuel_tensor_price_menu k   *)
(*   of the finite live sets of objects. A menu IS its set, and its          *)
(*   operations are those of sets (membership by IN_SING, IN_IMAGE): the     *)
(*   menu of a single object x is the singleton of x, the unit is the        *)
(*   singleton of tr_schanuel_tensor_price_obj_one k, products and powers    *)
(*   are tr_schanuel_tensor_price_set_mul and _set_pow, the join is UNION,   *)
(*   and the image of a menu under a site map f is                           *)
(*   IMAGE (tr_schanuel_tensor_price_obj_map k f).                           *)
(* - The monoid with joins is the tuple                                      *)
(*   tr_schanuel_tensor_price_menu_ops k s = (_menu_on k s, singleton of 1,  *)
(*   _set_mul k, UNION), in the form of the tropical notions of              *)
(*   Tensor/tr_tensor_tropical_separation.ml. The elements of                *)
(*   tr_schanuel_tensor_price_menu_on k s are the menus whose objects are    *)
(*   supported in the site set s, and _menu_on k UNIV is _menu k             *)
(*   (TR_SCHANUEL_TENSOR_PRICE_MENU_ON_UNIV). The general theorems hold for  *)
(*   every s; TR_SCHANUEL_TENSOR_PRICE_MENU_COMPARE_OF_UNIT and              *)
(*   _PRICE_OF_TROPICAL need s nonempty.                                     *)
(* - tr_schanuel_tensor_price_price_pay p m is sup (IMAGE p m), the maximum  *)
(*   over the finite nonempty menu.                                          *)
(* - Tropical prices v and power units are tr_tensor_tropical_is_price and   *)
(*   tr_tensor_tropical_is_power_unit of                                     *)
(*   Tensor/tr_tensor_tropical_separation.ml at                              *)
(*   tr_schanuel_tensor_price_menu_ops k s and _menu_r k;                    *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL gives a price p with         *)
(*   v m = tr_schanuel_tensor_price_price_pay p m on _menu_on k s.           *)
(* - TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS: continuity on the price  *)
(*   topology tr_schanuel_tensor_price_price_topology k of                   *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml.                               *)
(* Auxiliary lemmas: TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS,                 *)
(* _MENU_FINITE_SET_MUL, _MENU_MENU_MUL and _MENU_MENU_POW (menus are closed *)
(* under products and powers), _MENU_ON_NONZERO, _MENU_TROPICAL_SINGLETONS   *)
(* and _MENU_TROPICAL_POW (the tropical power of the menu tuple is           *)
(* tr_schanuel_tensor_price_set_pow).                                        *)
(* TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL builds the price from v on     *)
(* singletons after a retraction of all sites onto the nonempty site set s.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 54 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_composition.ml";;
needs "Tensor/tr_tensor_tropical_separation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Menus and their monoid with join.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_menu = new_definition
 `tr_schanuel_tensor_price_menu (k:A ring) =
    {m:(S)layout#(idx->A)->bool |
       FINITE m /\ m SUBSET tr_schanuel_tensor_price_obj k /\
       tr_schanuel_tensor_price_live k m}`;;

let tr_schanuel_tensor_price_menu_on = new_definition
 `tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool) =
    {m:(S)layout#(idx->A)->bool |
       m IN tr_schanuel_tensor_price_menu k /\
       !x. x IN m ==> tr_schanuel_tensor_price_obj_supp k x SUBSET s}`;;

let tr_schanuel_tensor_price_menu_ops = new_definition
 `tr_schanuel_tensor_price_menu_ops (k:A ring) (s:S->bool) =
    (tr_schanuel_tensor_price_menu_on k s,
     {tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)},
     (tr_schanuel_tensor_price_set_mul k:((S)layout#(idx->A)->bool)->
        ((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)),
     (UNION):((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->
             ((S)layout#(idx->A)->bool))`;;

let tr_schanuel_tensor_price_menu_r = new_definition
 `tr_schanuel_tensor_price_menu_r (k:A ring) (m:(S)layout#(idx->A)->bool) n <=>
    tr_schanuel_tensor_price_asymptotic_order k m n`;;

let TR_SCHANUEL_TENSOR_PRICE_MENU_ON_UNIV = prove
 (`!k:A ring.
        tr_schanuel_tensor_price_menu_on k (:S) =
        tr_schanuel_tensor_price_menu k`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_on; SUBSET_UNIV; EXTENSION; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k ==> FINITE m`,
  SIMP_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k
        ==> m SUBSET tr_schanuel_tensor_price_obj k`,
  SIMP_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_live k m`,
  SIMP_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k ==> ~(m = {})`,
  REWRITE_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM;
              tr_schanuel_tensor_price_live] THEN
  SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE = prove
 (`!(k:A ring) (s:S->bool) x.
        x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s
        ==> {x} IN tr_schanuel_tensor_price_menu_on k s`,
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu;
              IN_ELIM_THM; FINITE_SING; SING_SUBSET; IN_SING;
              tr_schanuel_tensor_price_live] THEN
  MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE_SET_MUL = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        FINITE U /\ FINITE V
        ==> FINITE (tr_schanuel_tensor_price_set_mul k U V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_set_mul (k:A ring) (U:(S)layout#(idx->A)->bool) V =
    IMAGE (\p. tr_schanuel_tensor_price_obj_mul k (FST p) (SND p)) (U CROSS V)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_IMAGE;
                EXISTS_PAIR_THM; IN_CROSS] THEN MESON_TAC[];
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS]]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) n.
        FINITE U ==> FINITE (tr_schanuel_tensor_price_set_pow k U n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; FINITE_SING;
               TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE_SET_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_ONE = prove
 (`!(k:A ring) (s:S->bool).
        field k
        ==> {tr_schanuel_tensor_price_obj_one k} IN
            tr_schanuel_tensor_price_menu_on k s`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_MUL = prove
 (`!(k:A ring) (s:S->bool) m n.
        field k /\ m IN tr_schanuel_tensor_price_menu_on k s /\
        n IN tr_schanuel_tensor_price_menu_on k s
        ==> tr_schanuel_tensor_price_set_mul k m n IN
            tr_schanuel_tensor_price_menu_on k s`,
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE_SET_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET; TR_SCHANUEL_TENSOR_PRICE_LIVE_MUL;
    TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_POW = prove
 (`!(k:A ring) (s:S->bool) m n.
        field k /\ m IN tr_schanuel_tensor_price_menu_on k s
        ==> tr_schanuel_tensor_price_set_pow k m n IN
            tr_schanuel_tensor_price_menu_on k s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow;
               TR_SCHANUEL_TENSOR_PRICE_MENU_ONE;
               TR_SCHANUEL_TENSOR_PRICE_MENU_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_SUP = prove
 (`!(k:A ring) (s:S->bool) m n.
        m IN tr_schanuel_tensor_price_menu_on k s /\
        n IN tr_schanuel_tensor_price_menu_on k s
        ==> m UNION n IN tr_schanuel_tensor_price_menu_on k s`,
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu;
              IN_ELIM_THM; FINITE_UNION; UNION_SUBSET; IN_UNION;
              tr_schanuel_tensor_price_live] THEN
  MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_MUL_MEM = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool) n x y.
        x IN m /\ y IN n
        ==> tr_schanuel_tensor_price_obj_mul k x y IN
            tr_schanuel_tensor_price_set_mul k m n`,
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_MAP = prove
 (`!(k:A ring) (f:S->S') (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k
        ==> IMAGE (tr_schanuel_tensor_price_obj_map k f) m IN
            tr_schanuel_tensor_price_menu k`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu; IN_ELIM_THM; FINITE_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP; SUBSET; FORALL_IN_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS = prove
 (`!(k:A ring) (s:S->bool) m.
        m IN tr_schanuel_tensor_price_menu_on k s
        ==> m IN tr_schanuel_tensor_price_menu k /\ FINITE m /\
            m SUBSET tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_live k m /\ ~(m = {}) /\
            (!x. x IN m ==> tr_schanuel_tensor_price_obj_supp k x SUBSET s)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_on; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE; TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB = prove
 (`!(k:A ring) (s:S->bool).
        field k
        ==> tr_tensor_tropical_sup_distrib (tr_schanuel_tensor_price_menu_ops k s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_sup_distrib;
    tr_tensor_tropical_structure; TR_SCHANUEL_TENSOR_PRICE_MENU_ONE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_MUL; TR_SCHANUEL_TENSOR_PRICE_MENU_SUP;
    UNION_IDEMPOT] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SYM THEN
    ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ASSOC;
      TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_ONE THEN
    ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS];
    SET_TAC[];
    SET_TAC[];
    REWRITE_TAC[EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_UNION] THEN
    MESON_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_COMPATIBLE = prove
 (`!(k:A ring) (s:S->bool).
        field k
        ==> tr_tensor_tropical_compatible (tr_schanuel_tensor_price_menu_ops k s)
              (tr_schanuel_tensor_price_menu_r k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_compatible;
              tr_schanuel_tensor_price_menu_r] THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_SUB;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_TRANS;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_RIGHT;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_UNION;
    TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
    tr_schanuel_tensor_price_dominated; tr_schanuel_tensor_price_live;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The cost of a menu.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_price_pay = new_definition
 `tr_schanuel_tensor_price_price_pay (p:(S)layout#(idx->A)->real) m =
    sup (IMAGE p m)`;;

let TR_SCHANUEL_TENSOR_HEIGHT_COMPARISON_AGREE_PAY_LEMMA = prove
 (`!(k:A ring) (s0:S->bool) (q1:(S)layout#(idx->A)->real) q2 m.
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET s0
             ==> q1 y = q2 y) /\
        m IN tr_schanuel_tensor_price_menu_on k s0
        ==> tr_schanuel_tensor_price_price_pay q1 m =
            tr_schanuel_tensor_price_price_pay q2 m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_price_pay] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!(f:A->B) g s. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_CONTINUOUS = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool).
        m IN tr_schanuel_tensor_price_menu k
        ==> continuous_map (tr_schanuel_tensor_price_price_topology k,euclideanreal)
              (\p. tr_schanuel_tensor_price_price_pay p m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_pay] THEN
  SUBGOAL_THEN `FINITE (m:(S)layout#(idx->A)->bool) /\ ~(m = {})` MP_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE;
                  TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY];
    ALL_TAC] THEN
  SPEC_TAC(`m:(S)layout#(idx->A)->bool`,`m:(S)layout#(idx->A)->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:(S)layout#(idx->A)`; `n:(S)layout#(idx->A)->bool`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_CONTINUOUS_EVAL; CONTINUOUS_MAP_REAL_MAX]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m a.
        m IN tr_schanuel_tensor_price_menu k
        ==> (tr_schanuel_tensor_price_price_pay p m <= a <=>
             !x. x IN m ==> p x <= a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_schanuel_tensor_price_price_pay;
    REAL_SUP_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE; TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m x.
        m IN tr_schanuel_tensor_price_menu k /\ x IN m
        ==> p x <= tr_schanuel_tensor_price_price_pay p m`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k
        ==> ?x. x IN m /\ ~(x = tr_schanuel_tensor_price_obj_zero k) /\
                tr_schanuel_tensor_price_price_pay p m = p x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (p:(S)layout#(idx->A)->real) m` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY; IN_IMAGE; FORALL_IN_IMAGE;
    GSYM tr_schanuel_tensor_price_price_pay] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE; tr_schanuel_tensor_price_live;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE = prove
 (`!(p:(S)layout#(idx->A)->real) x.
        tr_schanuel_tensor_price_price_pay p {x} = p x`,
  REWRITE_TAC[tr_schanuel_tensor_price_price_pay; IMAGE_CLAUSES; SUP_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_NONNEG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k
        ==> &0 <= tr_schanuel_tensor_price_price_pay p m`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE_PAY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m n.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k /\
        n IN tr_schanuel_tensor_price_menu k
        ==> (tr_schanuel_tensor_price_price_pay p m <=
             tr_schanuel_tensor_price_price_pay p n <=>
             !x. x IN m ==> ?y. y IN n /\ p x <= p y)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_TX = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m n.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k /\
        n IN tr_schanuel_tensor_price_menu k /\
        tr_schanuel_tensor_price_asymptotic_order k m n
        ==> tr_schanuel_tensor_price_price_pay p m <=
            tr_schanuel_tensor_price_price_pay p n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE_PAY] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_TX; TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_LIVE; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_SMALLER]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool) n.
        field k /\ m IN tr_schanuel_tensor_price_menu k /\
        n IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_set_mul k m n IN
            tr_schanuel_tensor_price_menu k`,
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_MENU_ON_UNIV;
              TR_SCHANUEL_TENSOR_PRICE_MENU_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_POW = prove
 (`!(k:A ring) (m:(S)layout#(idx->A)->bool) n.
        field k /\ m IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_set_pow k m n IN
            tr_schanuel_tensor_price_menu k`,
  REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_MENU_ON_UNIV;
              TR_SCHANUEL_TENSOR_PRICE_MENU_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m n.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k /\
        n IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_price_pay p
              (tr_schanuel_tensor_price_set_mul k m n) =
            tr_schanuel_tensor_price_price_pay p m +
            tr_schanuel_tensor_price_price_pay p n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE;
     TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE;
       TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET; TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY;
      TR_SCHANUEL_TENSOR_PRICE_MENU_MUL_MEM; TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET;
        TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_MUL]]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SUP = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m n.
        m IN tr_schanuel_tensor_price_menu k /\
        n IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_price_pay p (m UNION n) =
            max (tr_schanuel_tensor_price_price_pay p m)
                (tr_schanuel_tensor_price_price_pay p n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_pay; IMAGE_UNION; SUP_UNION; IMAGE_EQ_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_MENU_NONEMPTY; SUP_FINITE; FINITE_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_FINITE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_TROPICAL = prove
 (`!(k:A ring) (s:S->bool) p.
        tr_schanuel_tensor_price_is_price k p
        ==> tr_tensor_tropical_is_price (tr_schanuel_tensor_price_menu_ops k s)
              (tr_schanuel_tensor_price_menu_r k)
              (\m. tr_schanuel_tensor_price_price_pay p m)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_price;
    tr_schanuel_tensor_price_menu_r; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_TX;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SUP;
    TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ONE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p
        ==> tr_schanuel_tensor_price_price_pay p
              {tr_schanuel_tensor_price_obj_one k} = &0`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SINGLE;
           TR_SCHANUEL_TENSOR_PRICE_PRICE_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_POW = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m n.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_price_pay p
              (tr_schanuel_tensor_price_set_pow k m n) =
            &n * tr_schanuel_tensor_price_price_pay p m`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; REAL_MUL_LZERO;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_MUL;
    TR_SCHANUEL_TENSOR_PRICE_MENU_MENU_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_PULL = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:S'->S) m.
        tr_schanuel_tensor_price_is_price k p /\
        m IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_price_pay
              (tr_schanuel_tensor_price_price_pull k p f) m =
            tr_schanuel_tensor_price_price_pay p
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_pay] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:B->real) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[o_THM; TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_SCALE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) c m.
        tr_schanuel_tensor_price_is_price k p /\ &0 <= c /\
        m IN tr_schanuel_tensor_price_menu k
        ==> tr_schanuel_tensor_price_price_pay
              (tr_schanuel_tensor_price_price_scale k p c) m =
            c * tr_schanuel_tensor_price_price_pay p m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_LE; REAL_LE_LMUL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE;
    REAL_LE_TRANS; TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
      TR_SCHANUEL_TENSOR_PRICE_MENU_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Unbundling tropical prices.                                               *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE_LE = prove
 (`!(k:A ring) (s:S->bool) v x m.
        field k /\
        tr_tensor_tropical_is_price (tr_schanuel_tensor_price_menu_ops k s)
          (tr_schanuel_tensor_price_menu_r k) v /\
        m IN tr_schanuel_tensor_price_menu_on k s /\ x IN m /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> v {x} <= v m`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_price;
    tr_schanuel_tensor_price_menu_r; TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_SUB]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_ON_NONZERO = prove
 (`!(k:A ring) (s:S->bool) Ts.
        FINITE Ts /\ ~(Ts = {}) /\
        (!x. x IN Ts
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 ~(x = tr_schanuel_tensor_price_obj_zero k) /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET s)
        ==> Ts IN tr_schanuel_tensor_price_menu_on k s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu;
              IN_ELIM_THM; tr_schanuel_tensor_price_live] THEN
  ASM_SIMP_TAC[SUBSET] THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_TROPICAL_SINGLETONS = prove
 (`!(k:A ring) (s:S->bool) v Ts.
        field k /\
        tr_tensor_tropical_is_price (tr_schanuel_tensor_price_menu_ops k s)
          (tr_schanuel_tensor_price_menu_r k) v /\
        FINITE Ts /\ ~(Ts = {}) /\
        (!x. x IN Ts
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 ~(x = tr_schanuel_tensor_price_obj_zero k) /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET s)
        ==> ?x. x IN Ts /\ v Ts <= v {x}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`Ts:(S)layout#(idx->A)->bool`,`Ts:(S)layout#(idx->A)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:(S)layout#(idx->A)`; `U:(S)layout#(idx->A)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_CASES_TAC `U:(S)layout#(idx->A)->bool = {}` THENL
   [EXISTS_TAC `a:(S)layout#(idx->A)` THEN
    ASM_REWRITE_TAC[IN_SING; REAL_LE_REFL];
    ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(v:((S)layout#(idx->A)->bool)->real) (a INSERT U) = max (v {a}) (v U)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(a:(S)layout#(idx->A)) INSERT U = {a} UNION U` SUBST1_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_price;
      TR_SCHANUEL_TENSOR_PRICE_MENU_ON_NONZERO; FINITE_SING];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(v:((S)layout#(idx->A)->bool)->real) U <= v {a}` THENL
   [EXISTS_TAC `a:(S)layout#(idx->A)` THEN REWRITE_TAC[IN_INSERT] THEN
    ASM_REAL_ARITH_TAC;
    EXISTS_TAC `b:(S)layout#(idx->A)` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_ACHIEVE = prove
 (`!(k:A ring) (s:S->bool) v m.
        field k /\
        tr_tensor_tropical_is_price (tr_schanuel_tensor_price_menu_ops k s)
          (tr_schanuel_tensor_price_menu_r k) v /\
        m IN tr_schanuel_tensor_price_menu_on k s
        ==> ?x. x IN m /\ ~(x = tr_schanuel_tensor_price_obj_zero k) /\
                v m = v {x}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS) THEN
  SUBGOAL_THEN
   `?m'. m' IN tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool) /\
         (!x:(S)layout#(idx->A).
             x IN m' <=> x IN m /\ ~(x = tr_schanuel_tensor_price_obj_zero k))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{x:(S)layout#(idx->A) |
                 x IN m /\ ~(x = tr_schanuel_tensor_price_obj_zero k)}` THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_NONZERO; FINITE_SUBSET;
      tr_schanuel_tensor_price_live];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS (ASSUME
    `(m':(S)layout#(idx->A)->bool) IN tr_schanuel_tensor_price_menu_on (k:A ring)
    (s:S->bool)`)) THEN
  SUBGOAL_THEN
   `(v:((S)layout#(idx->A)->bool)->real) m <= v m'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_price;
      tr_schanuel_tensor_price_menu_r; TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX;
      tr_schanuel_tensor_price_dominated; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `v:((S)layout#(idx->A)->bool)->real`;
                 `m':(S)layout#(idx->A)->bool`]
    TR_SCHANUEL_TENSOR_PRICE_MENU_TROPICAL_SINGLETONS) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL = prove
 (`!(k:A ring) (s:S->bool) v.
        field k /\ ~(s = {}) /\
        tr_tensor_tropical_is_price (tr_schanuel_tensor_price_menu_ops k s)
          (tr_schanuel_tensor_price_menu_r k) v
        ==> ?p. tr_schanuel_tensor_price_is_price k p /\
                !m. m IN tr_schanuel_tensor_price_menu_on k s
                    ==> v m = tr_schanuel_tensor_price_price_pay p m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `a0:S` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])
   (LABEL_TAC "v"))) THEN
  SUBGOAL_THEN
   `(!m n. m IN tr_schanuel_tensor_price_menu_on k s /\
           n IN tr_schanuel_tensor_price_menu_on k s /\
           tr_schanuel_tensor_price_asymptotic_order (k:A ring) m n
           ==> (v:((S)layout#(idx->A)->bool)->real) m <= v n) /\
    (!m n. m IN tr_schanuel_tensor_price_menu_on k s /\
           n IN tr_schanuel_tensor_price_menu_on k s
           ==> v (tr_schanuel_tensor_price_set_mul k m n) = v m + v n) /\
    (!m. m IN tr_schanuel_tensor_price_menu_on k s ==> &0 <= v m)`
  (CONJUNCTS_THEN2 (LABEL_TAC "mono") (CONJUNCTS_THEN2 (LABEL_TAC "add")
    ASSUME_TAC)) THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_menu_ops; tr_tensor_tropical_is_price;
     tr_schanuel_tensor_price_menu_r; TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB;
     TR_SCHANUEL_TENSOR_PRICE_MENU_COMPATIBLE; tr_tensor_tropical_sup_distrib;
     TR_TENSOR_TROPICAL_IS_PRICE_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r:S->S. (!a. r a IN s) /\ (!a. a IN s ==> r a = a)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\a:S. if a IN s then a else a0` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(S)layout#(idx->A).
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k y SUBSET s
        ==> tr_schanuel_tensor_price_obj_map k (r:S->S) y = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_FIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(S)layout#(idx->A).
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k (r:S->S) y IN
            tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_obj_map k r y) SUBSET s /\
            (tr_schanuel_tensor_price_obj_map k r y =
             tr_schanuel_tensor_price_obj_zero k <=>
             y = tr_schanuel_tensor_price_obj_zero k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO;
      SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(S)layout#(idx->A).
        y IN tr_schanuel_tensor_price_obj k /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> {tr_schanuel_tensor_price_obj_map k (r:S->S) y} IN
            tr_schanuel_tensor_price_menu_on k s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?P:(S)layout#(idx->A)->real.
        P IN EXTENSIONAL (tr_schanuel_tensor_price_obj k) /\
        P (tr_schanuel_tensor_price_obj_zero k) = &0 /\
        !x. x IN tr_schanuel_tensor_price_obj k /\
            ~(x = tr_schanuel_tensor_price_obj_zero k)
            ==> P x = v {tr_schanuel_tensor_price_obj_map k (r:S->S) x}`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `RESTRICTION (tr_schanuel_tensor_price_obj k)
        (\x:(S)layout#(idx->A).
            if x = tr_schanuel_tensor_price_obj_zero k then &0
            else v {tr_schanuel_tensor_price_obj_map k (r:S->S) x})` THEN
    SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
             TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(S)layout#(idx->A). x IN tr_schanuel_tensor_price_obj k ==> &0 <= P x`
  (LABEL_TAC "pos") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_is_price (k:A ring)
                  (P:(S)layout#(idx->A)->real)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_schanuel_tensor_price_is_price] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
       TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MUL;
       TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SING];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
        TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX; tr_schanuel_tensor_price_dominated;
          IN_SING; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                           (S)layout#(idx->A)` THENL
       [ASM_SMT_TAC[tr_schanuel_tensor_price_live];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->S))
              (V:(S)layout#(idx->A)->bool) IN
        tr_schanuel_tensor_price_menu_on k s`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[tr_schanuel_tensor_price_menu_on; tr_schanuel_tensor_price_menu;
          IN_ELIM_THM; FINITE_IMAGE; TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP; SUBSET;
          FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                     `v:((S)layout#(idx->A)->bool)->real`;
                     `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->S))
                            (V:(S)layout#(idx->A)->bool)`]
        TR_SCHANUEL_TENSOR_PRICE_MENU_ACHIEVE) THEN
      ASM_REWRITE_TAC[EXISTS_IN_IMAGE] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MAP; IMAGE_CLAUSES]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS;
    TR_SCHANUEL_TENSOR_PRICE_MENU_ACHIEVE; TR_SCHANUEL_TENSOR_PRICE_PRICE_LE_PAY;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PAY_ACHIEVE;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SINGLE_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_TROPICAL_POW = prove
 (`!(k:A ring) (M:((S)layout#(idx->A)->bool)->bool) jn x n.
        tr_tensor_tropical_pow
          (M,{tr_schanuel_tensor_price_obj_one k},
           tr_schanuel_tensor_price_set_mul k,jn) x n =
        tr_schanuel_tensor_price_set_pow k x n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_pow; tr_schanuel_tensor_price_set_pow]);;

let TR_SCHANUEL_TENSOR_PRICE_MENU_COMPARE_OF_UNIT = prove
 (`!(k:A ring) (s:S->bool) g m n.
        field k /\ ~(s = {}) /\
        g IN tr_schanuel_tensor_price_obj k /\
        ~(g = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_obj_supp k g SUBSET s /\
        tr_tensor_tropical_is_power_unit (tr_schanuel_tensor_price_menu_ops k s)
          (tr_schanuel_tensor_price_menu_r k) {g} /\
        m IN tr_schanuel_tensor_price_menu_on k s /\
        n IN tr_schanuel_tensor_price_menu_on k s /\
        (!p. tr_schanuel_tensor_price_is_price k p
             ==> tr_schanuel_tensor_price_price_pay p m <=
                 tr_schanuel_tensor_price_price_pay p n)
        ==> tr_schanuel_tensor_price_asymptotic_order k m n`,
  REWRITE_TAC[tr_schanuel_tensor_price_menu_ops] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_ITERATES THEN
  EXISTS_TAC `g:(S)layout#(idx->A)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_ON_PROPS] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`tr_schanuel_tensor_price_menu_on (k:A ring) (s:S->bool)`;
    `{tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)}`;
    `tr_schanuel_tensor_price_set_mul (k:A ring):
       ((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->
       ((S)layout#(idx->A)->bool)`;
    `(UNION):((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->
             ((S)layout#(idx->A)->bool)`;
    `tr_schanuel_tensor_price_menu_r (k:A ring):
       ((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->bool`;
    `{g:(S)layout#(idx->A)}`; `m:(S)layout#(idx->A)->bool`;
    `n:(S)layout#(idx->A)->bool`; `d:num`]
   TR_TENSOR_TROPICAL_COMPATIBLE_ITERATES) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_MENU_TROPICAL_POW;
    tr_schanuel_tensor_price_menu_r; tr_schanuel_tensor_price_menu_ops;
    TR_SCHANUEL_TENSOR_PRICE_MENU_SUP_DISTRIB; TR_SCHANUEL_TENSOR_PRICE_MENU_COMPATIBLE;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_OF_TROPICAL]);;
