(* ========================================================================= *)
(* Trajectories (menus of allowed objects at each length, nonempty, with an  *)
(* exponential bound), their commutative monoid with joins, site maps,       *)
(* sampling and the change of mode; the transaction preorder (simulation at  *)
(* every precision rate and low entropy rate), a compatible preorder; rays   *)
(* of objects (powers), the star unit, root-stable comparison, price         *)
(* extensions (to strict mode, along site maps), and baskets of letters with *)
(* weights: cost, packs, menus, the basket trajectory, its stability and the *)
(* price of a basket against the prices of its letters.                      *)
(*                                                                           *)
(*   tr_tensor_tropical_traj m x        x is a trajectory in the mode m      *)
(*   tr_tensor_tropical_traj_on m J     the trajectories supported in J      *)
(*   tr_tensor_tropical_traj_one, _traj_mul, _traj_sup, _traj_pow,           *)
(*   _traj_konst, _traj_map, _traj_sample   unit, product, join, powers,     *)
(*                                      the constant trajectory, the image   *)
(*                                      under a site map, sampling           *)
(*   tr_tensor_tropical_set_pow A k     the powers of a set of objects       *)
(*   tr_tensor_tropical_tx m x y        the transaction preorder             *)
(*   tr_tensor_tropical_ray m a         the ray of the object a (its powers) *)
(*   tr_tensor_tropical_stable m x      x is root-stable                     *)
(*   tr_tensor_tropical_moves f u x     the objects of u are moved into x by *)
(*                                      left inverses of f                   *)
(*   tr_tensor_tropical_basket m Is lt w   the letters lt and weights w over *)
(*                                      Is form a basket                     *)
(*   tr_tensor_tropical_basket_cost Is w p,                                  *)
(*   tr_tensor_tropical_basket_pack Is lt p,                                 *)
(*   tr_tensor_tropical_basket_menu Is lt w c,                               *)
(*   tr_tensor_tropical_basket_traj Is lt w   cost, pack, menu and           *)
(*                                      trajectory of a basket               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_tropical_object.ml,             *)
(* Tensor/tr_tensor_tropical_simulation.ml and                               *)
(* Tensor/tr_tensor_tropical_separation.ml).                                 *)
(* - Objects are canonical representatives (pairs (L,TT)); a set of objects  *)
(*   is a set of such pairs. A trajectory is a function                      *)
(*   x:num->(S)layout#(idx->complex)->bool with the validity predicate       *)
(*   tr_tensor_tropical_traj m x (menus nonempty, of allowed objects, with   *)
(*   an exponential bound); its menu at n is x n, and trajectories with the  *)
(*   same menus are equal by FUN_EQ_THM.                                     *)
(* - Sites: as in Tensor/tr_tensor_tropical_simulation.ml there is a finite  *)
(*   nonempty site set J, and the trajectories considered are those          *)
(*   supported in J, tr_tensor_tropical_traj_on m J. The commutative monoid  *)
(*   with joins is the tuple (tr_tensor_tropical_traj_on m J,                *)
(*   tr_tensor_tropical_traj_one, tr_tensor_tropical_traj_mul,               *)
(*   tr_tensor_tropical_traj_sup) in the sense of                            *)
(*   Tensor/tr_tensor_tropical_separation.ml                                 *)
(*   (TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB, for every J); x <= y is           *)
(*   tr_tensor_tropical_traj_sup x y = y (TR_TENSOR_TROPICAL_TRAJ_LE_IFF);   *)
(*   prices, compatibility and power units for the transaction preorder are  *)
(*   tr_tensor_tropical_is_price, tr_tensor_tropical_compatible and          *)
(*   tr_tensor_tropical_is_power_unit of this tuple with                     *)
(*   tr_tensor_tropical_tx m. The power x ^ k is                             *)
(*   tr_tensor_tropical_traj_pow x k, which is tr_tensor_tropical_pow of     *)
(*   the tuple (TR_TENSOR_TROPICAL_TRAJ_POW); finite products of             *)
(*   trajectories are tr_tensor_tropical_prod of the tuple.                  *)
(* - Evaluation at n is compatible with products and powers                  *)
(*   (TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N, _TRAJ_POW_AT_N). The change of mode  *)
(*   from mod to strict is the identity on menus: a valid mod trajectory is  *)
(*   a valid strict one (TR_TENSOR_TROPICAL_TRAJ_LIFT).                      *)
(*   tr_tensor_tropical_traj_konst and tr_tensor_tropical_ray are meant for  *)
(*   allowed objects; tr_tensor_tropical_ray is the unit trajectory off the  *)
(*   allowed objects.                                                        *)
(* - a divides b (objects) is                                                *)
(*   ?z. z IN tr_tensor_tropical_obj /\ b = tr_tensor_tropical_obj_mul a z.  *)
(* - tr_tensor_tropical_moves: that g is a left inverse of f is              *)
(*   (!s. g (f s) = s), as in TR_TENSOR_TROPICAL_PLAY_RETRACT.               *)
(* - Baskets: the data Is:B->bool (finite), lt:B->(S)layout#(idx->complex)   *)
(*   (the letters) and w:B->real (the weights) with the predicate            *)
(*   tr_tensor_tropical_basket m Is lt w; multiplicities are p:B->num        *)
(*   (values on Is matter); TR_TENSOR_TROPICAL_BASKET_FINITE_COST counts the *)
(*   p vanishing off Is. Lemmas on prices of baskets assume the letters      *)
(*   supported in J.                                                         *)
(* - For all large n is ?N. !n. N <= n ==> ...; division of naturals is DIV; *)
(*   the star is the object of tr_tensor_tropical_raw_star J s (ixnums 2).   *)
(* Proofs: the auxiliary lemmas have the prefix TR_TENSOR_TROPICAL_TRJ_ and  *)
(* stand above their first use. Reusable ones: the support of a canonical    *)
(* representative lies in the support of any raw it represents               *)
(* (TR_TENSOR_TROPICAL_TRJ_SUPP_ISO, _TRJ_SUPP_OBJ), hence supports of       *)
(* tr_tensor_tropical_obj_one (empty), _obj_mul, _obj_map, _obj_pow,         *)
(* _obj_product and stars (_TRJ_SUPP_ONE, _TRJ_SUPP_MUL, _TRJ_SUPP_MAP,      *)
(* _TRJ_SUPP_POW, _TRJ_SUPP_PRODUCT, _TRJ_SUPP_STAR); monoid laws of         *)
(* tr_tensor_tropical_obj_pow and tr_tensor_tropical_obj_product             *)
(* (_TRJ_POW_0, _TRJ_POW_1, _TRJ_POW_ADD, _TRJ_POW_MUL, _TRJ_MUL_POW,        *)
(* _TRJ_MAP_POW, _TRJ_POW_OBJ_ONE, _TRJ_PRODUCT_CONG, _TRJ_PRODUCT_ONE,      *)
(* _TRJ_PRODUCT_MUL, _TRJ_PRODUCT_POW, _TRJ_PRODUCT_DELTA);                  *)
(* tr_tensor_tropical_set_mul and tr_tensor_tropical_set_pow                 *)
(* (_TRJ_IN_SET_MUL, _TRJ_SET_MUL_SYM, _TRJ_SET_MUL_ASSOC,                   *)
(* _TRJ_SET_MUL_LID, _TRJ_SET_MUL_RID, _TRJ_SET_MUL_UNION,                   *)
(* _TRJ_SET_MUL_SING, _TRJ_SET_POW_SING,                                     *)
(* _TRJ_POW_IN_SET_POW); closure of tr_tensor_tropical_traj_on               *)
(* (_TRJ_TRAJ_ON_FACTS, _TRJ_ONE_IN, _TRJ_MUL_IN, _TRJ_SUP_IN, _TRJ_POW_IN); *)
(* tr_tensor_tropical_tx is monotone under products (_TRJ_TX_MUL_LEFT,       *)
(* _TRJ_TX_MUL_RIGHT); finite joins of trajectories and their prices         *)
(* (_TRJ_JOIN).                                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 151 of 156 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_tropical_separation.ml";;
needs "Tensor/tr_tensor_tropical_simulation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Trajectories and their operations.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_traj = new_definition
 `tr_tensor_tropical_traj m (x:num->(S)layout#(idx->complex)->bool) <=>
    (!n. ~(x n = {})) /\
    (!n a. a IN x n
           ==> a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m) /\
    tr_tensor_tropical_exp_bound x`;;

let tr_tensor_tropical_traj_on = new_definition
 `tr_tensor_tropical_traj_on m (J:S->bool) =
    {x:num->(S)layout#(idx->complex)->bool |
       tr_tensor_tropical_traj m x /\
       !n a. a IN x n ==> tr_tensor_layout_supp (FST a) SUBSET J}`;;

let tr_tensor_tropical_traj_one = new_definition
 `tr_tensor_tropical_traj_one =
    \n:num. {tr_tensor_tropical_obj_one:(S)layout#(idx->complex)}`;;

let tr_tensor_tropical_traj_konst = new_definition
 `tr_tensor_tropical_traj_konst (a:(S)layout#(idx->complex)) = \n:num. {a}`;;

let tr_tensor_tropical_traj_mul = new_definition
 `tr_tensor_tropical_traj_mul (x:num->(S)layout#(idx->complex)->bool) y =
    \n. tr_tensor_tropical_set_mul (x n) (y n)`;;

let tr_tensor_tropical_traj_sup = new_definition
 `tr_tensor_tropical_traj_sup (x:num->(S)layout#(idx->complex)->bool) y =
    \n. x n UNION y n`;;

let tr_tensor_tropical_traj_pow = define
 `(!x:num->(S)layout#(idx->complex)->bool.
      tr_tensor_tropical_traj_pow x 0 = tr_tensor_tropical_traj_one) /\
  (!x:num->(S)layout#(idx->complex)->bool. !k.
      tr_tensor_tropical_traj_pow x (SUC k) =
      tr_tensor_tropical_traj_mul (tr_tensor_tropical_traj_pow x k) x)`;;

let tr_tensor_tropical_set_pow = define
 `(!A:(S)layout#(idx->complex)->bool.
      tr_tensor_tropical_set_pow A 0 = {tr_tensor_tropical_obj_one}) /\
  (!A:(S)layout#(idx->complex)->bool. !k.
      tr_tensor_tropical_set_pow A (SUC k) =
      tr_tensor_tropical_set_mul (tr_tensor_tropical_set_pow A k) A)`;;

let tr_tensor_tropical_traj_map = new_definition
 `tr_tensor_tropical_traj_map (f:S->S')
                              (x:num->(S)layout#(idx->complex)->bool) =
    \n. IMAGE (tr_tensor_tropical_obj_map f) (x n)`;;

let tr_tensor_tropical_traj_sample = new_definition
 `tr_tensor_tropical_traj_sample k (x:num->(S)layout#(idx->complex)->bool) =
    \n. x (n DIV k)`;;

let TR_TENSOR_TROPICAL_TRJ_SUPP_ISO = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s
        ==> tr_tensor_layout_supp (FST s) SUBSET tr_tensor_layout_supp (FST r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_raw_iso; tr_tensor_layout_local; SUBSET;
              tr_tensor_layout_supp; IN_ELIM_THM; BIJ; SURJ] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_layout_supp (FST (tr_tensor_tropical_raw_obj r)) SUBSET
        tr_tensor_layout_supp (FST r)`,
  MESON_TAC[TR_TENSOR_TROPICAL_TRJ_SUPP_ISO; TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_ONE = prove
 (`tr_tensor_layout_supp
     (FST (tr_tensor_tropical_obj_one:(S)layout#(idx->complex))) = {}`,
  REWRITE_TAC[GSYM SUBSET_EMPTY] THEN
  TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (FST
    (tr_tensor_tropical_raw_one:(S)layout#(idx->complex)))` THEN
  REWRITE_TAC[tr_tensor_tropical_obj_one; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ] THEN
  REWRITE_TAC[tr_tensor_tropical_raw_one; SUBSET; NOT_IN_EMPTY;
              tr_tensor_layout_supp; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_MUL = prove
 (`!a b:(S)layout#(idx->complex).
        tr_tensor_layout_supp (FST (tr_tensor_tropical_obj_mul a b)) SUBSET
        tr_tensor_layout_supp (FST a) UNION tr_tensor_layout_supp (FST b)`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_mul; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ;
    tr_tensor_tropical_raw_prod; TR_TENSOR_LAYOUT_SUPP_PROD]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_MAP = prove
 (`!(f:S->S') (a:(S)layout#(idx->complex)).
        tr_tensor_layout_supp (FST (tr_tensor_tropical_obj_map f a)) SUBSET
        IMAGE f (tr_tensor_layout_supp (FST a))`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ;
    tr_tensor_tropical_raw_map; TR_TENSOR_LAYOUT_SUPP_MAP]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_PRODUCT = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)).
        FINITE J
        ==> tr_tensor_layout_supp (FST (tr_tensor_tropical_obj_product J f)) SUBSET
            UNIONS {tr_tensor_layout_supp (FST (f i)) | i IN J}`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_product; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ;
    tr_tensor_tropical_raw_pi; TR_TENSOR_LAYOUT_SUPP_PI]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_POW = prove
 (`!(a:(S)layout#(idx->complex)) n.
        tr_tensor_layout_supp (FST (tr_tensor_tropical_obj_pow a n)) SUBSET
        tr_tensor_layout_supp (FST a)`,
  ASM_SMT_TAC[tr_tensor_tropical_obj_pow; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ;
    tr_tensor_tropical_raw_power; tr_tensor_tropical_raw_pi; TR_TENSOR_LAYOUT_SUPP_POW;
    tr_tensor_layout_pow]);;

let TR_TENSOR_TROPICAL_TRJ_SUPP_STAR = prove
 (`!(J:S->bool) s X.
        FINITE J /\ FINITE X /\ s IN J
        ==> tr_tensor_layout_supp
              (FST (tr_tensor_tropical_raw_obj
                      (tr_tensor_tropical_raw_star J s X))) SUBSET J`,
  REPEAT STRIP_TAC THEN TRANS_TAC SUBSET_TRANS `tr_tensor_layout_supp (FST
    (tr_tensor_tropical_raw_star (J:S->bool) s X))` THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ; tr_tensor_tropical_raw_star;
    tr_tensor_tropical_raw_pi] THEN
  TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp ((\b:S. FST
    (tr_tensor_tropical_raw_edge (s:S) b X)) i) | i IN J}` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_PI; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `b:S` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_raw_edge; tr_tensor_layout_wire] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let TR_TENSOR_TROPICAL_TRJ_POW_PRODUCT = prove
 (`!(x:(S)layout#(idx->complex)) n.
        tr_tensor_tropical_obj_pow x n =
        tr_tensor_tropical_obj_product {i | i < n} (\i. x)`,
  REWRITE_TAC[tr_tensor_tropical_obj_pow; tr_tensor_tropical_obj_product;
              tr_tensor_tropical_raw_power]);;

let TR_TENSOR_TROPICAL_TRJ_POW_0 = prove
 (`!x:(S)layout#(idx->complex).
        tr_tensor_tropical_obj_pow x 0 = tr_tensor_tropical_obj_one`,
  MATCH_ACCEPT_TAC TR_TENSOR_TROPICAL_OBJ_POW_0);;

let TR_TENSOR_TROPICAL_TRJ_POW_1 = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj ==> tr_tensor_tropical_obj_pow x 1 = x`,
  SIMP_TAC[ONE; TR_TENSOR_TROPICAL_OBJ_POW_SUC; TR_TENSOR_TROPICAL_TRJ_POW_0;
           TR_TENSOR_TROPICAL_OBJ_MUL_LID]);;

let TR_TENSOR_TROPICAL_TRJ_POW_ADD = prove
 (`!(x:(S)layout#(idx->complex)) m n.
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow x (m + n) =
            tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_pow x m)
                                       (tr_tensor_tropical_obj_pow x n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_0;
    TR_TENSOR_TROPICAL_OBJ_MUL_RID;
    TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_OBJ_POW_SUC;
    TR_TENSOR_TROPICAL_OBJ_MUL_ASSOC]);;

let TR_TENSOR_TROPICAL_TRJ_POW_MUL = prove
 (`!(x:(S)layout#(idx->complex)) m n.
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow x (m * n) =
            tr_tensor_tropical_obj_pow (tr_tensor_tropical_obj_pow x m) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_0;
    TR_TENSOR_TROPICAL_OBJ_POW_SUC;
    TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_TRJ_POW_ADD]);;

let TR_TENSOR_TROPICAL_TRJ_MUL_POW = prove
 (`!(x:(S)layout#(idx->complex)) y n.
        x IN tr_tensor_tropical_obj /\ y IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow (tr_tensor_tropical_obj_mul x y) n =
            tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_pow x n)
                                       (tr_tensor_tropical_obj_pow y n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_OBJ_MUL_LID;
             TR_TENSOR_TROPICAL_OBJ_ONE_IN];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_POW_SUC; TR_TENSOR_TROPICAL_OBJ_MUL_IN;
      TR_TENSOR_TROPICAL_OBJ_MUL_ASSOC; TR_TENSOR_TROPICAL_OBJ_MUL_SYM]]);;

let TR_TENSOR_TROPICAL_TRJ_MAP_POW = prove
 (`!(f:S->S') (x:(S)layout#(idx->complex)) n.
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_map f (tr_tensor_tropical_obj_pow x n) =
            tr_tensor_tropical_obj_pow (tr_tensor_tropical_obj_map f x) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_0;
    TR_TENSOR_TROPICAL_OBJ_MAP_ONE; TR_TENSOR_TROPICAL_OBJ_POW_SUC;
    TR_TENSOR_TROPICAL_OBJ_MAP_IN; TR_TENSOR_TROPICAL_OBJ_MAP_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)) g.
        FINITE J /\
        (!i. i IN J ==> f i IN tr_tensor_tropical_obj /\ g i = f i)
        ==> tr_tensor_tropical_obj_product J g =
            tr_tensor_tropical_obj_product J f`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT]);;

let TR_TENSOR_TROPICAL_TRJ_PRODUCT_ONE = prove
 (`!J:B->bool.
        FINITE J
        ==> tr_tensor_tropical_obj_product J
              (\i. tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) =
            tr_tensor_tropical_obj_one`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY;
    TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT; TR_TENSOR_TROPICAL_OBJ_ONE_IN;
    TR_TENSOR_TROPICAL_OBJ_MUL_LID]);;

let TR_TENSOR_TROPICAL_TRJ_PRODUCT_MUL = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)) g.
        FINITE J /\
        (!i. i IN J ==> f i IN tr_tensor_tropical_obj /\
                        g i IN tr_tensor_tropical_obj)
        ==> tr_tensor_tropical_obj_product J
              (\i. tr_tensor_tropical_obj_mul (f i) (g i)) =
            tr_tensor_tropical_obj_mul (tr_tensor_tropical_obj_product J f)
                                       (tr_tensor_tropical_obj_product J g)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY; TR_TENSOR_TROPICAL_OBJ_MUL_LID;
           TR_TENSOR_TROPICAL_OBJ_ONE_IN; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT; TR_TENSOR_TROPICAL_OBJ_MUL_IN;
              TR_TENSOR_TROPICAL_OBJ_MUL_ASSOC; TR_TENSOR_TROPICAL_OBJ_MUL_SYM]);;

let TR_TENSOR_TROPICAL_TRJ_PRODUCT_POW = prove
 (`!(J:B->bool) (f:B->(S)layout#(idx->complex)) k.
        FINITE J /\ (!i. i IN J ==> f i IN tr_tensor_tropical_obj)
        ==> tr_tensor_tropical_obj_product J
              (\i. tr_tensor_tropical_obj_pow (f i) k) =
            tr_tensor_tropical_obj_pow (tr_tensor_tropical_obj_product J f) k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_0;
    TR_TENSOR_TROPICAL_TRJ_PRODUCT_ONE; TR_TENSOR_TROPICAL_OBJ_POW_SUC;
    TR_TENSOR_TROPICAL_OBJ_PRODUCT_IN; TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG;
    TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_TRJ_PRODUCT_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_PRODUCT_DELTA = prove
 (`!(J:B->bool) i (a:(S)layout#(idx->complex)).
        FINITE J /\ i IN J /\ a IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_product J
              (\j. if j = i then a else tr_tensor_tropical_obj_one) = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `J:B->bool = i INSERT (J DELETE i)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; TR_TENSOR_TROPICAL_OBJ_ONE_IN] THEN
  ASM_SMT_TAC[EQ_TRANS; TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; FINITE_DELETE;
    TR_TENSOR_TROPICAL_OBJ_ONE_IN; TR_TENSOR_TROPICAL_TRJ_PRODUCT_ONE;
    TR_TENSOR_TROPICAL_OBJ_MUL_RID]);;

let TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL = prove
 (`!(A:(S)layout#(idx->complex)->bool) C a.
        a IN tr_tensor_tropical_set_mul A C <=>
        ?x z. x IN A /\ z IN C /\ a = tr_tensor_tropical_obj_mul x z`,
  REWRITE_TAC[tr_tensor_tropical_set_mul; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_SING = prove
 (`!x y:(S)layout#(idx->complex).
        tr_tensor_tropical_set_mul {x} {y} = {tr_tensor_tropical_obj_mul x y}`,
  REWRITE_TAC[EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; IN_SING] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_SYM = prove
 (`!A C:(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_set_mul A C = tr_tensor_tropical_set_mul C A`,
  REWRITE_TAC[EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL] THEN
  MESON_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_SYM]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_ASSOC = prove
 (`!A B C:(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_set_mul A (tr_tensor_tropical_set_mul B C) =
        tr_tensor_tropical_set_mul (tr_tensor_tropical_set_mul A B) C`,
  REWRITE_TAC[EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL] THEN
  MESON_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_ASSOC]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_LID = prove
 (`!A:(S)layout#(idx->complex)->bool.
        A SUBSET tr_tensor_tropical_obj
        ==> tr_tensor_tropical_set_mul {tr_tensor_tropical_obj_one} A = A`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; IN_SING] THEN
  MESON_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_LID]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_RID = prove
 (`!A:(S)layout#(idx->complex)->bool.
        A SUBSET tr_tensor_tropical_obj
        ==> tr_tensor_tropical_set_mul A {tr_tensor_tropical_obj_one} = A`,
  ONCE_REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_SET_MUL_SYM] THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_SET_MUL_LID]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_UNION = prove
 (`!A B C:(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_set_mul (A UNION B) C =
        tr_tensor_tropical_set_mul A C UNION tr_tensor_tropical_set_mul B C`,
  REWRITE_TAC[EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; IN_UNION] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_SET_MUL_EQ_EMPTY = prove
 (`!A C:(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_set_mul A C = {} <=> A = {} \/ C = {}`,
  REWRITE_TAC[EXTENSION; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_IMAGE_SET_MUL = prove
 (`!(f:S->S') (A:(S)layout#(idx->complex)->bool) C.
        IMAGE (tr_tensor_tropical_obj_map f) (tr_tensor_tropical_set_mul A C) =
        tr_tensor_tropical_set_mul (IMAGE (tr_tensor_tropical_obj_map f) A)
                                   (IMAGE (tr_tensor_tropical_obj_map f) C)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; IN_IMAGE;
    TR_TENSOR_TROPICAL_OBJ_MAP_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_SET_POW_SING = prove
 (`!(a:(S)layout#(idx->complex)) k.
        a IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_set_pow {a} k = {tr_tensor_tropical_obj_pow a k}`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[tr_tensor_tropical_set_pow;
    TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_TRJ_SET_MUL_SING;
    TR_TENSOR_TROPICAL_OBJ_POW_SUC]);;

let TR_TENSOR_TROPICAL_TRJ_POW_IN_SET_POW = prove
 (`!(A:(S)layout#(idx->complex)->bool) a k.
        a IN A /\ a IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_obj_pow a k IN tr_tensor_tropical_set_pow A k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[tr_tensor_tropical_set_pow;
    TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_OBJ_POW_SUC;
    TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_TRAJ_ON = prove
 (`!m (J:S->bool) x.
        x IN tr_tensor_tropical_traj_on m J <=>
        (!n. ~(x n = {})) /\
        (!n a. a IN x n
               ==> a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m) /\
        tr_tensor_tropical_exp_bound x /\
        (!n a. a IN x n ==> tr_tensor_layout_supp (FST a) SUBSET J)`,
  REWRITE_TAC[tr_tensor_tropical_traj_on; tr_tensor_tropical_traj; IN_ELIM_THM;
              CONJ_ASSOC]);;

let TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_OBJ = prove
 (`!m (J:S->bool) x n.
        x IN tr_tensor_tropical_traj_on m J
        ==> x n SUBSET tr_tensor_tropical_obj`,
  SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; SUBSET]);;

let TR_TENSOR_TROPICAL_TRJ_ONE_IN = prove
 (`!m (J:S->bool).
        tr_tensor_tropical_traj_one IN tr_tensor_tropical_traj_on m J`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; tr_tensor_tropical_traj_one;
    TR_TENSOR_TROPICAL_OBJ_ONE_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_ONE;
    TR_TENSOR_TROPICAL_EXP_BOUND_CONST; TR_TENSOR_TROPICAL_TRJ_SUPP_ONE]);;

let TR_TENSOR_TROPICAL_TRJ_MUL_IN = prove
 (`!m (J:S->bool) x y.
        x IN tr_tensor_tropical_traj_on m J /\ y IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_mul x y IN tr_tensor_tropical_traj_on m J`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_tropical_traj_mul; TR_TENSOR_TROPICAL_EXP_BOUND_MUL;
    TR_TENSOR_TROPICAL_TRJ_SET_MUL_EQ_EMPTY; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_MUL;
    TR_TENSOR_TROPICAL_TRJ_SUPP_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_SUP_IN = prove
 (`!m (J:S->bool) x y.
        x IN tr_tensor_tropical_traj_on m J /\ y IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_sup x y IN tr_tensor_tropical_traj_on m J`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_tropical_traj_sup; TR_TENSOR_TROPICAL_EXP_BOUND_UNION;
    EMPTY_UNION; IN_UNION] THEN ASM_MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRAJ_ON_MONO = prove
 (`!m (J:S->bool) J'.
        J SUBSET J'
        ==> tr_tensor_tropical_traj_on m J SUBSET tr_tensor_tropical_traj_on m J'`,
  REWRITE_TAC[SUBSET; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON] THEN MESON_TAC[]);;

let TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB = prove
 (`!m J:S->bool.
        tr_tensor_tropical_sup_distrib
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tr_tensor_tropical_sup_distrib; tr_tensor_tropical_structure;
    TR_TENSOR_TROPICAL_TRJ_ONE_IN; TR_TENSOR_TROPICAL_TRJ_MUL_IN;
    TR_TENSOR_TROPICAL_TRJ_SUP_IN; tr_tensor_tropical_traj_mul; tr_tensor_tropical_traj_sup;
    tr_tensor_tropical_traj_one] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_SET_MUL_SYM; TR_TENSOR_TROPICAL_TRJ_SET_MUL_ASSOC;
    TR_TENSOR_TROPICAL_TRJ_SET_MUL_LID; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_OBJ; UNION_ACI;
      TR_TENSOR_TROPICAL_TRJ_SET_MUL_UNION]);;

let TR_TENSOR_TROPICAL_TRAJ_POW = prove
 (`!(M:(num->(S)layout#(idx->complex)->bool)->bool) jn x k.
        tr_tensor_tropical_pow
          (M,tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,jn) x k =
        tr_tensor_tropical_traj_pow x k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_pow; tr_tensor_tropical_traj_pow]);;

let TR_TENSOR_TROPICAL_TRAJ_KONST = prove
 (`!m (J:S->bool) a.
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m /\
        tr_tensor_layout_supp (FST a) SUBSET J
        ==> tr_tensor_tropical_traj_konst a IN tr_tensor_tropical_traj_on m J`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; tr_tensor_tropical_traj_konst;
               NOT_INSERT_EMPTY; IN_SING; TR_TENSOR_TROPICAL_EXP_BOUND_CONST]);;

let TR_TENSOR_TROPICAL_TRAJ_ONE_AT_N = prove
 (`!n. tr_tensor_tropical_traj_one n =
       {tr_tensor_tropical_obj_one:(S)layout#(idx->complex)}`,
  REWRITE_TAC[tr_tensor_tropical_traj_one]);;

let TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N = prove
 (`!(x:num->(S)layout#(idx->complex)->bool) y n.
        tr_tensor_tropical_traj_mul x y n =
        tr_tensor_tropical_set_mul (x n) (y n)`,
  REWRITE_TAC[tr_tensor_tropical_traj_mul]);;

let TR_TENSOR_TROPICAL_TRAJ_POW_AT_N = prove
 (`!(x:num->(S)layout#(idx->complex)->bool) k n.
        tr_tensor_tropical_traj_pow x k n = tr_tensor_tropical_set_pow (x n) k`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_traj_pow; tr_tensor_tropical_set_pow;
                  TR_TENSOR_TROPICAL_TRAJ_ONE_AT_N; TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N]);;

let TR_TENSOR_TROPICAL_TRAJ_LE_IFF = prove
 (`!x y:num->(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_traj_sup x y = y <=> !n. x n SUBSET y n`,
  ASM_SMT_TAC[tr_tensor_tropical_traj_sup; FUN_EQ_THM]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_IN = prove
 (`!m (J:S->bool) (f:S->S') x.
        x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_map f x IN
            tr_tensor_tropical_traj_on m (IMAGE f J)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_tropical_traj_map; TR_TENSOR_TROPICAL_EXP_BOUND_MAP;
    IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; TR_TENSOR_TROPICAL_OBJ_MAP_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_MAP] THEN
  ASM_SMT_TAC[SUBSET_TRANS; TR_TENSOR_TROPICAL_TRJ_SUPP_MAP; IMAGE_SUBSET]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_ONE = prove
 (`!f:S->S'.
        tr_tensor_tropical_traj_map f tr_tensor_tropical_traj_one =
        tr_tensor_tropical_traj_one`,
  REWRITE_TAC[tr_tensor_tropical_traj_map; tr_tensor_tropical_traj_one;
              IMAGE_CLAUSES; TR_TENSOR_TROPICAL_OBJ_MAP_ONE]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_MUL = prove
 (`!(f:S->S') x y.
        tr_tensor_tropical_traj_map f (tr_tensor_tropical_traj_mul x y) =
        tr_tensor_tropical_traj_mul (tr_tensor_tropical_traj_map f x)
                                    (tr_tensor_tropical_traj_map f y)`,
  REWRITE_TAC[tr_tensor_tropical_traj_map; tr_tensor_tropical_traj_mul;
              TR_TENSOR_TROPICAL_TRJ_IMAGE_SET_MUL]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_SUP = prove
 (`!(f:S->S') x y.
        tr_tensor_tropical_traj_map f (tr_tensor_tropical_traj_sup x y) =
        tr_tensor_tropical_traj_sup (tr_tensor_tropical_traj_map f x)
                                    (tr_tensor_tropical_traj_map f y)`,
  REWRITE_TAC[tr_tensor_tropical_traj_map; tr_tensor_tropical_traj_sup;
              IMAGE_UNION]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_MAP = prove
 (`!(f:S->S') (g:S'->S'') x.
        tr_tensor_tropical_traj_map g (tr_tensor_tropical_traj_map f x) =
        tr_tensor_tropical_traj_map (\s. g (f s)) x`,
  REWRITE_TAC[tr_tensor_tropical_traj_map; GSYM IMAGE_o; o_DEF; TR_TENSOR_TROPICAL_OBJ_MAP_MAP;
    ETA_AX]);;

let TR_TENSOR_TROPICAL_TRAJ_MAP_ID = prove
 (`!x:num->(S)layout#(idx->complex)->bool.
        (!n. x n SUBSET tr_tensor_tropical_obj)
        ==> tr_tensor_tropical_traj_map (\s. s) x = x`,
  REWRITE_TAC[tr_tensor_tropical_traj_map] THEN ONCE_REWRITE_TAC[FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC(SET_RULE
   `!f s:A->bool. (!y. y IN s ==> f y = y) ==> IMAGE f s = s`) THEN
  ASM_MESON_TAC[SUBSET; TR_TENSOR_TROPICAL_OBJ_MAP_ID]);;

let TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN = prove
 (`!m (J:S->bool) k x.
        0 < k /\ x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_sample k x IN tr_tensor_tropical_traj_on m J`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; tr_tensor_tropical_traj_sample;
    TR_TENSOR_TROPICAL_EXP_BOUND_SAMPLE]);;

let TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N = prove
 (`!k (x:num->(S)layout#(idx->complex)->bool) n.
        tr_tensor_tropical_traj_sample k x n = x (n DIV k)`,
  REWRITE_TAC[tr_tensor_tropical_traj_sample]);;

let TR_TENSOR_TROPICAL_TRAJ_SAMPLE_MUL = prove
 (`!k (x:num->(S)layout#(idx->complex)->bool) y.
        tr_tensor_tropical_traj_sample k (tr_tensor_tropical_traj_mul x y) =
        tr_tensor_tropical_traj_mul (tr_tensor_tropical_traj_sample k x)
                                    (tr_tensor_tropical_traj_sample k y)`,
  REWRITE_TAC[tr_tensor_tropical_traj_sample; tr_tensor_tropical_traj_mul]);;

let TR_TENSOR_TROPICAL_TRAJ_LIFT = prove
 (`!(J:S->bool) x.
        x IN tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod J
        ==> x IN tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J`,
  SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT]);;

(* ------------------------------------------------------------------------- *)
(* The transaction preorder.                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_tx = new_definition
 `tr_tensor_tropical_tx m (x:num->(S)layout#(idx->complex)->bool) y <=>
    !p d. 0 < d ==> tr_tensor_tropical_run m p d x y`;;

let TR_TENSOR_TROPICAL_TX_OF_LE = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y.
        (!n. x n SUBSET y n) ==> tr_tensor_tropical_tx m x y`,
  ASM_SMT_TAC[tr_tensor_tropical_tx; TR_TENSOR_TROPICAL_RUN_OF_SUBSET]);;

let TR_TENSOR_TROPICAL_TX_OF_DVD = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y.
        tr_tensor_tropical_traj m x /\ tr_tensor_tropical_traj m y /\
        (?N. !n. N <= n
                 ==> !a. a IN x n
                         ==> ?b. b IN y n /\
                                 ?z. z IN tr_tensor_tropical_obj /\
                                     b = tr_tensor_tropical_obj_mul a z)
        ==> tr_tensor_tropical_tx m x y`,
  ASM_SMT_TAC[tr_tensor_tropical_traj; tr_tensor_tropical_tx; TR_TENSOR_TROPICAL_RUN_OF_DVD]);;

let TR_TENSOR_TROPICAL_TX_TRANS = prove
 (`!m (J:S->bool) x y z.
        FINITE J /\ ~(J = {}) /\
        x IN tr_tensor_tropical_traj_on m J /\
        y IN tr_tensor_tropical_traj_on m J /\
        tr_tensor_tropical_tx m x y /\ tr_tensor_tropical_tx m y z
        ==> tr_tensor_tropical_tx m x z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; tr_tensor_tropical_tx] THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_RUN_COMPOSE THEN
  MAP_EVERY EXISTS_TAC [`y:num->(S)layout#(idx->complex)->bool`; `J:S->bool`] THEN
  ASM_MESON_TAC[ARITH_RULE `0 < d ==> 0 < d * 2`]);;

let TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ = prove
 (`!m (J:S->bool) x.
        x IN tr_tensor_tropical_traj_on m J ==> tr_tensor_tropical_traj m x`,
  SIMP_TAC[tr_tensor_tropical_traj_on; IN_ELIM_THM]);;

let TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS = prove
 (`!m (J:S->bool) x.
        x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj m x /\
            (!n. ~(x n = {})) /\
            (!n. x n SUBSET tr_tensor_tropical_obj) /\
            (!n a. a IN x n ==> a IN tr_tensor_tropical_obj) /\
            (!n a. a IN x n ==> tr_tensor_tropical_obj_allowed a m) /\
            tr_tensor_tropical_exp_bound x /\
            (!n a. a IN x n ==> tr_tensor_layout_supp (FST a) SUBSET J)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON]);;

let TR_TENSOR_TROPICAL_TX_COMPATIBLE = prove
 (`!m J:S->bool.
        FINITE J /\ ~(J = {})
        ==> tr_tensor_tropical_compatible
              (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              (tr_tensor_tropical_tx m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_compatible] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_LE_IFF; TR_TENSOR_TROPICAL_TX_OF_LE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TX_TRANS];
    ASM_SIMP_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_traj_mul;
      TR_TENSOR_TROPICAL_RUN_MUL; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS];
    ASM_SMT_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_traj_sup;
                TR_TENSOR_TROPICAL_RUN_UNION];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS; TR_TENSOR_TROPICAL_TX_OF_DVD;
      TR_TENSOR_TROPICAL_TRJ_ONE_IN;
      TR_TENSOR_TROPICAL_TRAJ_ONE_AT_N; TR_TENSOR_TROPICAL_OBJ_MUL_LID]]);;

let TR_TENSOR_TROPICAL_TX_MAP = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y (f:S->S').
        (!n. x n SUBSET tr_tensor_tropical_obj) /\ tr_tensor_tropical_tx m x y
        ==> tr_tensor_tropical_tx m (tr_tensor_tropical_traj_map f x)
                                    (tr_tensor_tropical_traj_map f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_run] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `d:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_SIMP_TAC[tr_tensor_tropical_traj_map;
    TR_TENSOR_TROPICAL_PLAY_MAP]);;

let TR_TENSOR_TROPICAL_TX_SAMPLE = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y k.
        tr_tensor_tropical_tx m x y /\ 0 < k
        ==> tr_tensor_tropical_tx m (tr_tensor_tropical_traj_sample k x)
                                    (tr_tensor_tropical_traj_sample k y)`,
  ASM_SIMP_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_traj_sample;
    TR_TENSOR_TROPICAL_RUN_SAMPLE]);;

let TR_TENSOR_TROPICAL_TX_KONST = prove
 (`!m a:(S)layout#(idx->complex).
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m
        ==> tr_tensor_tropical_tx m (tr_tensor_tropical_traj_konst a)
                                    tr_tensor_tropical_traj_one`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_traj_konst;
              tr_tensor_tropical_traj_one] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_RUN_EXPAND THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED) THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP TR_TENSOR_TROPICAL_TENDSTO_DIVIDE) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO]);;

let TR_TENSOR_TROPICAL_TRJ_MUL_SYM = prove
 (`!x y:num->(S)layout#(idx->complex)->bool.
        tr_tensor_tropical_traj_mul x y = tr_tensor_tropical_traj_mul y x`,
  REWRITE_TAC[tr_tensor_tropical_traj_mul; TR_TENSOR_TROPICAL_TRJ_SET_MUL_SYM]);;

let TR_TENSOR_TROPICAL_TX_DROP = prove
 (`!m (J:S->bool) x y.
        FINITE J /\ ~(J = {}) /\
        x IN tr_tensor_tropical_traj_on m J /\
        y IN tr_tensor_tropical_traj_on m J /\
        (!d. 0 < d
             ==> ?z. z IN tr_tensor_tropical_traj_on m J /\
                     tr_tensor_tropical_tx m x (tr_tensor_tropical_traj_mul y z) /\
                     ?N. !n. N <= n
                             ==> !a. a IN z n
                                     ==> tr_tensor_tropical_obj_bounded a
                                           (n DIV d))
        ==> tr_tensor_tropical_tx m x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_tx] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d * 2`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->(S)layout#(idx->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  ONCE_REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_MUL_SYM] THEN
  REWRITE_TAC[tr_tensor_tropical_tx] THEN
  DISCH_THEN(MP_TAC o SPECL [`p + 1`; `d * 2`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_RUN_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_tropical_traj_mul z (y:num->(S)layout#(idx->complex)->bool)`;
    `J:S->bool`] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS; TR_TENSOR_TROPICAL_TRJ_MUL_IN];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS; TR_TENSOR_TROPICAL_TRJ_MUL_IN];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `q:num`; `d * 2`;
                 `z:num->(S)layout#(idx->complex)->bool`;
                 `\n:num. {tr_tensor_tropical_obj_one:(S)layout#(idx->complex)}`;
                 `y:num->(S)layout#(idx->complex)->bool`]
    TR_TENSOR_TROPICAL_RUN_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS; TR_TENSOR_TROPICAL_RUN_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. tr_tensor_tropical_set_mul {tr_tensor_tropical_obj_one}
          ((y:num->(S)layout#(idx->complex)->bool) n)) = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_SET_MUL_LID; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS];
    ASM_SIMP_TAC[tr_tensor_tropical_traj_mul]]);;

(* ------------------------------------------------------------------------- *)
(* Rays of objects and the star unit.                                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_ray = new_definition
 `tr_tensor_tropical_ray m (a:(S)layout#(idx->complex)) =
    if a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m
    then \n. {tr_tensor_tropical_obj_pow a n}
    else tr_tensor_tropical_traj_one`;;

let TR_TENSOR_TROPICAL_RAY_AT_N = prove
 (`!m (a:(S)layout#(idx->complex)) n.
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m
        ==> tr_tensor_tropical_ray m a n = {tr_tensor_tropical_obj_pow a n}`,
  SIMP_TAC[tr_tensor_tropical_ray]);;

let TR_TENSOR_TROPICAL_RAY_IN = prove
 (`!m (J:S->bool) a.
        tr_tensor_layout_supp (FST a) SUBSET J
        ==> tr_tensor_tropical_ray m a IN tr_tensor_tropical_traj_on m J`,
  ASM_SMT_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_TRJ_ONE_IN;
    TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW; TR_TENSOR_TROPICAL_EXP_BOUND_RAY;
    TR_TENSOR_TROPICAL_TRJ_SUPP_POW]);;

let TR_TENSOR_TROPICAL_TRJ_POW_OBJ_ONE = prove
 (`!n. tr_tensor_tropical_obj_pow
         (tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) n =
       tr_tensor_tropical_obj_one`,
  SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_POW_PRODUCT; TR_TENSOR_TROPICAL_TRJ_PRODUCT_ONE;
           FINITE_NUMSEG_LT]);;

let TR_TENSOR_TROPICAL_RAY_ONE = prove
 (`!m. tr_tensor_tropical_ray m
         (tr_tensor_tropical_obj_one:(S)layout#(idx->complex)) =
       tr_tensor_tropical_traj_one`,
  REWRITE_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_ONE_IN;
              TR_TENSOR_TROPICAL_OBJ_ALLOWED_ONE; TR_TENSOR_TROPICAL_TRJ_POW_OBJ_ONE;
              tr_tensor_tropical_traj_one]);;

let TR_TENSOR_TROPICAL_RAY_MUL = prove
 (`!m a b:(S)layout#(idx->complex).
        a IN tr_tensor_tropical_obj /\ b IN tr_tensor_tropical_obj /\
        tr_tensor_tropical_obj_allowed a m /\ tr_tensor_tropical_obj_allowed b m
        ==> tr_tensor_tropical_ray m (tr_tensor_tropical_obj_mul a b) =
            tr_tensor_tropical_traj_mul (tr_tensor_tropical_ray m a)
                                        (tr_tensor_tropical_ray m b)`,
  ASM_SIMP_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_MUL_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_MUL; tr_tensor_tropical_traj_mul;
    TR_TENSOR_TROPICAL_TRJ_SET_MUL_SING; TR_TENSOR_TROPICAL_TRJ_MUL_POW]);;

let TR_TENSOR_TROPICAL_RAY_POW = prove
 (`!m (a:(S)layout#(idx->complex)) k.
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m
        ==> tr_tensor_tropical_ray m (tr_tensor_tropical_obj_pow a k) =
            tr_tensor_tropical_traj_pow (tr_tensor_tropical_ray m a) k`,
  ASM_SMT_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_POW_IN;
              TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW; FUN_EQ_THM;
              TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_TRJ_SET_POW_SING;
              TR_TENSOR_TROPICAL_TRJ_POW_MUL]);;

(* The terms of the structure of trajectories over J in mode m (carrier, unit, *)
(* product, join) and of its order tx m, in the order in which the theorems   *)
(* of the separation file take them, for ISPECL.                              *)

let TR_TENSOR_TROPICAL_TRJ_STRUCTURE =
  let tm = `tr_tensor_tropical_compatible
              (tr_tensor_tropical_traj_on m (J:S->bool),tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              (tr_tensor_tropical_tx m)` in
  fun m j ->
    let tm' = vsubst [m,`m:tr_tensor_tropical_mode`; j,mk_var("J",type_of j)]
                     (inst (type_match `:S->bool` (type_of j) []) tm) in
    striplist dest_pair (rand(rator tm')) @ [rand tm'];;

let TR_TENSOR_TROPICAL_RAY_PROD = prove
 (`!m (J:S->bool) (s:B->bool) f.
        FINITE s /\
        (!i. i IN s
             ==> f i IN tr_tensor_tropical_obj /\
                 tr_tensor_tropical_obj_allowed (f i) m /\
                 tr_tensor_layout_supp (FST (f i)) SUBSET J)
        ==> tr_tensor_tropical_ray m (tr_tensor_tropical_obj_product s f) =
            tr_tensor_tropical_prod
              (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              s (\i. tr_tensor_tropical_ray m (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MP_TAC(ISPECL
   (butlast(TR_TENSOR_TROPICAL_TRJ_STRUCTURE `m:tr_tensor_tropical_mode` `J:S->bool`) @
    [`\i:B. tr_tensor_tropical_ray m ((f:B->(S)layout#(idx->complex)) i)`])
   TR_TENSOR_TROPICAL_PROD_CLAUSES) THEN
  ANTS_TAC THENL
   [SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; tr_tensor_tropical_sup_distrib];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ins")) THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN ASM_SMT_TAC[FINITE_INDUCT_STRONG;
    TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY; TR_TENSOR_TROPICAL_RAY_ONE;
    TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT; TR_TENSOR_TROPICAL_RAY_IN;
    TR_TENSOR_TROPICAL_RAY_MUL; TR_TENSOR_TROPICAL_OBJ_PRODUCT_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_PROD]);;

let TR_TENSOR_TROPICAL_MAP_RAY = prove
 (`!m (a:(S)layout#(idx->complex)) (f:S->S').
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m
        ==> tr_tensor_tropical_traj_map f (tr_tensor_tropical_ray m a) =
            tr_tensor_tropical_ray m (tr_tensor_tropical_obj_map f a)`,
  ASM_SIMP_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_MAP_IN;
               TR_TENSOR_TROPICAL_OBJ_ALLOWED_MAP] THEN
  ASM_SMT_TAC[tr_tensor_tropical_traj_map; IMAGE_CLAUSES; TR_TENSOR_TROPICAL_TRJ_MAP_POW]);;

let TR_TENSOR_TROPICAL_LIFT_RAY = prove
 (`!a:(S)layout#(idx->complex).
        a IN tr_tensor_tropical_obj /\
        tr_tensor_tropical_obj_allowed a tr_tensor_tropical_mode_mod
        ==> tr_tensor_tropical_ray tr_tensor_tropical_mode_mod a =
            tr_tensor_tropical_ray tr_tensor_tropical_mode_strict a`,
  SIMP_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT]);;

let TR_TENSOR_TROPICAL_TX_RAY_RES = prove
 (`!m r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw s /\
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj r) m /\
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj s) m /\
        tr_tensor_layout_res complex_ring (FST r) (SND r) (FST s) (SND s)
        ==> tr_tensor_tropical_tx m
              (tr_tensor_tropical_ray m (tr_tensor_tropical_raw_obj s))
              (tr_tensor_tropical_ray m (tr_tensor_tropical_raw_obj r))`,
  ASM_SIMP_TAC[tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    tr_tensor_tropical_tx] THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_RUN_POWER_RES]);;

let TR_TENSOR_TROPICAL_TRJ_STAR_FACTS = prove
 (`!(J:S->bool) s m.
        FINITE J /\ s IN J
        ==> tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J s (ixnums 2))
              IN tr_tensor_tropical_obj /\
            tr_tensor_tropical_obj_allowed
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J s (ixnums 2)))
              m /\
            tr_tensor_layout_supp
              (FST (tr_tensor_tropical_raw_obj
                      (tr_tensor_tropical_raw_star J s (ixnums 2)))) SUBSET J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixnums 2) /\ ~(ixnums 2 = {})` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `Ixn 0` THEN ASM_SMT_TAC[TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_STAR_ALLOWED; TR_TENSOR_TROPICAL_TRJ_SUPP_STAR;
    TR_TENSOR_TROPICAL_RAW_OBJ_IN; tr_tensor_tropical_raw_star; TR_TENSOR_TROPICAL_RAW_PI_RAW;
    TR_TENSOR_TROPICAL_RAW_EDGE_RAW]);;

let TR_TENSOR_TROPICAL_STAR_UNIT = prove
 (`!m (J:S->bool) s.
        FINITE J /\ s IN J
        ==> tr_tensor_tropical_is_power_unit
              (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              (tr_tensor_tropical_tx m)
              (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_star J s (ixnums 2))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_TRJ_STAR_FACTS) THEN
  ABBREV_TAC `a = tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_star (J:S->bool) s (ixnums 2))` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_tropical_is_power_unit; TR_TENSOR_TROPICAL_RAY_IN] THEN
  X_GEN_TAC `x:num->(S)layout#(idx->complex)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS) THEN
  MP_TAC(ISPECL [`x:num->(S)layout#(idx->complex)->bool`; `s:S`;
                 `m:tr_tensor_tropical_mode`; `J:S->bool`]
    TR_TENSOR_TROPICAL_EXP_BOUND_FROM_STAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_POW; GSYM TR_TENSOR_TROPICAL_RAY_POW;
    tr_tensor_tropical_ray; TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW;
    tr_tensor_tropical_tx; GSYM TR_TENSOR_TROPICAL_TRJ_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Root-stable comparison and price extension to strict mode.                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_stable = new_definition
 `tr_tensor_tropical_stable m (x:num->(S)layout#(idx->complex)->bool) <=>
    (!k. 0 < k
         ==> tr_tensor_tropical_tx m x
               (tr_tensor_tropical_traj_sample k (tr_tensor_tropical_traj_pow x k))) /\
    (!k. 0 < k
         ==> tr_tensor_tropical_tx m
               (tr_tensor_tropical_traj_sample k (tr_tensor_tropical_traj_pow x k))
               x)`;;

let TR_TENSOR_TROPICAL_TRJ_POW_IN = prove
 (`!m (J:S->bool) x k.
        x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_pow x k IN tr_tensor_tropical_traj_on m J`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_tensor_tropical_traj_pow; TR_TENSOR_TROPICAL_TRJ_ONE_IN;
               TR_TENSOR_TROPICAL_TRJ_MUL_IN]);;

let TR_TENSOR_TROPICAL_TRJ_TX_MUL_RIGHT = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y z.
        (!n. x n SUBSET tr_tensor_tropical_obj) /\
        (!n. z n SUBSET tr_tensor_tropical_obj) /\
        (!n a. a IN z n ==> tr_tensor_tropical_obj_allowed a m) /\
        tr_tensor_tropical_tx m x y
        ==> tr_tensor_tropical_tx m (tr_tensor_tropical_traj_mul x z)
                                    (tr_tensor_tropical_traj_mul y z)`,
  ASM_SMT_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_traj_mul;
    TR_TENSOR_TROPICAL_RUN_MUL]);;

let TR_TENSOR_TROPICAL_TRJ_TX_MUL_LEFT = prove
 (`!m (x:num->(S)layout#(idx->complex)->bool) y z.
        (!n. x n SUBSET tr_tensor_tropical_obj) /\
        (!n. z n SUBSET tr_tensor_tropical_obj) /\
        (!n a. a IN z n ==> tr_tensor_tropical_obj_allowed a m) /\
        tr_tensor_tropical_tx m x y
        ==> tr_tensor_tropical_tx m (tr_tensor_tropical_traj_mul z x)
                                    (tr_tensor_tropical_traj_mul z y)`,
  ONCE_REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_MUL_SYM] THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TX_MUL_RIGHT]);;

let TR_TENSOR_TROPICAL_TRJ_STABLE_BOUND = prove
 (`!(a:(S)layout#(idx->complex)) k d j n.
        tr_tensor_tropical_obj_bounded a k /\ 0 < d
        ==> tr_tensor_tropical_obj_bounded
              (tr_tensor_tropical_obj_pow
                 (tr_tensor_tropical_obj_pow a (n DIV ((k * d + 1) * j))) j)
              (n DIV d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO THEN
  EXISTS_TAC `(k * n DIV ((k * d + 1) * j)) * j` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_POW; LE_RDIV_EQ]);;

let TR_TENSOR_TROPICAL_STABLE_COMPARE = prove
 (`!m (J:S->bool) x y.
        FINITE J /\ ~(J = {}) /\
        x IN tr_tensor_tropical_traj_on m J /\
        y IN tr_tensor_tropical_traj_on m J /\
        tr_tensor_tropical_stable m x /\ tr_tensor_tropical_stable m y /\
        (!v. tr_tensor_tropical_is_price
               (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
                tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
               (tr_tensor_tropical_tx m) v
             ==> v x <= v y)
        ==> tr_tensor_tropical_tx m x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s:S. s IN J` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_TRJ_STAR_FACTS) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_STAR_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_star (J:S->bool) s (ixnums 2))` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_DROP THEN EXISTS_TAC `J:S->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (TR_TENSOR_TROPICAL_TRJ_STRUCTURE `m:tr_tensor_tropical_mode` `J:S->bool` @
    [`tr_tensor_tropical_ray m (a:(S)layout#(idx->complex))`;
     `x:num->(S)layout#(idx->complex)->bool`;
     `y:num->(S)layout#(idx->complex)->bool`; `k * d + 1`])
   TR_TENSOR_TROPICAL_COMPATIBLE_ITERATES) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; TR_TENSOR_TROPICAL_TRAJ_POW;
    TR_TENSOR_TROPICAL_TX_COMPATIBLE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < (k * d + 1) * j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT; ARITH_RULE `0 < k * d + 1`]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_tropical_ray m (a:(S)layout#(idx->complex)) IN
                tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAY_IN]; ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_tropical_traj_sample ((k * d + 1) * j)
                (tr_tensor_tropical_traj_pow
                   (tr_tensor_tropical_ray m (a:(S)layout#(idx->complex))) j)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
    MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_TRANS THEN
    MAP_EVERY EXISTS_TAC
     [`J:S->bool`;
      `tr_tensor_tropical_traj_sample ((k * d + 1) * j)
         (tr_tensor_tropical_traj_pow (x:num->(S)layout#(idx->complex)->bool)
            ((k * d + 1) * j))`] THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[tr_tensor_tropical_stable]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_TRANS THEN
    MAP_EVERY EXISTS_TAC
     [`J:S->bool`;
      `tr_tensor_tropical_traj_mul
         (tr_tensor_tropical_traj_sample ((k * d + 1) * j)
            (tr_tensor_tropical_traj_pow (y:num->(S)layout#(idx->complex)->bool)
               ((k * d + 1) * j)))
         (tr_tensor_tropical_traj_sample ((k * d + 1) * j)
            (tr_tensor_tropical_traj_pow
               (tr_tensor_tropical_ray m (a:(S)layout#(idx->complex))) j))`] THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN;
                 TR_TENSOR_TROPICAL_TRJ_MUL_IN] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_MUL; TR_TENSOR_TROPICAL_TX_SAMPLE];
      MATCH_MP_TAC TR_TENSOR_TROPICAL_TRJ_TX_MUL_RIGHT THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS;
                      TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS;
                      TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS;
                      TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
        ALL_TAC] THEN
      ASM_SMT_TAC[tr_tensor_tropical_stable]];
    EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N;
      TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_RAY_AT_N;
      TR_TENSOR_TROPICAL_TRJ_SET_POW_SING; TR_TENSOR_TROPICAL_OBJ_POW_IN;
        TR_TENSOR_TROPICAL_TRJ_STABLE_BOUND]]);;

let TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_STRICT = prove
 (`!(J:S->bool) v.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_mod) v
        ==> ?w. tr_tensor_tropical_is_price
                  (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
                   tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
                   tr_tensor_tropical_traj_sup)
                  (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
                !x. x IN tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod J
                    ==> w x = v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s:S. s IN J` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:S->bool`; `s:S`; `tr_tensor_tropical_mode_mod`]
    TR_TENSOR_TROPICAL_TRJ_STAR_FACTS) THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J:S->bool`; `s:S`]
    TR_TENSOR_TROPICAL_STAR_UNIT) THEN
  ABBREV_TAC `a = tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_star (J:S->bool) s (ixnums 2))` THEN
  MP_TAC(ISPECL
   (TR_TENSOR_TROPICAL_TRJ_STRUCTURE `tr_tensor_tropical_mode_strict` `J:S->bool` @
    TR_TENSOR_TROPICAL_TRJ_STRUCTURE `tr_tensor_tropical_mode_mod` `J:S->bool` @
    [`v:(num->(S)layout#(idx->complex)->bool)->real`;
     `\x:num->(S)layout#(idx->complex)->bool. x`;
     `tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
        (a:(S)layout#(idx->complex))`])
   TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_IMAGE) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; TR_TENSOR_TROPICAL_TX_COMPATIBLE;
              TR_TENSOR_TROPICAL_TRAJ_LIFT; TR_TENSOR_TROPICAL_RAY_IN;
              TR_TENSOR_TROPICAL_LIFT_RAY; tr_tensor_tropical_sup_distrib;
              tr_tensor_tropical_tx; TR_TENSOR_TROPICAL_RUN_OF_STRICT]);;

(* ------------------------------------------------------------------------- *)
(* Moving sites; price extension along site maps.                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_moves = new_definition
 `tr_tensor_tropical_moves (f:S->S')
     (u:num->(S')layout#(idx->complex)->bool)
     (x:num->(S)layout#(idx->complex)->bool) <=>
    !n a. a IN u n
          ==> ?g. (!s. g (f s) = s) /\ tr_tensor_tropical_obj_map g a IN x n`;;

let TR_TENSOR_TROPICAL_MOVES_RETRACT = prove
 (`!(f:S->S') g u.
        (!s. g (f s) = s)
        ==> tr_tensor_tropical_moves f u (tr_tensor_tropical_traj_map g u)`,
  ASM_SMT_TAC[tr_tensor_tropical_moves; tr_tensor_tropical_traj_map; FUN_IN_IMAGE]);;

let TR_TENSOR_TROPICAL_MOVES_SUP = prove
 (`!(f:S->S') u w x y.
        tr_tensor_tropical_moves f u x /\ tr_tensor_tropical_moves f w y
        ==> tr_tensor_tropical_moves f (tr_tensor_tropical_traj_sup u w)
                                       (tr_tensor_tropical_traj_sup x y)`,
  REWRITE_TAC[tr_tensor_tropical_moves; tr_tensor_tropical_traj_sup; IN_UNION] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_MOVES_TRANSFER = prove
 (`!m (f:S->S') u x y.
        tr_tensor_tropical_moves f u y /\
        tr_tensor_tropical_tx m (tr_tensor_tropical_traj_map f x) u
        ==> tr_tensor_tropical_tx m x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_tx; tr_tensor_tropical_run] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `d:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_RETRACT THEN
  MAP_EVERY EXISTS_TAC [`f:S->S'`; `(u:num->(S')layout#(idx->complex)->bool) n`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_tropical_traj_map;
                              tr_tensor_tropical_moves]) THEN
  ASM_SIMP_TAC[]);;

let TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET = prove
 (`!m (J:S->bool) (J':S'->bool) f x.
        (!s. s IN J ==> f s IN J') /\ x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_map f x IN tr_tensor_tropical_traj_on m J'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:S->S') J SUBSET J'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_ON_MONO; TR_TENSOR_TROPICAL_TRAJ_MAP_IN]);;

let TR_TENSOR_TROPICAL_TRJ_CONVEX_LE1 = prove
 (`!a b t. &0 <= t /\ a <= b ==> a <= (&1 - t) * a + t * b`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`t:real`; `b - a:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_TRJ_CONVEX_LE2 = prove
 (`!a b t. t <= &1 /\ b <= a ==> b <= (&1 - t) * a + t * b`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`&1 - t:real`; `a - b:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_IS_PRICE_SITE_EXTEND = prove
 (`!m (J:S->bool) (J':S'->bool) v f g h t.
        FINITE J' /\ ~(J' = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        (!s. s IN J ==> f s IN J') /\
        (!s. s IN J' ==> g s IN J /\ h s IN J) /\
        (!s. g (f s) = s) /\ (!s. h (f s) = s) /\ &0 <= t /\ t <= &1
        ==> ?v'. tr_tensor_tropical_is_price
                   (tr_tensor_tropical_traj_on m J',tr_tensor_tropical_traj_one,
                    tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
                   (tr_tensor_tropical_tx m) v' /\
                 (!x. x IN tr_tensor_tropical_traj_on m J
                      ==> v' (tr_tensor_tropical_traj_map f x) = v x) /\
                 (!u. u IN tr_tensor_tropical_traj_on m J'
                      ==> v' u <= (&1 - t) * v (tr_tensor_tropical_traj_map g u) +
                                  t * v (tr_tensor_tropical_traj_map h u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s':S'. s' IN J'` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_tropical_is_price]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmono")
    (CONJUNCTS_THEN2 (LABEL_TAC "vmul") (LABEL_TAC "vjn"))) THEN
  SUBGOAL_THEN
   `!u. u IN tr_tensor_tropical_traj_on m (J':S'->bool)
        ==> tr_tensor_tropical_traj_map g u IN tr_tensor_tropical_traj_on m (J:S->bool) /\
            tr_tensor_tropical_traj_map h u IN tr_tensor_tropical_traj_on m J`
  (LABEL_TAC "ghin") THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   (TR_TENSOR_TROPICAL_TRJ_STRUCTURE `m:tr_tensor_tropical_mode` `J':S'->bool` @
    [`tr_tensor_tropical_ray m
        (tr_tensor_tropical_raw_obj
           (tr_tensor_tropical_raw_star (J':S'->bool) s' (ixnums 2)))`] @
    TR_TENSOR_TROPICAL_TRJ_STRUCTURE `m:tr_tensor_tropical_mode` `J:S->bool` @
    [`v:(num->(S)layout#(idx->complex)->bool)->real`;
     `tr_tensor_tropical_traj_map (f:S->S')`;
     `\u:num->(S')layout#(idx->complex)->bool.
         (&1 - t) * v (tr_tensor_tropical_traj_map (g:S'->S) u) +
         t * v (tr_tensor_tropical_traj_map (h:S'->S) u)`;
     `tr_tensor_tropical_moves (f:S->S')`])
   TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_MOVE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; TR_TENSOR_TROPICAL_TX_COMPATIBLE;
               TR_TENSOR_TROPICAL_STAR_UNIT; TR_TENSOR_TROPICAL_TRAJ_MAP_ONE;
               TR_TENSOR_TROPICAL_TRAJ_MAP_MUL; TR_TENSOR_TROPICAL_MOVES_SUP] THEN
  REPEAT CONJ_TAC THENL
   [SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; tr_tensor_tropical_sup_distrib];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET];
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `b:num->(S)layout#(idx->complex)->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_TRAJ_MAP_MAP] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_MAP_ID; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_MOVES_TRANSFER];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_MOVES_RETRACT; TR_TENSOR_TROPICAL_TRJ_CONVEX_LE1;
      TR_TENSOR_TROPICAL_TRJ_CONVEX_LE2]]);;

let TR_TENSOR_TROPICAL_IS_PRICE_COMAP = prove
 (`!m (J:S->bool) (J':S'->bool) v f.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J',tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        (!s. s IN J ==> f s IN J')
        ==> tr_tensor_tropical_is_price
              (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              (tr_tensor_tropical_tx m) (\x. v (tr_tensor_tropical_traj_map f x))`,
  ASM_SMT_TAC[tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET;
    TR_TENSOR_TROPICAL_TRAJ_MAP_MUL; TR_TENSOR_TROPICAL_TRAJ_MAP_SUP;
    TR_TENSOR_TROPICAL_TX_MAP; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Baskets.                                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_basket = new_definition
 `tr_tensor_tropical_basket m (Is:B->bool) (lt:B->(S)layout#(idx->complex))
                            (w:B->real) <=>
    FINITE Is /\
    !i. i IN Is
        ==> lt i IN tr_tensor_tropical_obj /\
            tr_tensor_tropical_obj_allowed (lt i) m /\ &0 < w i`;;

let tr_tensor_tropical_basket_cost = new_definition
 `tr_tensor_tropical_basket_cost (Is:B->bool) (w:B->real) (p:B->num) =
    sum Is (\i. &(p i) * w i)`;;

let tr_tensor_tropical_basket_pack = new_definition
 `tr_tensor_tropical_basket_pack (Is:B->bool) (lt:B->(S)layout#(idx->complex))
                                 (p:B->num) =
    tr_tensor_tropical_obj_product Is
      (\i. tr_tensor_tropical_obj_pow (lt i) (p i))`;;

let TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w.
        tr_tensor_tropical_basket m Is lt w
        ==> FINITE Is /\
            (!i. i IN Is ==> lt i IN tr_tensor_tropical_obj) /\
            (!i. i IN Is ==> tr_tensor_tropical_obj_allowed (lt i) m) /\
            (!i. i IN Is ==> &0 < w i)`,
  SIMP_TAC[tr_tensor_tropical_basket]);;

let TR_TENSOR_TROPICAL_BASKET_PACK_ZERO = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_basket_pack Is lt (\i. 0) =
            tr_tensor_tropical_obj_one`,
  ASM_SIMP_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_TRJ_PRODUCT_ONE]);;

let TR_TENSOR_TROPICAL_BASKET_COST_ZERO = prove
 (`!(Is:B->bool) w. tr_tensor_tropical_basket_cost Is w (\i. 0) = &0`,
  REWRITE_TAC[tr_tensor_tropical_basket_cost; REAL_MUL_LZERO; SUM_0]);;

let TR_TENSOR_TROPICAL_BASKET_PACK_ADD = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p q.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_basket_pack Is lt (\i. p i + q i) =
            tr_tensor_tropical_obj_mul (tr_tensor_tropical_basket_pack Is lt p)
                                       (tr_tensor_tropical_basket_pack Is lt q)`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    TR_TENSOR_TROPICAL_TRJ_POW_ADD; TR_TENSOR_TROPICAL_TRJ_PRODUCT_MUL]);;

let TR_TENSOR_TROPICAL_BASKET_COST_ADD = prove
 (`!(Is:B->bool) w p q.
        FINITE Is
        ==> tr_tensor_tropical_basket_cost Is w (\i. p i + q i) =
            tr_tensor_tropical_basket_cost Is w p +
            tr_tensor_tropical_basket_cost Is w q`,
  SIMP_TAC[tr_tensor_tropical_basket_cost; GSYM REAL_OF_NUM_ADD;
           REAL_ADD_RDISTRIB; SUM_ADD]);;

let TR_TENSOR_TROPICAL_BASKET_PACK_SCALE = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p k.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_basket_pack Is lt (\i. p i * k) =
            tr_tensor_tropical_obj_pow (tr_tensor_tropical_basket_pack Is lt p) k`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    TR_TENSOR_TROPICAL_TRJ_POW_MUL; TR_TENSOR_TROPICAL_TRJ_PRODUCT_POW]);;

let TR_TENSOR_TROPICAL_BASKET_COST_SCALE = prove
 (`!(Is:B->bool) w p k.
        FINITE Is
        ==> tr_tensor_tropical_basket_cost Is w (\i. p i * k) =
            tr_tensor_tropical_basket_cost Is w p * &k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_basket_cost; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_basket_pack Is lt p IN tr_tensor_tropical_obj /\
            tr_tensor_tropical_obj_allowed (tr_tensor_tropical_basket_pack Is lt p) m`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_OBJ_PRODUCT_IN; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_PROD; TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW]);;

let TR_TENSOR_TROPICAL_BASKET_COST_MONO = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p q.
        tr_tensor_tropical_basket m Is lt w /\ (!i. i IN Is ==> p i <= q i)
        ==> tr_tensor_tropical_basket_cost Is w p <=
            tr_tensor_tropical_basket_cost Is w q`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_cost; SUM_LE;
    REAL_LE_RMUL]);;

let TR_TENSOR_TROPICAL_BASKET_LE_COST = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p i.
        tr_tensor_tropical_basket m Is lt w /\ i IN Is
        ==> &(p i) * w i <= tr_tensor_tropical_basket_cost Is w p`,
  REWRITE_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_cost] THEN
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; REAL_LE_MUL]);;

let TR_TENSOR_TROPICAL_BASKET_PACK_DVD = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w p q.
        tr_tensor_tropical_basket m Is lt w /\ (!i. i IN Is ==> p i <= q i)
        ==> ?z. z IN tr_tensor_tropical_obj /\
                tr_tensor_tropical_basket_pack Is lt q =
                tr_tensor_tropical_obj_mul (tr_tensor_tropical_basket_pack Is lt p)
                                           z`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `tr_tensor_tropical_basket_pack (Is:B->bool)
                (lt:B->(S)layout#(idx->complex)) (\i. q i - p i)` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED; TR_TENSOR_TROPICAL_BASKET_PACK_ADD;
              tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
              TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_TROPICAL_OBJ_POW_IN]);;

let tr_tensor_tropical_basket_menu = new_definition
 `tr_tensor_tropical_basket_menu (Is:B->bool) (lt:B->(S)layout#(idx->complex))
                                 (w:B->real) (c:real) =
    {tr_tensor_tropical_basket_pack Is lt p | p |
     tr_tensor_tropical_basket_cost Is w p <= c}`;;

let TR_TENSOR_TROPICAL_TRJ_IN_MENU = prove
 (`!(Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c x.
        x IN tr_tensor_tropical_basket_menu Is lt w c <=>
        ?p. tr_tensor_tropical_basket_cost Is w p <= c /\
            x = tr_tensor_tropical_basket_pack Is lt p`,
  REWRITE_TAC[tr_tensor_tropical_basket_menu; IN_ELIM_THM]);;

let TR_TENSOR_TROPICAL_TRJ_COST_DELTA = prove
 (`!(Is:B->bool) w i k.
        i IN Is
        ==> tr_tensor_tropical_basket_cost Is w (\j. if j = i then k else 0) =
            &k * w i`,
  ASM_SMT_TAC[tr_tensor_tropical_basket_cost; SUM_EQ; SUM_DELTA]);;

let TR_TENSOR_TROPICAL_TRJ_PACK_DELTA = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w i k.
        tr_tensor_tropical_basket m Is lt w /\ i IN Is
        ==> tr_tensor_tropical_basket_pack Is lt (\j. if j = i then k else 0) =
            tr_tensor_tropical_obj_pow (lt i) k`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_TRJ_PRODUCT_DELTA]);;

let TR_TENSOR_TROPICAL_BASKET_POW_MEM = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w i k c.
        tr_tensor_tropical_basket m Is lt w /\ i IN Is /\ &k * w i <= c
        ==> tr_tensor_tropical_obj_pow (lt i) k IN
            tr_tensor_tropical_basket_menu Is lt w c`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU; TR_TENSOR_TROPICAL_TRJ_COST_DELTA;
    TR_TENSOR_TROPICAL_TRJ_PACK_DELTA]);;

let TR_TENSOR_TROPICAL_BASKET_ONE_MEM = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c.
        tr_tensor_tropical_basket m Is lt w /\ &0 <= c
        ==> tr_tensor_tropical_obj_one IN tr_tensor_tropical_basket_menu Is lt w c`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU; TR_TENSOR_TROPICAL_BASKET_COST_ZERO;
    TR_TENSOR_TROPICAL_BASKET_PACK_ZERO]);;

let TR_TENSOR_TROPICAL_BASKET_MENU_MONO = prove
 (`!(Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c d.
        c <= d
        ==> tr_tensor_tropical_basket_menu Is lt w c SUBSET
            tr_tensor_tropical_basket_menu Is lt w d`,
  REWRITE_TAC[SUBSET; TR_TENSOR_TROPICAL_TRJ_IN_MENU] THEN
  MESON_TAC[REAL_LE_TRANS]);;

let TR_TENSOR_TROPICAL_BASKET_MUL_MEM = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c d x y.
        tr_tensor_tropical_basket m Is lt w /\
        x IN tr_tensor_tropical_basket_menu Is lt w c /\
        y IN tr_tensor_tropical_basket_menu Is lt w d
        ==> tr_tensor_tropical_obj_mul x y IN
            tr_tensor_tropical_basket_menu Is lt w (c + d)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU; TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS;
    TR_TENSOR_TROPICAL_BASKET_COST_ADD; TR_TENSOR_TROPICAL_BASKET_PACK_ADD]);;

let TR_TENSOR_TROPICAL_BASKET_MENU_POW = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c k.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_set_pow (tr_tensor_tropical_basket_menu Is lt w c) k
            SUBSET tr_tensor_tropical_basket_menu Is lt w (&k * c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_set_pow; TR_TENSOR_TROPICAL_BASKET_ONE_MEM;
              TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL; REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB;
              TR_TENSOR_TROPICAL_BASKET_MUL_MEM]);;

let TR_TENSOR_TROPICAL_BASKET_WORD_MEM = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w (s:C->bool) f.
        tr_tensor_tropical_basket m Is lt w /\ FINITE s /\
        (!j. j IN s ==> f j IN Is)
        ==> tr_tensor_tropical_obj_product s (\j. lt (f j)) IN
            tr_tensor_tropical_basket_menu Is lt w (sum s (\j. w (f j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY; SUM_CLAUSES; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_ONE_MEM; TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT;
              SUM_CLAUSES; TR_TENSOR_TROPICAL_BASKET_MUL_MEM;
              TR_TENSOR_TROPICAL_BASKET_POW_MEM; TR_TENSOR_TROPICAL_TRJ_POW_1]);;

let TR_TENSOR_TROPICAL_BASKET_COUNTS_BOUNDED = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w.
        tr_tensor_tropical_basket m Is lt w
        ==> ?C. !n p. tr_tensor_tropical_basket_cost Is w p <= &n
                      ==> !i. i IN Is ==> p i <= C i * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?C:B->num. !i. inv((w:B->real) i) <= &(C i)`
    (X_CHOOSE_TAC `C:B->num`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; REAL_ARCH_SIMPLE]; ALL_TAC] THEN
  EXISTS_TAC `C:B->num` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&(p i) * (w:B->real) i <= &n` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_TROPICAL_BASKET_LE_COST; REAL_LE_TRANS];
      ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&n * inv((w:B->real) i)` THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_LMUL; tr_tensor_tropical_basket]);;

let TR_TENSOR_TROPICAL_BASKET_FINITE_COST = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w c.
        tr_tensor_tropical_basket m Is lt w
        ==> FINITE {p | (!i. ~(i IN Is) ==> p i = 0) /\
                        tr_tensor_tropical_basket_cost Is w p <= c}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:B->num` o MATCH_MP TR_TENSOR_TROPICAL_BASKET_COUNTS_BOUNDED) THEN
  X_CHOOSE_TAC `n:num` (SPEC `c:real` REAL_ARCH_SIMPLE) THEN
  SUBGOAL_THEN `FINITE (Is:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_basket]; ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\i:B. (C:B->num) i * n) Is` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `K0:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p:B->num | IMAGE p Is SUBSET {k | k <= K0} /\
                          {i | ~(p i = (\i:B. 0) i)} SUBSET Is}` THEN
  ASM_SIMP_TAC[FINITE_RESTRICTED_FUNSPACE; FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM;
    FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_tropical_basket_traj = new_definition
 `tr_tensor_tropical_basket_traj (Is:B->bool) (lt:B->(S)layout#(idx->complex))
                                 (w:B->real) =
    \n. tr_tensor_tropical_basket_menu Is lt w (&n)`;;

let TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N = prove
 (`!(Is:B->bool) (lt:B->(S)layout#(idx->complex)) w n.
        tr_tensor_tropical_basket_traj Is lt w n =
        tr_tensor_tropical_basket_menu Is lt w (&n)`,
  REWRITE_TAC[tr_tensor_tropical_basket_traj]);;

let TR_TENSOR_TROPICAL_TRJ_PACK_SUPP = prove
 (`!m (J:S->bool) (Is:B->bool) lt w p.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J)
        ==> tr_tensor_layout_supp
              (FST (tr_tensor_tropical_basket_pack Is lt p)) SUBSET J`,
  REWRITE_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_basket_pack] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_SUPP_PRODUCT; UNIONS_SUBSET; SUBSET_TRANS;
    TR_TENSOR_TROPICAL_TRJ_SUPP_POW]);;

let TR_TENSOR_TROPICAL_BASKET_TRAJ_IN = prove
 (`!m (J:S->bool) (Is:B->bool) lt w.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J)
        ==> tr_tensor_tropical_basket_traj Is lt w IN
            tr_tensor_tropical_traj_on m J`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON; TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_ONE_MEM];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU; TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED];
    ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU; TR_TENSOR_TROPICAL_TRJ_PACK_SUPP]] THEN
  REWRITE_TAC[tr_tensor_tropical_exp_bound; TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:B->num` o
    MATCH_MP TR_TENSOR_TROPICAL_BASKET_COUNTS_BOUNDED) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  SUBGOAL_THEN
   `?kk:B->num. !i. i IN Is
                   ==> tr_tensor_tropical_obj_bounded
                         ((lt:B->(S)layout#(idx->complex)) i) (kk i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_MESON_TAC[TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`nsum (Is:B->bool) (\i. kk i * (C:B->num) i)`; `0`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU] THEN
  X_GEN_TAC `x:(S)layout#(idx->complex)` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_basket_pack] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO THEN
  EXISTS_TAC `nsum (Is:B->bool) (\i. kk i * (p:B->num) i)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_PROD; TR_TENSOR_TROPICAL_OBJ_BOUNDED_POW];
    ASM_SMT_TAC[NSUM_RMUL; NSUM_LE; MULT_ASSOC; LE_MULT_LCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* Stability of baskets.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_TRJ_SPLIT_COST = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w C p r c.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> r / w i < &(C i)) /\ &0 <= c /\
        tr_tensor_tropical_basket_cost Is w p <= c + r
        ==> tr_tensor_tropical_basket_cost Is w (\i. p i - C i) <= c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  ASM_CASES_TAC `!i:B. i IN Is ==> (p:B->num) i <= C i` THENL
   [ASM_SMT_TAC[tr_tensor_tropical_basket_cost; SUM_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; NOT_LE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_basket_cost Is w (p:B->num) =
    tr_tensor_tropical_basket_cost Is w (\i. p i - (C:B->num) i) +
    tr_tensor_tropical_basket_cost Is w (\j. p j - (p j - C j))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_TENSOR_TROPICAL_BASKET_COST_ADD] THEN ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `Is:B->bool`;
                 `lt:B->(S)layout#(idx->complex)`; `w:B->real`;
                 `\j:B. (p:B->num) j - (p j - (C:B->num) j)`; `i:B`]
    TR_TENSOR_TROPICAL_BASKET_LE_COST) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:B->num) i - (p i - (C:B->num) i) = C i` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_LDIV_EQ]);;

let TR_TENSOR_TROPICAL_BASKET_SPLIT_BUDGET = prove
 (`!m (J:S->bool) (Is:B->bool) lt w k r.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        0 < k
        ==> ?z. z IN tr_tensor_tropical_obj /\
                tr_tensor_tropical_obj_allowed z m /\
                tr_tensor_layout_supp (FST z) SUBSET J /\
                !c. &0 <= c
                    ==> !x. x IN tr_tensor_tropical_basket_menu Is lt w
                                   (&k * c + r)
                            ==> ?y. y IN tr_tensor_tropical_set_pow
                                           (tr_tensor_tropical_basket_menu
                                              Is lt w c) k /\
                                    ?z'. z' IN tr_tensor_tropical_obj /\
                                         tr_tensor_tropical_obj_mul y z =
                                         tr_tensor_tropical_obj_mul x z'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  SUBGOAL_THEN `?C:B->num. !i. r / (w:B->real) i < &(C i)` (X_CHOOSE_TAC `C:B->num`)
  THENL [REWRITE_TAC[GSYM SKOLEM_THM; REAL_ARCH_LT]; ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_tropical_basket_pack (Is:B->bool)
                (lt:B->(S)layout#(idx->complex)) (\i. (C:B->num) i + k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_PACK_SUPP];
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  X_GEN_TAC `x:(S)layout#(idx->complex)` THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_basket_cost Is w (\i. (p:B->num) i - (C:B->num) i) <= &k * c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_TRJ_SPLIT_COST THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_basket_cost Is w
      (\i. ((p:B->num) i - (C:B->num) i) DIV k) <= c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ th)]) THEN
    ASM_SIMP_TAC[GSYM TR_TENSOR_TROPICAL_BASKET_COST_SCALE] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_COST_MONO];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_tropical_obj_pow
                (tr_tensor_tropical_basket_pack (Is:B->bool)
                   (lt:B->(S)layout#(idx->complex))
                   (\i. ((p:B->num) i - (C:B->num) i) DIV k)) k` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_IN_SET_POW; TR_TENSOR_TROPICAL_TRJ_IN_MENU;
      TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `Is:B->bool`;
                 `lt:B->(S)layout#(idx->complex)`; `w:B->real`; `p:B->num`;
                 `\i. ((p:B->num) i - (C:B->num) i) DIV k * k + (C i + k)`]
    TR_TENSOR_TROPICAL_BASKET_PACK_DVD) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PACK_ADD; TR_TENSOR_TROPICAL_BASKET_PACK_SCALE]);;

let TR_TENSOR_TROPICAL_TRJ_MUL_ONE = prove
 (`!m (J:S->bool) x.
        x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_mul x tr_tensor_tropical_traj_one = x`,
  REWRITE_TAC[tr_tensor_tropical_traj_mul; tr_tensor_tropical_traj_one] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_SET_MUL_RID; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS]);;

let TR_TENSOR_TROPICAL_TRJ_TX_DROP_KONST = prove
 (`!m (J:S->bool) y z.
        y IN tr_tensor_tropical_traj_on m J /\
        z IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed z m /\
        tr_tensor_layout_supp (FST z) SUBSET J
        ==> tr_tensor_tropical_tx m
              (tr_tensor_tropical_traj_mul y (tr_tensor_tropical_traj_konst z)) y`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_KONST; TR_TENSOR_TROPICAL_TX_KONST;
              TR_TENSOR_TROPICAL_TRJ_TX_MUL_LEFT; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS;
              TR_TENSOR_TROPICAL_TRJ_MUL_ONE]);;

let TR_TENSOR_TROPICAL_BASKET_TX_SPLIT = prove
 (`!m (J:S->bool) (Is:B->bool) lt w x y k r.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        x IN tr_tensor_tropical_traj_on m J /\
        y IN tr_tensor_tropical_traj_on m J /\ 0 < k /\
        (!n. ?c. &0 <= c /\
                 x n SUBSET tr_tensor_tropical_basket_menu Is lt w (&k * c + r) /\
                 tr_tensor_tropical_set_pow
                   (tr_tensor_tropical_basket_menu Is lt w c) k SUBSET y n)
        ==> tr_tensor_tropical_tx m x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BASKET_SPLIT_BUDGET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->complex)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split"))))) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`J:S->bool`;
    `tr_tensor_tropical_traj_mul (y:num->(S)layout#(idx->complex)->bool)
       (tr_tensor_tropical_traj_konst (z:(S)layout#(idx->complex)))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_TX_DROP_KONST; TR_TENSOR_TROPICAL_TRJ_MUL_IN;
    TR_TENSOR_TROPICAL_TRAJ_KONST] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_OF_DVD THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ; TR_TENSOR_TROPICAL_TRJ_MUL_IN;
      TR_TENSOR_TROPICAL_TRAJ_KONST];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N;
    tr_tensor_tropical_traj_konst; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL]);;

let TR_TENSOR_TROPICAL_BASKET_STABLE = prove
 (`!m (J:S->bool) (Is:B->bool) lt w.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J)
        ==> tr_tensor_tropical_stable m (tr_tensor_tropical_basket_traj Is lt w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_stable] THEN
  CONJ_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_TX_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`J:S->bool`; `Is:B->bool`;
                          `lt:B->(S)layout#(idx->complex)`; `w:B->real`;
                          `k:num`; `&k`] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN;
      TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N; TR_TENSOR_TROPICAL_TRAJ_POW_AT_N;
      TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N; TR_TENSOR_TROPICAL_BASKET_MENU_MONO;
      REAL_OF_NUM_MUL; TR_TENSOR_TROPICAL_BASKET_TRAJ_IN];
    MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_OF_LE THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N;
                TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N] THEN
    TRANS_TAC SUBSET_TRANS `tr_tensor_tropical_basket_menu (Is:B->bool)
      (lt:B->(S)layout#(idx->complex)) w (&k * &(n DIV k))` THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_MENU_POW; TR_TENSOR_TROPICAL_BASKET_MENU_MONO;
                REAL_OF_NUM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Basket prices.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_TRJ_CEIL = prove
 (`!x. &0 < x ==> ?k. 0 < k /\ x <= &k /\ &k <= x + &1`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `\k. x <= &k` num_WOP) THEN
  REWRITE_TAC[REAL_ARCH_SIMPLE] THEN
  ASM_SMT_TAC[REAL_OF_NUM_SUB]);;

let TR_TENSOR_TROPICAL_TRJ_PRICE_POW = prove
 (`!m (J:S->bool) R v x n.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup) R v /\
        x IN tr_tensor_tropical_traj_on m J
        ==> v (tr_tensor_tropical_traj_pow x n) = &n * v x`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_POW; TR_TENSOR_TROPICAL_TRAJ_POW;
              TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; tr_tensor_tropical_sup_distrib]);;

let TR_TENSOR_TROPICAL_BASKET_PRICE_LETTER_LE = prove
 (`!m (J:S->bool) (Is:B->bool) lt w v i.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        i IN Is
        ==> v (tr_tensor_tropical_ray m (lt i)) <=
            w i * v (tr_tensor_tropical_basket_traj Is lt w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  SUBGOAL_THEN `tr_tensor_tropical_basket_traj (Is:B->bool)
                  (lt:B->(S)layout#(idx->complex)) w IN
                tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_IN]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
  EXISTS_TAC `(v:(num->(S)layout#(idx->complex)->bool)->real)
                (tr_tensor_tropical_basket_traj (Is:B->bool) lt w)` THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `&l * (w:B->real) i` TR_TENSOR_TROPICAL_TRJ_CEIL) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_tx m
      (tr_tensor_tropical_traj_pow
         (tr_tensor_tropical_ray m ((lt:B->(S)layout#(idx->complex)) i)) l)
      (tr_tensor_tropical_traj_pow (tr_tensor_tropical_basket_traj Is lt w) k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_TX_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`J:S->bool`; `Is:B->bool`;
                          `lt:B->(S)layout#(idx->complex)`; `w:B->real`;
                          `k:num`; `&0`] THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_POW_IN; TR_TENSOR_TROPICAL_RAY_IN] THEN
    X_GEN_TAC `n:num` THEN EXISTS_TAC `&n` THEN
    ASM_SIMP_TAC[REAL_POS; REAL_ADD_RID; TR_TENSOR_TROPICAL_TRAJ_POW_AT_N;
      TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N; SUBSET_REFL; TR_TENSOR_TROPICAL_RAY_AT_N;
      TR_TENSOR_TROPICAL_TRJ_SET_POW_SING; TR_TENSOR_TROPICAL_OBJ_POW_IN; SING_SUBSET;
      GSYM TR_TENSOR_TROPICAL_TRJ_POW_MUL] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_POW_MEM THEN
    EXISTS_TAC `m:tr_tensor_tropical_mode` THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL] THEN
    MP_TAC(SPECL [`&n:real`; `&l * (w:B->real) i`; `&k:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&l * (v:(num->(S)layout#(idx->complex)->bool)->real)
           (tr_tensor_tropical_ray m ((lt:B->(S)layout#(idx->complex)) i)) <=
    &k * v (tr_tensor_tropical_basket_traj (Is:B->bool) lt w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_PRICE_POW; tr_tensor_tropical_is_price;
                TR_TENSOR_TROPICAL_TRJ_POW_IN; TR_TENSOR_TROPICAL_RAY_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (v:(num->(S)layout#(idx->complex)->bool)->real)
                         (tr_tensor_tropical_basket_traj (Is:B->bool) lt w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_NONNEG; TR_TENSOR_TROPICAL_TX_COMPATIBLE;
                TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; tr_tensor_tropical_sup_distrib];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&k:real`; `&l * (w:B->real) i + &1`;
                `(v:(num->(S)layout#(idx->complex)->bool)->real)
                   (tr_tensor_tropical_basket_traj (Is:B->bool) lt w)`]
    REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_BASKET_PRICE_PACK_LE = prove
 (`!m (J:S->bool) (Is:B->bool) lt w v L p.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        (!i. i IN Is ==> v (tr_tensor_tropical_ray m (lt i)) <= w i * L)
        ==> v (tr_tensor_tropical_ray m (tr_tensor_tropical_basket_pack Is lt p)) <=
            tr_tensor_tropical_basket_cost Is w p * L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  REWRITE_TAC[tr_tensor_tropical_basket_pack] THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `J:S->bool`; `Is:B->bool`;
                 `\i:B. tr_tensor_tropical_obj_pow
                          ((lt:B->(S)layout#(idx->complex)) i) (p i)`]
    TR_TENSOR_TROPICAL_RAY_PROD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW;
      TR_TENSOR_TROPICAL_TRJ_SUPP_POW];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   (TR_TENSOR_TROPICAL_TRJ_STRUCTURE `m:tr_tensor_tropical_mode` `J:S->bool` @
    [`v:(num->(S)layout#(idx->complex)->bool)->real`; `Is:B->bool`;
     `\i:B. tr_tensor_tropical_ray m
             (tr_tensor_tropical_obj_pow ((lt:B->(S)layout#(idx->complex)) i)
                (p i))`])
   TR_TENSOR_TROPICAL_IS_PRICE_PROD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; tr_tensor_tropical_sup_distrib;
      TR_TENSOR_TROPICAL_RAY_IN; TR_TENSOR_TROPICAL_TRJ_SUPP_POW];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[tr_tensor_tropical_basket_cost; SUM_RMUL; SUM_LE; TR_TENSOR_TROPICAL_RAY_POW;
    TR_TENSOR_TROPICAL_TRJ_PRICE_POW; TR_TENSOR_TROPICAL_RAY_IN; REAL_LE_LMUL; REAL_POS]);;

let TR_TENSOR_TROPICAL_BASKET_ROUNDED_PACK = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w n c x.
        tr_tensor_tropical_basket m Is lt w /\ 0 < n /\
        x IN tr_tensor_tropical_basket_menu Is lt w (c * &n)
        ==> ?q. tr_tensor_tropical_basket_cost Is w q <=
                c + tr_tensor_tropical_basket_cost Is w (\i. 1) /\
                ?z. z IN tr_tensor_tropical_obj /\
                    tr_tensor_tropical_obj_pow
                      (tr_tensor_tropical_basket_pack Is lt q) n =
                    tr_tensor_tropical_obj_mul x z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRJ_IN_MENU] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:B->num` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS) THEN
  EXISTS_TAC `\i:B. (p:B->num) i DIV n + 1` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_BASKET_COST_ADD; REAL_LE_RADD] THEN
    SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_RMUL_EQ th)]) THEN
    ASM_SIMP_TAC[GSYM TR_TENSOR_TROPICAL_BASKET_COST_SCALE] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_COST_MONO];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PACK_SCALE; TR_TENSOR_TROPICAL_BASKET_PACK_DVD]);;

let TR_TENSOR_TROPICAL_TRJ_JOIN = prove
 (`!m (J:S->bool) R v (X:Q->num->(S)layout#(idx->complex)->bool) s B.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup) R v /\
        FINITE s /\ ~(s = {}) /\
        (!q. q IN s ==> X q IN tr_tensor_tropical_traj_on m J /\ v (X q) <= B)
        ==> (\n. UNIONS (IMAGE (\q. X q n) s)) IN tr_tensor_tropical_traj_on m J /\
            v (\n. UNIONS (IMAGE (\q. X q n) s)) <= B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_tropical_is_price]) THEN
  SPEC_TAC(`s:Q->bool`,`s:Q->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`q:Q`; `t:Q->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:Q->bool = {}` THENL
   [ASM_REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. UNIONS (IMAGE (\q. (X:Q->num->(S)layout#(idx->complex)->bool) q n)
                       (q INSERT t))) =
    tr_tensor_tropical_traj_sup (X q) (\n. UNIONS (IMAGE (\q. X q n) t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_tropical_traj_sup; IMAGE_CLAUSES; UNIONS_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRJ_SUP_IN; REAL_MAX_LE]);;

let TR_TENSOR_TROPICAL_TRJ_RESTRICT = prove
 (`!m (Is:B->bool) (lt:B->(S)layout#(idx->complex)) w q.
        tr_tensor_tropical_basket m Is lt w
        ==> tr_tensor_tropical_basket_pack Is lt (\i. if i IN Is then q i else 0) =
            tr_tensor_tropical_basket_pack Is lt q /\
            tr_tensor_tropical_basket_cost Is w (\i. if i IN Is then q i else 0) =
            tr_tensor_tropical_basket_cost Is w q`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_BASKET_FACTS; tr_tensor_tropical_basket_pack;
    TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_TROPICAL_OBJ_POW_IN;
    tr_tensor_tropical_basket_cost; SUM_EQ]);;

let TR_TENSOR_TROPICAL_TRJ_BASKET_TO_RAYS = prove
 (`!m (J:S->bool) (Is:B->bool) lt w k.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        (\n. UNIONS (IMAGE (\q. tr_tensor_tropical_ray m
                                  (tr_tensor_tropical_basket_pack Is lt q) n)
                    {q | (!i. ~(i IN Is) ==> q i = 0) /\
                         tr_tensor_tropical_basket_cost Is w q <=
                         &k + tr_tensor_tropical_basket_cost Is w (\i. 1)}))
          IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_tx m
              (tr_tensor_tropical_traj_pow (tr_tensor_tropical_basket_traj Is lt w) k)
              (\n. UNIONS (IMAGE (\q. tr_tensor_tropical_ray m
                                        (tr_tensor_tropical_basket_pack Is lt q) n)
                          {q | (!i. ~(i IN Is) ==> q i = 0) /\
                               tr_tensor_tropical_basket_cost Is w q <=
                               &k + tr_tensor_tropical_basket_cost Is w (\i. 1)}))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_OF_DVD THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ THEN EXISTS_TAC `J:S->bool` THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_POW_IN; TR_TENSOR_TROPICAL_BASKET_TRAJ_IN];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ];
    ALL_TAC] THEN
  EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N] THEN
  X_GEN_TAC `a:(S)layout#(idx->complex)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `Is:B->bool`;
                 `lt:B->(S)layout#(idx->complex)`; `w:B->real`; `n:num`; `&k`;
                 `a:(S)layout#(idx->complex)`] TR_TENSOR_TROPICAL_BASKET_ROUNDED_PACK) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_MENU_POW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `z:(S)layout#(idx->complex)` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `tr_tensor_tropical_obj_pow
                (tr_tensor_tropical_basket_pack (Is:B->bool)
                   (lt:B->(S)layout#(idx->complex)) q) n` THEN
  CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `z:(S)layout#(idx->complex)` THEN
    ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[IN_UNIONS; IN_IMAGE] THEN
  EXISTS_TAC `tr_tensor_tropical_ray m
                (tr_tensor_tropical_basket_pack (Is:B->bool)
                   (lt:B->(S)layout#(idx->complex))
                   (\i. if i IN Is then q i else 0)) n` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAY_AT_N;
    TR_TENSOR_TROPICAL_BASKET_PACK_ALLOWED; TR_TENSOR_TROPICAL_TRJ_RESTRICT]);;

let TR_TENSOR_TROPICAL_BASKET_PRICE_LE = prove
 (`!m (J:S->bool) (Is:B->bool) lt w v L.
        tr_tensor_tropical_basket m Is lt w /\
        (!i. i IN Is ==> tr_tensor_layout_supp (FST (lt i)) SUBSET J) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        &0 <= L /\
        (!i. i IN Is ==> v (tr_tensor_tropical_ray m (lt i)) <= w i * L)
        ==> v (tr_tensor_tropical_basket_traj Is lt w) <= L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_basket_traj (Is:B->bool)
                  (lt:B->(S)layout#(idx->complex)) w IN
                tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= tr_tensor_tropical_basket_cost (Is:B->bool) w (\i. 1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_COST_MONO; TR_TENSOR_TROPICAL_BASKET_COST_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
  EXISTS_TAC `tr_tensor_tropical_basket_cost (Is:B->bool) w (\i. 1) * L` THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:tr_tensor_tropical_mode`; `J:S->bool`;
    `(tr_tensor_tropical_tx m):(num->(S)layout#(idx->complex)->bool)->
       (num->(S)layout#(idx->complex)->bool)->bool`;
    `v:(num->(S)layout#(idx->complex)->bool)->real`;
    `\q:B->num. tr_tensor_tropical_ray m
                  (tr_tensor_tropical_basket_pack Is
                     (lt:B->(S)layout#(idx->complex)) q)`;
    `{q:B->num | (!i. ~(i IN Is) ==> q i = 0) /\
                 tr_tensor_tropical_basket_cost Is w q <=
                 &k + tr_tensor_tropical_basket_cost Is w (\i. 1)}`;
    `(&k + tr_tensor_tropical_basket_cost (Is:B->bool) w (\i. 1)) * L`]
   TR_TENSOR_TROPICAL_TRJ_JOIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_FINITE_COST THEN ASM_MESON_TAC[];
      ASM_SMT_TAC[MEMBER_NOT_EMPTY; TR_TENSOR_TROPICAL_BASKET_COST_ZERO];
      X_GEN_TAC `q:B->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAY_IN; TR_TENSOR_TROPICAL_TRJ_PACK_SUPP]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `tr_tensor_tropical_basket_cost (Is:B->bool) w q * L` THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PRICE_PACK_LE; REAL_LE_RMUL]];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_TRJ_BASKET_TO_RAYS) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_PRICE_POW; tr_tensor_tropical_is_price;
    TR_TENSOR_TROPICAL_TRJ_POW_IN]);;

(* ------------------------------------------------------------------------- *)
(* Rays are stable.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_STABLE_RAY = prove
 (`!m (J:S->bool) a.
        FINITE J /\ ~(J = {}) /\
        a IN tr_tensor_tropical_obj /\ tr_tensor_tropical_obj_allowed a m /\
        tr_tensor_layout_supp (FST a) SUBSET J
        ==> tr_tensor_tropical_stable m (tr_tensor_tropical_ray m a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_stable] THEN
  SUBGOAL_THEN `tr_tensor_tropical_ray m (a:(S)layout#(idx->complex)) IN
                tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAY_IN]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_OF_DVD THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ THEN EXISTS_TAC `J:S->bool` THEN
      ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
      ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ];
      ALL_TAC] THEN
    EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N;
      TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_RAY_AT_N;
      TR_TENSOR_TROPICAL_TRJ_SET_POW_SING; TR_TENSOR_TROPICAL_OBJ_POW_IN;
        TR_TENSOR_TROPICAL_TRJ_POW_MUL; TR_TENSOR_TROPICAL_TRJ_POW_ADD]] THEN
  ABBREV_TAC `y = tr_tensor_tropical_traj_sample k
                    (tr_tensor_tropical_traj_pow
                       (tr_tensor_tropical_ray m (a:(S)layout#(idx->complex))) k)` THEN
  SUBGOAL_THEN `(y:num->(S)layout#(idx->complex)->bool) IN
                tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SAMPLE_IN; TR_TENSOR_TROPICAL_TRJ_POW_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_traj_mul (y:num->(S)layout#(idx->complex)->bool)
      (tr_tensor_tropical_traj_konst (tr_tensor_tropical_obj_pow a k)) IN
    tr_tensor_tropical_traj_on m J` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_MUL_IN; TR_TENSOR_TROPICAL_TRAJ_KONST;
                TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW;
                TR_TENSOR_TROPICAL_TRJ_SUPP_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`J:S->bool`;
    `tr_tensor_tropical_traj_mul (y:num->(S)layout#(idx->complex)->bool)
       (tr_tensor_tropical_traj_konst (tr_tensor_tropical_obj_pow a k))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_TX_DROP_KONST; TR_TENSOR_TROPICAL_OBJ_POW_IN;
                TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW; TR_TENSOR_TROPICAL_TRJ_SUPP_POW]] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_OF_DVD THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ];
    ASM_MESON_TAC[TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_TRAJ];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  EXPAND_TAC "y" THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N; TR_TENSOR_TROPICAL_TRAJ_SAMPLE_AT_N;
               TR_TENSOR_TROPICAL_TRAJ_POW_AT_N; TR_TENSOR_TROPICAL_RAY_AT_N;
               TR_TENSOR_TROPICAL_TRJ_SET_POW_SING; TR_TENSOR_TROPICAL_OBJ_POW_IN;
               tr_tensor_tropical_traj_konst; TR_TENSOR_TROPICAL_TRJ_SET_MUL_SING;
               IN_SING] THEN
  X_GEN_TAC `b:(S)layout#(idx->complex)` THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `tr_tensor_tropical_obj_mul
                (tr_tensor_tropical_obj_pow
                   (tr_tensor_tropical_obj_pow (a:(S)layout#(idx->complex))
                      (n DIV k)) k)
                (tr_tensor_tropical_obj_pow a k)` THEN
  REWRITE_TAC[] THEN
  EXISTS_TAC `tr_tensor_tropical_obj_pow (a:(S)layout#(idx->complex))
                ((n DIV k * k + k) - n)` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_POW_IN; TR_TENSOR_TROPICAL_TRJ_POW_MUL;
              TR_TENSOR_TROPICAL_TRJ_POW_ADD]);;
