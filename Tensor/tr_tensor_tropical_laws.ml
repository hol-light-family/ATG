(* ========================================================================= *)
(* Wire laws for tropical tensor prices. A price evaluates on a wire of      *)
(* given endpoints proportionally to the log dimension                       *)
(* (tr_tensor_tropical_dist_of); in strict mode a price induces a log price  *)
(* (TR_TENSOR_TROPICAL_LOG_PRICE: ordinary sums cost the sharing of the      *)
(* index along a star of wires, by word types and baskets); in either mode   *)
(* the wire distances form a family of wire metrics for the metric geometry  *)
(* interface (TR_TENSOR_TROPICAL_WIRE_FAMILY, with the constraint            *)
(* TR_TENSOR_TROPICAL_PIN for Kirszbraun), and the value of a price is       *)
(* bounded by Lipschitz multiples of supplies and TP bounds in the plane     *)
(* (TR_TENSOR_TROPICAL_IS_PRICE_VAL_SUPPLY, _IS_PRICE_VAL_TP).               *)
(*                                                                           *)
(*   tr_tensor_tropical_dist_of m v      the wire distances of v: its value  *)
(*                                       on the ray of the wire from a to b  *)
(*                                       with the alphabet ixnums 2          *)
(*   tr_tensor_tropical_summands L TT    the letters of the basket of the    *)
(*                                       summands: the objects (L,TT i)      *)
(*   tr_tensor_tropical_charge m J v     the sum of the wire distances from  *)
(*                                       a chosen site of J to the sites     *)
(*                                       of J                                *)
(*   tr_tensor_tropical_val_of w L TT    the value of w on the strict ray of *)
(*                                       the object (L,TT); 0 if TT vanishes *)
(*                                       on the format                       *)
(*   tr_tensor_tropical_wire_family m    the family of the wire distances of *)
(*                                       the prices on a site set            *)
(*   tr_tensor_tropical_pin m J v        the constraint: the distance comes  *)
(*                                       from a price that pulls back to v   *)
(*   tr_tensor_tropical_raw_wires W      the product of the edges of the     *)
(*                                       wires of W                          *)
(*   tr_tensor_tropical_endpoints W      the sources and destinations of the *)
(*                                       wires of W                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_tropical_trajectory.ml,         *)
(* Tensor/tr_tensor_tropical_object.ml,                                      *)
(* Tensor/tr_tensor_wire_geometry_log_price.ml and                           *)
(* Tensor/tr_tensor_wire_geometry_defs.ml).                                  *)
(* - Sites: a finite nonempty site set J:S->bool; trajectories are those     *)
(*   supported in J (tr_tensor_tropical_traj_on m J); that v is a price is   *)
(*   tr_tensor_tropical_is_price (tr_tensor_tropical_traj_on m J,            *)
(*   tr_tensor_tropical_traj_one, tr_tensor_tropical_traj_mul,               *)
(*   tr_tensor_tropical_traj_sup) (tr_tensor_tropical_tx m) v. Statements    *)
(*   about edges, stars and layouts ask their sites in J. The chosen site of *)
(*   tr_tensor_tropical_charge is @a. a IN J.                                *)
(* - Objects: the object of a layout L with a tensor TT is                   *)
(*   tr_tensor_tropical_raw_obj (L,TT); that TT is not zero is nonvanishing  *)
(*   at a point of the format. Edges, stars (a product over the sites of J)  *)
(*   and rays are tr_tensor_tropical_raw_edge a b X,                         *)
(*   tr_tensor_tropical_raw_star J a X and tr_tensor_tropical_ray m; the     *)
(*   alphabet of a wire is ixnums 2; the image of a raw r under a map f of   *)
(*   sites is tr_tensor_tropical_raw_map f r.                                *)
(* - Distances are d:S->S->real; the pullback of d along f is                *)
(*   tr_tensor_wire_geometry_distance_pull d f; betweenness, the wire laws,  *)
(*   families and constraints are tr_tensor_wire_geometry_between,           *)
(*   tr_tensor_wire_geometry_wire_laws, tr_tensor_wire_geometry_family and   *)
(*   tr_tensor_wire_geometry_constraint of                                   *)
(*   Tensor/tr_tensor_wire_geometry_defs.ml (site sets of one site type; a   *)
(*   new site is a site z outside the site set). The price geometry and the  *)
(*   metric results are no hypotheses: the proofs of                         *)
(*   TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS and                               *)
(*   TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_PLANE cite the theorems that state   *)
(*   them, TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP              *)
(*   (Tensor/tr_tensor_wire_geometry_crossing.ml) and                        *)
(*   TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP                    *)
(*   (Tensor/tr_tensor_wire_geometry_kirsz.ml).                              *)
(* - The basket of the summands (weights 1) is the basket data               *)
(*   (Is, tr_tensor_tropical_summands L TT, \i. &1); the star alphabet of    *)
(*   ordinary sums is the summand set Is (a set of idx).                     *)
(* - The log price of a strict price w is the theorem                        *)
(*   TR_TENSOR_TROPICAL_LOG_PRICE on the data tr_tensor_tropical_val_of w,   *)
(*   tr_tensor_tropical_dist_of and tr_tensor_tropical_charge of w.          *)
(* - TR_TENSOR_TROPICAL_CLOSED_DIST_OF: the closedness of the set of the v   *)
(*   with P v is closedness in the product topology on                       *)
(*   tr_tensor_tropical_traj_on m J of the EXTENSIONAL functions satisfying  *)
(*   P; the conclusion is the sequential closedness of the distances on J    *)
(*   (the form of the closedness condition of                                *)
(*   tr_tensor_wire_geometry_family).                                        *)
(* - TR_TENSOR_TROPICAL_FINITE_SITES (a finite site set with an injection q  *)
(*   into the plane and a retraction r) is stated for any infinite site type *)
(*   I.                                                                      *)
(* - TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_PLANE, _IS_PRICE_VAL_SUPPLY,         *)
(*   _IS_PRICE_VAL_TP: the extended price lives on sites of a second type    *)
(*   (the plane real^2 in the last two, with the points of p and the         *)
(*   endpoints of the wires as sites); injectivity of p is injectivity on J; *)
(*   supplies and TP bounds are tr_tensor_supply dist and tr_tensor_tp dist. *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_tropical_trajectory.ml";;
needs "Tensor/tr_tensor_wire_geometry_log_price.ml";;
needs "Tensor/tr_tensor_price_sums.ml";;
needs "Tensor/tr_tensor_wire_geometry_crossing.ml";;
needs "Tensor/tr_tensor_wire_geometry_kirsz.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Wire prices.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_dist_of = new_definition
 `tr_tensor_tropical_dist_of m (v:(num->(S)layout#(idx->complex)->bool)->real) =
    \a b. v (tr_tensor_tropical_ray m
               (tr_tensor_tropical_raw_obj
                  (tr_tensor_tropical_raw_edge a b (ixnums 2))))`;;

let TR_TENSOR_TROPICAL_LAWS_IXNUMS2 = prove
 (`FINITE (ixnums 2) /\ ~(ixnums 2 = {})`,
  ACCEPT_TAC TR_TENSOR_FLAT_UPG_IXNUMS2);;

let TR_TENSOR_TROPICAL_DIST_OF_PULL = prove
 (`!m (v:(num->(S)layout#(idx->complex)->bool)->real) (f:S'->S).
        tr_tensor_tropical_dist_of m (\x. v (tr_tensor_tropical_traj_map f x)) =
        tr_tensor_wire_geometry_distance_pull (tr_tensor_tropical_dist_of m v) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_dist_of; tr_tensor_wire_geometry_distance_pull;
              FUN_EQ_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_MAP_RAY; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
              TR_TENSOR_TROPICAL_RAW_EDGE_RAW; TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED;
              TR_TENSOR_TROPICAL_LAWS_IXNUMS2; TR_TENSOR_TROPICAL_RAW_MAP_OBJ;
              TR_TENSOR_TROPICAL_RAW_MAP_EDGE]);;

let TR_TENSOR_TROPICAL_BITS_FIN_TWO = prove
 (`tr_tensor_bits (ixnums 2) = &1`,
  ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2);;

let TR_TENSOR_TROPICAL_BITS_LE_BITS = prove
 (`!(X:A->bool) (Y:B->bool).
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {})
        ==> (tr_tensor_bits X <= tr_tensor_bits Y <=> CARD X <= CARD Y)`,
  ASM_SIMP_TAC[TR_TENSOR_BITS_LE_IFF; TR_TENSOR_RPOW_BITS; REAL_OF_NUM_LE]);;

let TR_TENSOR_TROPICAL_LAWS_WIRE_LOCAL = prove
 (`!(a:S) b X Y (e:idx->idx).
        FINITE X /\ FINITE Y /\ IMAGE e X SUBSET Y
        ==> tr_tensor_layout_local (tr_tensor_layout_wire a b X)
              (tr_tensor_layout_wire a b Y)
              (\p. ixpair (e (ixfst p)) (e (ixsnd p)))`,
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_IN; TR_TENSOR_LAYOUT_REL_WIRE;
    TR_BASIC_IXPROD_FST_SND; FUN_IN_IMAGE]);;

let TR_TENSOR_TROPICAL_TX_EDGE_MONO = prove
 (`!m (a:S) b X Y.
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        tr_tensor_bits X <= tr_tensor_bits Y
        ==> tr_tensor_tropical_tx m
              (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)))
              (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b Y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:idx->bool`; `Y:idx->bool`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BITS_LE_BITS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_RAY_RES THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_EDGE_RAW; TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED;
    tr_tensor_tropical_raw_edge] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\p. tr_tensor_wire complex_ring
                    (ixpair ((e:idx->idx) (ixfst p)) (e (ixsnd p)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL; COMPLEX_RING_CLAUSES; IN_UNIV;
      TR_TENSOR_TROPICAL_LAWS_WIRE_LOCAL];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_TENSOR_TENSORS_COMPLEX] THEN
    ASM_MESON_TAC[]]);;

let TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE = prove
 (`!(a:S) b X. FINITE X
               ==> tr_tensor_layout_supp (tr_tensor_layout_wire a b X) SUBSET {a,b}`,
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let TR_TENSOR_TROPICAL_LAWS_RAY_IN = prove
 (`!m (J:S->bool) r.
        tr_tensor_layout_supp (FST r) SUBSET J
        ==> tr_tensor_tropical_ray m (tr_tensor_tropical_raw_obj r) IN
            tr_tensor_tropical_traj_on m J`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAY_IN; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ]);;

let TR_TENSOR_TROPICAL_LAWS_EDGE_IN = prove
 (`!m (J:S->bool) a b X.
        a IN J /\ b IN J /\ FINITE X
        ==> tr_tensor_tropical_ray m
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)) IN
            tr_tensor_tropical_traj_on m J`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_RAY_IN; tr_tensor_tropical_raw_edge;
    TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE]);;

let TR_TENSOR_TROPICAL_LAWS_PRICE_POW = prove
 (`!m (J:S->bool) v x n.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        x IN tr_tensor_tropical_traj_on m J
        ==> v (tr_tensor_tropical_traj_pow x n) = &n * v x`,
  MESON_TAC[TR_TENSOR_TROPICAL_TRJ_PRICE_POW]);;

let TR_TENSOR_TROPICAL_LAWS_IXPOW = prove
 (`!X n. FINITE X /\ ~(X = {})
         ==> FINITE (ixpow X n) /\ ~(ixpow X n = {}) /\
             tr_tensor_bits (ixpow X n) = &n * tr_tensor_bits X`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; ixpow; TR_BASIC_IXPI_EQ_EMPTY; TR_TENSOR_BITS_FUN_LEMMA;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_TROPICAL_LAWS_V_EDGE_POW = prove
 (`!m (J:S->bool) v a b X n.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ b IN J /\ FINITE X /\ ~(X = {})
        ==> &n * v (tr_tensor_tropical_ray m
                      (tr_tensor_tropical_raw_obj
                         (tr_tensor_tropical_raw_edge a b X))) =
            v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_edge a b (ixpow X n))))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_EDGE_POW; TR_TENSOR_TROPICAL_RAY_POW;
    TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
    TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED; TR_TENSOR_TROPICAL_LAWS_PRICE_POW;
    TR_TENSOR_TROPICAL_LAWS_EDGE_IN]);;

let TR_TENSOR_TROPICAL_IS_PRICE_EDGE_COMPARE = prove
 (`!m (J:S->bool) v a b X Y n k.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ b IN J /\
        FINITE X /\ ~(X = {}) /\ FINITE Y /\ ~(Y = {}) /\
        &n * tr_tensor_bits X <= &k * tr_tensor_bits Y
        ==> &n * v (tr_tensor_tropical_ray m
                      (tr_tensor_tropical_raw_obj
                         (tr_tensor_tropical_raw_edge a b X))) <=
            &k * v (tr_tensor_tropical_ray m
                      (tr_tensor_tropical_raw_obj
                         (tr_tensor_tropical_raw_edge a b Y)))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_V_EDGE_POW; tr_tensor_tropical_is_price;
              TR_TENSOR_TROPICAL_LAWS_IXPOW; TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
              TR_TENSOR_TROPICAL_TX_EDGE_MONO]);;

let TR_TENSOR_TROPICAL_LAWS_STRUCTURE = prove
 (`!m (J:S->bool).
        tr_tensor_tropical_structure
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)`,
  SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_SUP_DISTRIB; TR_TENSOR_TROPICAL_DISTRIB]);;

let TR_TENSOR_TROPICAL_LAWS_NONNEG = prove
 (`!m (J:S->bool) v x.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        x IN tr_tensor_tropical_traj_on m J
        ==> &0 <= v x`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_NONNEG; TR_TENSOR_TROPICAL_LAWS_STRUCTURE;
    TR_TENSOR_TROPICAL_TX_COMPATIBLE]);;

let TR_TENSOR_TROPICAL_LAWS_FLOOR = prove
 (`!x. &0 <= x ==> ?k. &k <= x /\ x < &k + &1`,
  ASM_SMT_TAC[FLOOR_POS; FLOOR]);;

let TR_TENSOR_TROPICAL_IS_PRICE_EDGE = prove
 (`!m (J:S->bool) v a b X.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ b IN J /\ FINITE X /\ ~(X = {})
        ==> v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X))) =
            tr_tensor_tropical_dist_of m v a b * tr_tensor_bits X`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= tr_tensor_tropical_dist_of m v (a:S) b` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_tropical_dist_of] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_NONNEG; TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
      TR_TENSOR_TROPICAL_LAWS_IXNUMS2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `v (tr_tensor_tropical_ray m
         (tr_tensor_tropical_raw_obj
            (tr_tensor_tropical_raw_edge (a:S) b (ixnums 2)))) =
    tr_tensor_tropical_dist_of m v a b`
  ASSUME_TAC THENL [REWRITE_TAC[tr_tensor_tropical_dist_of]; ALL_TAC] THEN
  ABBREV_TAC `D = tr_tensor_tropical_dist_of m v (a:S) b` THEN
  ABBREV_TAC `V = v (tr_tensor_tropical_ray m
                       (tr_tensor_tropical_raw_obj
                          (tr_tensor_tropical_raw_edge (a:S) b X))):real` THEN
  MP_TAC(ISPEC `X:idx->bool` TR_TENSOR_BITS_NONNEG) THEN
  ABBREV_TAC `B = tr_tensor_bits (X:idx->bool)` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN EXISTS_TAC `D:real` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&n * B` TR_TENSOR_TROPICAL_LAWS_FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `J:S->bool`;
                   `v:(num->(S)layout#(idx->complex)->bool)->real`;
                   `a:S`; `b:S`; `X:idx->bool`; `ixnums 2`; `n:num`; `k + 1`]
      TR_TENSOR_TROPICAL_IS_PRICE_EDGE_COMPARE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_IXNUMS2; TR_TENSOR_TROPICAL_BITS_FIN_TWO;
                    REAL_MUL_RID; GSYM REAL_OF_NUM_ADD] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + D <= y + D`) THEN
    ONCE_REWRITE_TAC[REAL_ARITH `&n * D * B = (&n * B) * D`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `J:S->bool`;
                   `v:(num->(S)layout#(idx->complex)->bool)->real`;
                   `a:S`; `b:S`; `ixnums 2`; `X:idx->bool`; `k:num`; `n:num`]
      TR_TENSOR_TROPICAL_IS_PRICE_EDGE_COMPARE) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_IXNUMS2; TR_TENSOR_TROPICAL_BITS_FIN_TWO;
                    REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y + D ==> y <= z ==> x <= z + D`) THEN
    TRANS_TAC REAL_LE_TRANS `(&k + &1) * D` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `&n * D * B = (&n * B) * D`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REAL_ARITH_TAC]]);;

let TR_TENSOR_TROPICAL_LAWS_V_PRODUCT = prove
 (`!m (J:S->bool) v (s:B->bool) f.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        FINITE s /\
        (!i. i IN s
             ==> f i IN tr_tensor_tropical_obj /\
                 tr_tensor_tropical_obj_allowed (f i) m /\
                 tr_tensor_layout_supp (FST (f i)) SUBSET J)
        ==> v (tr_tensor_tropical_ray m (tr_tensor_tropical_obj_product s f)) =
            sum s (\i. v (tr_tensor_tropical_ray m (f i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_RAY_PROD) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_PROD; TR_TENSOR_TROPICAL_LAWS_STRUCTURE;
              TR_TENSOR_TROPICAL_RAY_IN]);;

let TR_TENSOR_TROPICAL_LAWS_EDGE_FACTS = prove
 (`!m (J:S->bool) a b X.
        a IN J /\ b IN J /\ FINITE X /\ ~(X = {})
        ==> tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X) IN
              tr_tensor_tropical_obj /\
            tr_tensor_tropical_obj_allowed
              (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)) m /\
            tr_tensor_layout_supp
              (FST (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_edge a b X)))
            SUBSET J`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
    TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ;
    tr_tensor_tropical_raw_edge; TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE]);;

let TR_TENSOR_TROPICAL_IS_PRICE_STAR_PRICE = prove
 (`!m (J:S->bool) v a X.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ FINITE X /\ ~(X = {})
        ==> v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J a X))) =
            sum J (\b. tr_tensor_tropical_dist_of m v a b) * tr_tensor_bits X`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_STAR_OBJ] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_TROPICAL_LAWS_V_PRODUCT o
    lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_EDGE_FACTS; SUM_RMUL; SUM_EQ;
              TR_TENSOR_TROPICAL_IS_PRICE_EDGE]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary sums.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_CARD_SMALL_OF_RATE = prove
 (`!d n (X:A->bool).
        0 < d /\ 2 * d <= n /\ FINITE X /\
        &(CARD X) <= &2 rpow (inv(&2 * &d) * &n)
        ==> CARD X <= 2 EXP (n DIV d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `q = n DIV d` THEN ABBREV_TAC `r = n MOD d` THEN
  SUBGOAL_THEN `(n:num) <= 2 * (q * d)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW; GSYM RPOW_POW] THEN
  TRANS_TAC REAL_LE_TRANS `&2 rpow (inv(&2 * &d) * &n)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_LT_MUL;
    REAL_OF_NUM_LT; ARITH] THEN
  UNDISCH_TAC `(n:num) <= 2 * (q * d)` THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_REALIZES_SUM_MUX = prove
 (`!(J:S->bool) a (L:(S)layout) (Is:idx->bool) U P i.
        FINITE J /\ a IN J /\ tr_tensor_layout_supp L SUBSET J /\
        FINITE Is /\ i IN Is /\
        (!j. j IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(U j x = Cx(&0))) /\
        (!j. j IN Is /\ P j
             ==> tr_tensor_tropical_raw_obj (L,U i) =
                 tr_tensor_tropical_raw_obj (L,U j))
        ==> tr_tensor_tropical_realizes
              (tr_tensor_tropical_raw_prod (L,U i)
                 (tr_tensor_tropical_raw_star J a Is))
              L 0 (\x. vsum Is (\j. if P j then U j x else Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. ?e. j IN Is
            ==> BIJ e (tr_tensor_layout_fmt (L:(S)layout)) (tr_tensor_layout_fmt L) /\
                tr_tensor_layout_local L L e /\
                ((P:idx->bool) j
                 ==> !x. x IN tr_tensor_layout_fmt L
                         ==> (U:idx->idx->complex) i x = U j (e x))`
  MP_TAC THENL
   [X_GEN_TAC `j:idx` THEN ASM_CASES_TAC `(P:idx->bool) j` THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; tr_tensor_tropical_raw_iso];
      EXISTS_TAC `\x:idx. x` THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; BIJ; INJ; SURJ]];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `e:idx->idx->idx`)] THEN
  MP_TAC(ISPECL [`(L:(S)layout,(U:idx->idx->complex) i)`; `L:(S)layout`;
                 `J:S->bool`; `a:S`; `Is:idx->bool`; `e:idx->idx->idx`;
                 `\j:idx. if (P:idx->bool) j then Cx(&1) else Cx(&0)`; `0`]
    TR_TENSOR_TROPICAL_REALIZES_MUX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_ZERO; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    TR_TENSOR_TROPICAL_REALIZES_CONGR)) THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COND_ID] THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  UNDISCH_TAC `BIJ ((e:idx->idx->idx) j) (tr_tensor_layout_fmt (L:(S)layout))
                 (tr_tensor_layout_fmt L)` THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:idx` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS `vsum (tr_tensor_layout_fmt (L:(S)layout)) (\u. if u = u0 then
    (U:idx->idx->complex) i u0 else vec 0)` THEN
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_VEC_0; VSUM_DELTA]);;

let tr_tensor_tropical_summands = new_definition
 `tr_tensor_tropical_summands (L:(S)layout) (TT:B->idx->complex) =
    \i. tr_tensor_tropical_raw_obj (L,TT i)`;;

let TR_TENSOR_TROPICAL_SUMMANDS = prove
 (`!(L:(S)layout) (Is:B->bool) TT.
        FINITE Is /\
        (!i. i IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0)))
        ==> tr_tensor_tropical_basket tr_tensor_tropical_mode_strict Is
              (tr_tensor_tropical_summands L TT) (\i. &1)`,
  ASM_SMT_TAC[tr_tensor_tropical_basket; tr_tensor_tropical_summands;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    tr_tensor_tropical_raw]);;

let TR_TENSOR_TROPICAL_LAWS_WORD_OBJ_EQ = prove
 (`!(L:(S)layout) (TT:B->idx->complex) n f g.
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> tr_tensor_tropical_raw_obj
              (tr_tensor_layout_pow L n,
               tr_tensor_tpi complex_ring {j | j < n} (\j. TT (f j))) =
            tr_tensor_tropical_raw_obj
              (tr_tensor_layout_pow L n,
               tr_tensor_tpi complex_ring {j | j < n} (\j. TT (g j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`e:num->num`; `{j:num | j < n}`; `{j:num | j < n}`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  UNDISCH_TAC `BIJ (e:num->num) {j | j < n} {j | j < n}` THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':num->num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; tr_tensor_tropical_raw_iso] THEN
  EXISTS_TAC `\x. ixfun {i:num | i < n} (\k. ixapp {i | i < n} x ((e':num->num) k))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW; BIJ; INJ; SURJ; TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPEC `{i:num | i < n}` TR_BASIC_IXPI_EXT) THEN
      MAP_EVERY EXISTS_TAC [`\i:num. tr_tensor_layout_fmt (L:(S)layout)`;
                            `\i:num. tr_tensor_layout_fmt (L:(S)layout)`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ixpow]) THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(e:num->num) j`) THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
      X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
      EXISTS_TAC `ixfun {i:num | i < n} (\j. ixapp {i | i < n} y ((e:num->num) j))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW; TR_TENSOR_PRICE_POWER_IXPOW_APP];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `ixfun {i:num | i < n} (ixapp {i | i < n} y)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
          TR_TENSOR_PRICE_POWER_IXAPP_IXFUN];
        ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; ixpow; FINITE_NUMSEG_LT]]];
    MATCH_MP_TAC TR_TENSOR_PRICE_POWER_LOCAL_REINDEX THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS `cproduct {j:num | j < n} (\k. (TT:B->idx->complex) ((g:num->B) k) (ixapp {j
      | j < n} x ((e':num->num) k)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC CPRODUCT_EQ THEN
      SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]] THEN
    SUBGOAL_THEN `IMAGE (e:num->num) {j | j < n} = {j | j < n}` MP_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th])] THEN
    ASM_SMT_TAC[CPRODUCT_IMAGE; CPRODUCT_EQ; o_THM]]);;

let TR_TENSOR_TROPICAL_LAWS_VSUM_DELTA = prove
 (`!s (a:A) (b:complex).
        vsum s (\x. if a = x then b else Cx(&0)) = if a IN s then b else Cx(&0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:A. if a = x then b else Cx(&0)) = (\x. if x = a then b else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN MESON_TAC[];
    REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0]]);;

let TR_TENSOR_TROPICAL_LAWS_WORD_TYPE_IN = prove
 (`!n (Is:B->bool) f.
        (!j. j < n ==> f j IN Is)
        ==> tr_tensor_word_type n f IN
            {c | !i. if i IN Is then c i <= n else c i = 0}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[TR_TENSOR_WORD_TYPE_LE; tr_tensor_word_type] THEN
  SUBGOAL_THEN `{j | j < n /\ (f:num->B) j = i} = {}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[CARD_CLAUSES]]);;

let TR_TENSOR_TROPICAL_LAWS_WORD_RAW = prove
 (`!(L:(S)layout) (Is:idx->bool) TT n g.
        (!i. i IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0))) /\
        g IN ixpow Is n
        ==> tr_tensor_tropical_raw
              (tr_tensor_tropical_raw_pi {j:num | j < n}
                 (\j. L,TT (ixapp {j:num | j < n} g j)))`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_PI_RAW; FINITE_NUMSEG_LT; IN_ELIM_THM; tr_tensor_tropical_raw;
    TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

let TR_TENSOR_TROPICAL_LAWS_ORD_SIM = prove
 (`!(J:S->bool) (L:(S)layout) (Is:idx->bool) TT a n h q.
        FINITE J /\ a IN J /\ tr_tensor_layout_supp L SUBSET J /\
        FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0))) /\
        CARD {c:idx->num | !i. if i IN Is then c i <= n else c i = 0} <= 2 EXP h
        ==> tr_tensor_tropical_sim tr_tensor_tropical_mode_strict
              (tr_tensor_tropical_set_mul
                 (tr_tensor_tropical_basket_menu Is
                    (tr_tensor_tropical_summands L TT) (\i. &1) (&n))
                 {tr_tensor_tropical_obj_pow
                    (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J a Is)) n})
              q h 0
              (FST (tr_tensor_tropical_raw_power (L,\x. vsum Is (\i. TT i x)) n))
              (SND (tr_tensor_tropical_raw_power (L,\x. vsum Is (\i. TT i x)) n))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_tropical_raw_power; tr_tensor_tropical_raw_pi] THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) (K ALL_TAC)) THEN
  ABBREV_TAC `A = {c:idx->num | !i. if i IN Is then c i <= n else c i = 0}` THEN
  SUBGOAL_THEN `FINITE (ixpow (Is:idx->bool) n) /\ ~(ixpow Is n = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; ixpow; TR_BASIC_IXPI_EQ_EMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `W = ixpow (Is:idx->bool) n` THEN
  MATCH_MP_TAC (INST_TYPE [`:idx->num`,`:B`] TR_TENSOR_TROPICAL_SIM_INTRO) THEN
  EXISTS_TAC `A:(idx->num)->bool` THEN
  EXISTS_TAC `\(c:idx->num) x. vsum (W:idx->bool)
                (\g. if tr_tensor_word_type n (ixapp {j:num | j < n} g) = c
                     then tr_tensor_tpi complex_ring {j:num | j < n}
                            (\j. (TT:idx->idx->complex) (ixapp {j | j < n} g j)) x
                     else Cx(&0))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:idx->num` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_tropical_avail] THEN
    SUBGOAL_THEN
     `?g0. g0 IN W /\
           ((?g. g IN W /\ tr_tensor_word_type n (ixapp {j:num | j < n} g) = c)
            ==> tr_tensor_word_type n (ixapp {j:num | j < n} g0) = (c:idx->num))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `tr_tensor_tropical_raw_prod
        (tr_tensor_tropical_raw_pi {j:num | j < n}
           (\j. L:(S)layout,(TT:idx->idx->complex) (ixapp {j:num | j < n} g0 j)))
        (tr_tensor_tropical_raw_star (J:S->bool) a W)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_PROD_RAW; TR_TENSOR_TROPICAL_LAWS_WORD_RAW;
       tr_tensor_tropical_raw_star; TR_TENSOR_TROPICAL_RAW_PI_RAW; TR_TENSOR_TROPICAL_RAW_EDGE_RAW];
      REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_PROD_OBJ; TR_TENSOR_TROPICAL_TRJ_IN_SET_MUL;
                  IN_SING] THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_tropical_raw_obj
          (tr_tensor_tropical_raw_pi {j:num | j < n}
             (\j. L:(S)layout,(TT:idx->idx->complex) (ixapp {j:num | j < n} g0 j)))`;
        `tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star (J:S->bool) a W)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [SIMP_TAC[TR_TENSOR_TROPICAL_RAW_PI_OBJ; FINITE_NUMSEG_LT] THEN
        MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `Is:idx->bool`;
                       `tr_tensor_tropical_summands (L:(S)layout) (TT:idx->idx->complex)`;
                       `\i:idx. &1`; `{j:num | j < n}`; `ixapp {j:num | j < n} g0`]
          TR_TENSOR_TROPICAL_BASKET_WORD_MEM) THEN
        ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SUMMANDS; FINITE_NUMSEG_LT; IN_ELIM_THM;
          TR_TENSOR_PRICE_POWER_IXPOW_APP; SUM_CONST; CARD_NUMSEG_LT; REAL_MUL_RID;
          tr_tensor_tropical_summands];
        EXPAND_TAC "W" THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_STAR_POW]];
      REWRITE_TAC[tr_tensor_tropical_raw_pi] THEN
      MP_TAC(ISPECL [`J:S->bool`; `a:S`;
                     `tr_tensor_layout_pi {j:num | j < n} (\j. L:(S)layout)`;
                     `W:idx->bool`;
                     `\g. tr_tensor_tpi complex_ring {j:num | j < n}
                            (\j. (TT:idx->idx->complex) (ixapp {j | j < n} g j))`;
                     `\g. tr_tensor_word_type n (ixapp {j:num | j < n} g) = (c:idx->num)`;
                     `g0:idx`] TR_TENSOR_TROPICAL_REALIZES_SUM_MUX) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[tr_tensor_layout_pow; TR_TENSOR_LAYOUT_SUPP_POW];
        X_GEN_TAC `g:idx` THEN DISCH_TAC THEN
        MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_LAWS_WORD_RAW) THEN
        ASM_REWRITE_TAC[tr_tensor_tropical_raw; tr_tensor_tropical_raw_pi];
        ASM_SMT_TAC[tr_tensor_layout_pow; TR_TENSOR_TROPICAL_LAWS_WORD_OBJ_EQ]]];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_tropical_close] THEN
    W(MP_TAC o BETA_RULE o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS `vsum (W:idx->bool) (\g. tr_tensor_tpi complex_ring {j:num | j < n} (\j.
      (TT:idx->idx->complex) (ixapp {j | j < n} g j)) x)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[ixpow] THEN
      MP_TAC(ISPECL [`complex_ring`; `{j:num | j < n}`; `\j:num. (Is:idx->bool)`;
                     `\(j:num) (i:idx). (TT:idx->idx->complex) i (ixapp {j:num | j < n} x j)`]
        TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM;
                   COMPLEX_RING_PRODUCT; TR_BASIC_FINITE_IXPI];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_VSUM_DELTA] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXPAND_TAC "A" THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_LAWS_WORD_TYPE_IN;
        TR_TENSOR_PRICE_POWER_IXPOW_APP]]]);;

let TR_TENSOR_TROPICAL_TX_ORDINARY_SUM = prove
 (`!(J:S->bool) (L:(S)layout) (Is:idx->bool) TT a.
        FINITE J /\ a IN J /\ tr_tensor_layout_supp L SUBSET J /\
        FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0))) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(vsum Is (\i. TT i x) = Cx(&0)))
        ==> tr_tensor_tropical_tx tr_tensor_tropical_mode_strict
              (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
                 (tr_tensor_tropical_raw_obj (L,\x. vsum Is (\i. TT i x))))
              (tr_tensor_tropical_traj_mul
                 (tr_tensor_tropical_basket_traj Is
                    (tr_tensor_tropical_summands L TT) (\i. &1))
                 (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
                    (tr_tensor_tropical_raw_obj
                       (tr_tensor_tropical_raw_star J a Is))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_tropical_tx] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN EXISTS_TAC `0` THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `inv(&2 * &d)`] TR_TENSOR_EVENTUALLY_BITS_TYPES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ];
    DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
  EXISTS_TAC `N1 + 2 * d` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_raw (L:(S)layout,\x. vsum Is (\i. (TT:idx->idx->complex) i x)) /\
    tr_tensor_tropical_raw (tr_tensor_tropical_raw_star (J:S->bool) a Is)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_raw; tr_tensor_tropical_raw_star;
                TR_TENSOR_TROPICAL_RAW_PI_RAW; TR_TENSOR_TROPICAL_RAW_EDGE_RAW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAY_AT_N; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT; TR_TENSOR_TROPICAL_TRAJ_MUL_AT_N;
    TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N; GSYM TR_TENSOR_TROPICAL_RAW_POWER_OBJ; MULT_CLAUSES] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_SINGLETON THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_POWER_OBJ] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LAWS_ORD_SIM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CARD_SMALL_OF_RATE THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_SMT_TAC[HAS_SIZE; TR_TENSOR_BITS_LE_IFF]);;

let tr_tensor_tropical_charge = new_definition
 `tr_tensor_tropical_charge m (J:S->bool)
     (v:(num->(S)layout#(idx->complex)->bool)->real) =
    sum J (\b. tr_tensor_tropical_dist_of m v (@a. a IN J) b)`;;

let TR_TENSOR_TROPICAL_IS_PRICE_CHARGE_NONNEG = prove
 (`!m (J:S->bool) v.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v
        ==> &0 <= tr_tensor_tropical_charge m J v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_charge] THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:S` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_tropical_dist_of] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_NONNEG; TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
              TR_TENSOR_TROPICAL_LAWS_IXNUMS2]);;

(* ------------------------------------------------------------------------- *)
(* Strict mode: values and the log price.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_val_of = new_definition
 `tr_tensor_tropical_val_of (w:(num->(S)layout#(idx->complex)->bool)->real)
                            (L:(S)layout) (TT:idx->complex) =
    if ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))
    then w (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
              (tr_tensor_tropical_raw_obj (L,TT)))
    else &0`;;

let TR_TENSOR_TROPICAL_VAL_OF_NE = prove
 (`!(w:(num->(S)layout#(idx->complex)->bool)->real) L TT.
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> tr_tensor_tropical_val_of w L TT =
            w (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
                 (tr_tensor_tropical_raw_obj (L,TT)))`,
  SIMP_TAC[tr_tensor_tropical_val_of]);;

let TR_TENSOR_TROPICAL_VAL_OF_RAW = prove
 (`!(w:(num->(S)layout#(idx->complex)->bool)->real) r.
        tr_tensor_tropical_raw r
        ==> tr_tensor_tropical_val_of w (FST r) (SND r) =
            w (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
                 (tr_tensor_tropical_raw_obj r))`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_VAL_OF_NE; tr_tensor_tropical_raw]);;

let TR_TENSOR_TROPICAL_IS_PRICE_SUM_NONZERO = prove
 (`!(J:S->bool) w (L:(S)layout) (Is:idx->bool) TT p.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        tr_tensor_layout_supp L SUBSET J /\
        FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0))) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(vsum Is (\i. TT i x) = Cx(&0))) /\
        (!i. i IN Is ==> tr_tensor_tropical_val_of w L (TT i) <= p)
        ==> tr_tensor_tropical_val_of w L (\x. vsum Is (\i. TT i x)) <=
            p + tr_tensor_tropical_charge tr_tensor_tropical_mode_strict J w *
                tr_tensor_bits Is`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i IN (Is:idx->bool)
                    ==> (w:(num->(S)layout#(idx->complex)->bool)->real)
                          (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
                             (tr_tensor_tropical_raw_obj
                                (L:(S)layout,(TT:idx->idx->complex) i))) <= p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_VAL_OF_NE]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_VAL_OF_NE] THEN
  ABBREV_TAC `a0 = @a:S. a IN J` THEN
  SUBGOAL_THEN `(a0:S) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN CONV_TAC SELECT_CONV THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_basket tr_tensor_tropical_mode_strict (Is:idx->bool)
      (tr_tensor_tropical_summands (L:(S)layout) (TT:idx->idx->complex)) (\i. &1) /\
    (!i. i IN Is
         ==> tr_tensor_layout_supp
               (FST (tr_tensor_tropical_summands L TT i)) SUBSET (J:S->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SUMMANDS] THEN
    ASM_SMT_TAC[tr_tensor_tropical_summands; TR_TENSOR_TROPICAL_TRJ_SUPP_OBJ];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(w:(num->(S)layout#(idx->complex)->bool)->real)
    (tr_tensor_tropical_traj_mul (tr_tensor_tropical_basket_traj (Is:idx->bool)
    (tr_tensor_tropical_summands (L:(S)layout) (TT:idx->idx->complex)) (\i. &1))
    (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict (tr_tensor_tropical_raw_obj
    (tr_tensor_tropical_raw_star J a0 Is))))` THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_basket_traj (Is:idx->bool)
      (tr_tensor_tropical_summands (L:(S)layout) (TT:idx->idx->complex)) (\i. &1) IN
    tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J /\
    tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
      (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_star J (a0:S) Is)) IN
    tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J`
  (CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "rin")) THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_IN; TR_TENSOR_TROPICAL_RAY_IN;
                TR_TENSOR_TROPICAL_TRJ_SUPP_STAR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_TRJ_MUL_IN;
                TR_TENSOR_TROPICAL_LAWS_RAY_IN; TR_TENSOR_TROPICAL_TX_ORDINARY_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> USE_THEN "bin" (fun b -> USE_THEN "rin" (fun r ->
    REWRITE_TAC[MATCH_MP (CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [tr_tensor_tropical_is_price] th))) (CONJ b r)]))) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_STAR_PRICE] THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_charge] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= p ==> x + y <= p + y`) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_PRICE_LE THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_tropical_mode_strict`; `J:S->bool`] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN CONJ_TAC THENL
   [UNDISCH_THEN `~(Is:idx->bool = {})`
      (X_CHOOSE_TAC `i0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_NONNEG; TR_TENSOR_TROPICAL_LAWS_RAY_IN];
    ASM_SIMP_TAC[tr_tensor_tropical_summands]]);;

let TR_TENSOR_TROPICAL_LAWS_VAL_OF_CONGR = prove
 (`!(w:(num->(S)layout#(idx->complex)->bool)->real) L TT U.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> tr_tensor_tropical_val_of w L TT = tr_tensor_tropical_val_of w L U`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_val_of] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ; tr_tensor_tropical_raw_iso]);;

let TR_TENSOR_TROPICAL_IS_PRICE_SUM_VAL = prove
 (`!(J:S->bool) w (L:(S)layout) (Is:idx->bool) TT p e.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        tr_tensor_layout_supp L SUBSET J /\ FINITE Is /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(vsum Is (\i. TT i x) = Cx(&0))) /\
        &(CARD Is) <= &2 rpow e /\
        (!i. i IN Is /\
             (?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = Cx(&0)))
             ==> tr_tensor_tropical_val_of w L (TT i) <= p)
        ==> tr_tensor_tropical_val_of w L (\x. vsum Is (\i. TT i x)) <=
            p + tr_tensor_tropical_charge tr_tensor_tropical_mode_strict J w * e`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `Is' = {i | i IN Is /\
                         ?x. x IN tr_tensor_layout_fmt (L:(S)layout) /\
                             ~((TT:idx->idx->complex) i x = Cx(&0))}` THEN
  SUBGOAL_THEN `(Is':idx->bool) SUBSET Is /\ FINITE Is'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
        ==> vsum Is (\i. (TT:idx->idx->complex) i x) = vsum Is' (\i. TT i x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:idx` THEN EXPAND_TAC "Is'" THEN ASM_SMT_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:(num->(S)layout#(idx->complex)->bool)->real`; `L:(S)layout`;
                 `\x. vsum Is (\i. (TT:idx->idx->complex) i x)`;
                 `\x. vsum Is' (\i. (TT:idx->idx->complex) i x)`]
    TR_TENSOR_TROPICAL_LAWS_VAL_OF_CONGR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(Is':idx->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `p + tr_tensor_tropical_charge tr_tensor_tropical_mode_strict (J:S->bool)
    (w:(num->(S)layout#(idx->complex)->bool)->real) * tr_tensor_bits (Is':idx->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_SUM_NONZERO THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Is'" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `i:idx` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(i:idx) IN Is'` THEN EXPAND_TAC "Is'" THEN
      REWRITE_TAC[IN_ELIM_THM]];
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> p + x <= p + y`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; TR_TENSOR_TROPICAL_IS_PRICE_CHARGE_NONNEG; TR_TENSOR_BITS_LE_IFF;
      CARD_SUBSET]]);;

let TR_TENSOR_TROPICAL_LAWS_RES_NONZERO = prove
 (`!(L:(S)layout) TT M U.
        tr_tensor_layout_res complex_ring L TT M U /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = Cx(&0)))
        ==> ?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_COMPLEX; COMPLEX_VEC_0; VSUM_EQ_0;
    COMPLEX_MUL_LZERO]);;

let TR_TENSOR_TROPICAL_IS_PRICE_VAL_RES = prove
 (`!(J:S->bool) w (L:(S)layout) TT (M:(S)layout) U.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        tr_tensor_layout_supp L SUBSET J /\ tr_tensor_layout_supp M SUBSET J /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = Cx(&0))) /\
        tr_tensor_layout_res complex_ring L TT M U
        ==> tr_tensor_tropical_val_of w M U <= tr_tensor_tropical_val_of w L TT`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_RES_NONZERO; TR_TENSOR_TROPICAL_VAL_OF_NE;
    tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_LAWS_RAY_IN; TR_TENSOR_TROPICAL_TX_RAY_RES;
    tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT]);;

let TR_TENSOR_TROPICAL_IS_PRICE_VAL_POW = prove
 (`!(J:S->bool) w (L:(S)layout) TT n.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        tr_tensor_layout_supp L SUBSET J /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> tr_tensor_tropical_val_of w (tr_tensor_layout_pow L n)
              (tr_tensor_tpow complex_ring TT n) =
            &n * tr_tensor_tropical_val_of w L TT`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_pow (L:(S)layout) n =
    FST (tr_tensor_tropical_raw_power (L,TT:idx->complex) n) /\
    tr_tensor_tpow complex_ring TT n =
    SND (tr_tensor_tropical_raw_power (L:(S)layout,TT) n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[tr_tensor_tropical_raw_power; tr_tensor_tropical_raw_pi; tr_tensor_layout_pow;
      TR_TENSOR_TENSORS_COMPLEX; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_VAL_OF_RAW; tr_tensor_tropical_raw_power;
              TR_TENSOR_TROPICAL_RAW_PI_RAW; FINITE_NUMSEG_LT;
              TR_TENSOR_TROPICAL_RAW_POWER_OBJ; TR_TENSOR_TROPICAL_RAY_POW;
              TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT;
              TR_TENSOR_TROPICAL_LAWS_PRICE_POW; TR_TENSOR_TROPICAL_LAWS_RAY_IN;
                tr_tensor_tropical_raw]);;

let TR_TENSOR_TROPICAL_LAWS_IXNUMS2_PAIR = prove
 (`ixnums 2 = {Ixn 0, Ixn 1}`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; IN_INSERT; NOT_IN_EMPTY]);;

let TR_TENSOR_TROPICAL_LAWS_VSUM_IXNUMS2 = prove
 (`!(f:idx->complex). vsum (ixnums 2) f = f (Ixn 0) + f (Ixn 1)`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_LAWS_IXNUMS2_PAIR; VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY;
    IN_INSERT; NOT_IN_EMPTY; TR_BASIC_IDX_INJ; ARITH_EQ; VECTOR_ADD_RID]);;

let TR_TENSOR_TROPICAL_LAWS_EDGE_FST_SND = prove
 (`!(a:S) b X. FST (tr_tensor_tropical_raw_edge a b X) = tr_tensor_layout_wire a b X /\
               SND (tr_tensor_tropical_raw_edge a b X) = tr_tensor_wire complex_ring`,
  REWRITE_TAC[tr_tensor_tropical_raw_edge]);;

let TR_TENSOR_TROPICAL_LOG_PRICE = prove
 (`!(J:S->bool) w.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w
        ==> tr_tensor_wire_geometry_log_price J (tr_tensor_tropical_val_of w)
              (tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict w)
              (tr_tensor_tropical_charge tr_tensor_tropical_mode_strict J w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_wire_geometry_log_price] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_VAL_OF_CONGR];
    MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_CHARGE_NONNEG THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_VAL_RES];
    ASM_SMT_TAC[tr_tensor_tropical_raw; TR_TENSOR_TROPICAL_RAW_PROD_RAW;
                TR_TENSOR_TROPICAL_RAW_PROD_FST_SND; TR_TENSOR_TROPICAL_VAL_OF_NE;
                TR_TENSOR_TROPICAL_RAW_PROD_OBJ; TR_TENSOR_TROPICAL_RAY_MUL;
                TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT;
                tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_LAWS_RAY_IN];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_VAL_POW];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_VAL_OF_RAW; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
                TR_TENSOR_TROPICAL_LAWS_EDGE_FST_SND; TR_TENSOR_TROPICAL_IS_PRICE_EDGE];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`J:S->bool`; `w:(num->(S)layout#(idx->complex)->bool)->real`;
                   `L:(S)layout`; `ixnums 2`;
                   `\i:idx. if i = Ixn 0 then (TT:idx->complex) else U`;
                   `max (tr_tensor_tropical_val_of
                           (w:(num->(S)layout#(idx->complex)->bool)->real) L TT)
                        (tr_tensor_tropical_val_of w L U)`]
      TR_TENSOR_TROPICAL_IS_PRICE_SUM_NONZERO) THEN
    REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_VSUM_IXNUMS2; TR_TENSOR_TROPICAL_BITS_FIN_TWO;
                REAL_MUL_RID; TR_BASIC_IDX_INJ; ARITH_EQ] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_IXNUMS2]]);;

(* ------------------------------------------------------------------------- *)
(* The family for metric geometry.                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_LAWS_WIRE_LAWS_CONGR = prove
 (`!(s:I->bool) d d'.
        tr_tensor_wire_geometry_wire_laws s d /\
        (!x y. x IN s /\ y IN s ==> d' x y = d x y)
        ==> tr_tensor_wire_geometry_wire_laws s d'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
              tr_tensor_wire_geometry_between] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `((a ==> a') /\ (b ==> b') /\ (c ==> c')) /\ (d ==> d') /\
                     (e ==> e')
                     ==> (a /\ b /\ c) /\ d /\ e ==> (a' /\ b' /\ c') /\ d' /\ e'`) THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS = prove
 (`!m (J:S->bool) v.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v
        ==> tr_tensor_wire_geometry_wire_laws J (tr_tensor_tropical_dist_of m v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict (J:S->bool),
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w
        ==> tr_tensor_wire_geometry_wire_laws J
              (tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_PRICE_GEOMETRY_ASSEMBLY_STEP;
                TR_TENSOR_TROPICAL_LOG_PRICE];
    ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC_ALL TR_TENSOR_TROPICAL_SIMULATION_MODE_CASES) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_STRICT; TR_TENSOR_TROPICAL_LAWS_WIRE_LAWS_CONGR;
    tr_tensor_tropical_dist_of; TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
    TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED; TR_TENSOR_TROPICAL_LAWS_IXNUMS2;
    TR_TENSOR_TROPICAL_LIFT_RAY; TR_TENSOR_TROPICAL_LAWS_EDGE_IN]);;

let TR_TENSOR_TROPICAL_CLOSED_DIST_OF = prove
 (`!m (J:S->bool) P.
        FINITE J /\ ~(J = {}) /\
        closed_in (product_topology (tr_tensor_tropical_traj_on m J)
                     (\x. euclideanreal))
                  {v | EXTENSIONAL (tr_tensor_tropical_traj_on m J) v /\ P v}
        ==> !d dn. (!n. ?v. EXTENSIONAL (tr_tensor_tropical_traj_on m J) v /\
                            tr_tensor_tropical_is_price
                              (tr_tensor_tropical_traj_on m J,
                               tr_tensor_tropical_traj_one,
                               tr_tensor_tropical_traj_mul,
                               tr_tensor_tropical_traj_sup)
                              (tr_tensor_tropical_tx m) v /\
                            P v /\
                            (!a b. a IN J /\ b IN J
                                   ==> tr_tensor_tropical_dist_of m v a b =
                                       dn n a b)) /\
                   (!a b. a IN J /\ b IN J
                          ==> ((\n. dn n a b) ---> d a b) sequentially)
                   ==> ?v. EXTENSIONAL (tr_tensor_tropical_traj_on m J) v /\
                           tr_tensor_tropical_is_price
                             (tr_tensor_tropical_traj_on m J,
                              tr_tensor_tropical_traj_one,
                              tr_tensor_tropical_traj_mul,
                              tr_tensor_tropical_traj_sup)
                             (tr_tensor_tropical_tx m) v /\
                           P v /\
                           (!a b. a IN J /\ b IN J
                                  ==> tr_tensor_tropical_dist_of m v a b =
                                      d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `vn:num->(num->(S)layout#(idx->complex)->bool)->real`
    (LABEL_TAC "vn")) THEN
  ABBREV_TAC `a0 = @a:S. a IN J` THEN
  SUBGOAL_THEN `(a0:S) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN CONV_TAC SELECT_CONV THEN ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = tr_tensor_tropical_ray m
                    (tr_tensor_tropical_raw_obj
                       (tr_tensor_tropical_raw_star (J:S->bool) a0 (ixnums 2)))` THEN
  ABBREV_TAC `B = sum J (\b. (d:S->S->real) a0 b) + &1` THEN
  ABBREV_TAC `K = {v | EXTENSIONAL (tr_tensor_tropical_traj_on m (J:S->bool)) v /\
                       tr_tensor_tropical_is_price
                         (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
                          tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
                         (tr_tensor_tropical_tx m) v /\
                       v (u:num->(S)layout#(idx->complex)->bool) <= B} INTER
                  {v | EXTENSIONAL (tr_tensor_tropical_traj_on m J) v /\ P v}` THEN
  ABBREV_TAC `Phi = \v:(num->(S)layout#(idx->complex)->bool)->real.
                      RESTRICTION ((J:S->bool) CROSS J)
                        (\p:S#S. tr_tensor_tropical_dist_of m v (FST p) (SND p))` THEN
  SUBGOAL_THEN
   `compact_in (product_topology (tr_tensor_tropical_traj_on m (J:S->bool))
                  (\x. euclideanreal)) K`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_COMPATIBLE_IS_COMPACT_PRICE THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_STRUCTURE; TR_TENSOR_TROPICAL_TX_COMPATIBLE;
      TR_TENSOR_TROPICAL_STAR_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (product_topology (tr_tensor_tropical_traj_on m (J:S->bool))
                      (\x. euclideanreal),
                    product_topology (J CROSS J) (\p:S#S. euclideanreal)) Phi`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "Phi" THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `k:S#S` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\v. (Phi:((num->(S)layout#(idx->complex)->bool)->real)->S#S->real) v k) =
        (\v. v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_edge (FST k) (SND k) (ixnums 2)))))`
      SUBST1_TAC THENL
       [EXPAND_TAC "Phi" THEN ASM_REWRITE_TAC[RESTRICTION; tr_tensor_tropical_dist_of];
        REWRITE_TAC[TR_TENSOR_TROPICAL_EVAL_CONTINUOUS]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION ((J:S->bool) CROSS J) (\p:S#S. (d:S->S->real) (FST p) (SND p)) IN
    IMAGE (Phi:((num->(S)layout#(idx->complex)->bool)->real)->S#S->real) K`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIMIT_IN_CLOSED_IN) THEN
    MAP_EVERY EXISTS_TAC
     [`product_topology ((J:S->bool) CROSS J) (\p:S#S. euclideanreal)`;
      `\n. (Phi:((num->(S)layout#(idx->complex)->bool)->real)->S#S->real)
             ((vn:num->(num->(S)layout#(idx->complex)->bool)->real) n)`] THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; COMPACT_IN_IMP_CLOSED_IN;
      HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEANREAL; IMAGE_COMPACT_IN] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LIMIT_COMPONENTWISE] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
        REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL;
                    IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        EXPAND_TAC "Phi" THEN REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
          EVENTUALLY_TRUE];
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`a:S`; `b:S`] THEN STRIP_TAC THEN
  EXPAND_TAC "Phi" THEN ASM_REWRITE_TAC[RESTRICTION; IN_CROSS; GSYM tendsto_real_def] THEN
  USE_THEN "vn" (fun th -> ASM_SIMP_TAC[])];
      MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\n. (vn:num->(num->(S)layout#(idx->complex)->bool)->real) n IN K` THEN
    CONJ_TAC THENL [SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    USE_THEN "vn" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
     `!n. (vn:num->(num->(S)layout#(idx->complex)->bool)->real) n u =
          sum J (\b. (dn:num->S->S->real) n a0 b)`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `n:num` THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_STAR_PRICE; TR_TENSOR_TROPICAL_LAWS_IXNUMS2;
                   TR_TENSOR_TROPICAL_BITS_FIN_TWO; REAL_MUL_RID] THEN
      MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
      MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\n. sum J (\b. (dn:num->S->S->real) n a0 b) < B` THEN
    CONJ_TAC THENL [REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY_UBOUND THEN
    EXISTS_TAC `sum J (\b. (d:S->S->real) a0 b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_SUM THEN ASM_SIMP_TAC[];
      EXPAND_TAC "B" THEN REAL_ARITH_TAC]];
    REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(num->(S)layout#(idx->complex)->bool)->real`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:(num->(S)layout#(idx->complex)->bool)->real` THEN
  UNDISCH_TAC `(v:(num->(S)layout#(idx->complex)->bool)->real) IN K` THEN
  EXPAND_TAC "K" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(a:S,b:S)`) THEN
  EXPAND_TAC "Phi" THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS]]);;

let TR_TENSOR_TROPICAL_LAWS_TRAJ_MAP_CONGR = prove
 (`!m (J:S->bool) (f:S->S') g x.
        (!s. s IN J ==> f s = g s) /\ x IN tr_tensor_tropical_traj_on m J
        ==> tr_tensor_tropical_traj_map f x = tr_tensor_tropical_traj_map g x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS) THEN
  REWRITE_TAC[tr_tensor_tropical_traj_map] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `(!a:A. a IN s ==> (f:A->B) a = g a) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[tr_tensor_tropical_obj_map; tr_tensor_tropical_raw_map; TR_TENSOR_LAYOUT_MAP_CONGR]);;

let TR_TENSOR_TROPICAL_LAWS_DIST_MAP = prove
 (`!m (v:(num->(S)layout#(idx->complex)->bool)->real) (f:S'->S) a b.
        v (tr_tensor_tropical_traj_map f
             (tr_tensor_tropical_ray m
                (tr_tensor_tropical_raw_obj
                   (tr_tensor_tropical_raw_edge a b (ixnums 2))))) =
        tr_tensor_tropical_dist_of m v (f a) (f b)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_DIST_OF_PULL; tr_tensor_wire_geometry_distance_pull;
    tr_tensor_tropical_dist_of]);;

let TR_TENSOR_TROPICAL_LAWS_SELECT_SOME = prove
 (`!s0:S. (@s. SOME s0 = SOME s) = s0`,
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_IS_PRICE_INSERT = prove
 (`!m (J:S->bool) v a b t z.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ b IN J /\ &0 <= t /\ t <= &1 /\ ~(z IN J)
        ==> ?w. tr_tensor_tropical_is_price
                  (tr_tensor_tropical_traj_on m (z INSERT J),
                   tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
                   tr_tensor_tropical_traj_sup)
                  (tr_tensor_tropical_tx m) w /\
                (!x. x IN tr_tensor_tropical_traj_on m J ==> w x = v x) /\
                (!x y. x IN J /\ y IN J
                       ==> tr_tensor_tropical_dist_of m w x y =
                           tr_tensor_tropical_dist_of m v x y) /\
                tr_tensor_wire_geometry_between (tr_tensor_tropical_dist_of m w)
                  a b z t`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `J:S->bool`;
                 `(NONE:S option) INSERT IMAGE SOME (J:S->bool)`;
                 `v:(num->(S)layout#(idx->complex)->bool)->real`;
                 `SOME:S->S option`;
                 `\x:S option. if x = NONE then (a:S) else @s. x = SOME s`;
                 `\x:S option. if x = NONE then (b:S) else @s. x = SOME s`;
                 `t:real`] TR_TENSOR_TROPICAL_IS_PRICE_SITE_EXTEND) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY; IN_INSERT; IN_IMAGE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `w0:(num->(S option)layout#(idx->complex)->bool)->real`
      STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `k = \s:S. if s = z then (NONE:S option) else SOME s` THEN
  SUBGOAL_THEN `!s. s IN (z:S) INSERT J
                    ==> (k:S->S option) s IN (NONE:S option) INSERT IMAGE SOME J`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_tropical_traj_on m (J:S->bool)
        ==> (w0:(num->(S option)layout#(idx->complex)->bool)->real)
              (tr_tensor_tropical_traj_map (k:S->S option) x) =
            (v:(num->(S)layout#(idx->complex)->bool)->real) x`
  (LABEL_TAC "pull") THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_TRAJ_MAP_CONGR]; ALL_TAC] THEN
  EXISTS_TAC `\x. (w0:(num->(S option)layout#(idx->complex)->bool)->real)
                    (tr_tensor_tropical_traj_map (k:S->S option) x)` THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_is_price
      (tr_tensor_tropical_traj_on m ((z:S) INSERT J),tr_tensor_tropical_traj_one,
       tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
      (tr_tensor_tropical_tx m)
      (\x. (w0:(num->(S option)layout#(idx->complex)->bool)->real)
             (tr_tensor_tropical_traj_map (k:S->S option) x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_COMAP THEN
    EXISTS_TAC `(NONE:S option) INSERT IMAGE SOME J` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p q. tr_tensor_tropical_dist_of m
            (\x. (w0:(num->(S option)layout#(idx->complex)->bool)->real)
                   (tr_tensor_tropical_traj_map (k:S->S option) x)) p q =
          tr_tensor_tropical_dist_of m w0 (k p) (k q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM TR_TENSOR_TROPICAL_LAWS_DIST_MAP; tr_tensor_tropical_dist_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_dist_of] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_EDGE_IN; TR_TENSOR_TROPICAL_LAWS_IXNUMS2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN (NONE:S option) INSERT IMAGE SOME J /\
          q IN (NONE:S option) INSERT IMAGE SOME J
          ==> tr_tensor_tropical_dist_of m
                (w0:(num->(S option)layout#(idx->complex)->bool)->real) p q <=
              (&1 - t) * tr_tensor_tropical_dist_of m
                           (v:(num->(S)layout#(idx->complex)->bool)->real)
                           ((\x. if x = NONE then (a:S) else @s. x = SOME s) p)
                           ((\x. if x = NONE then (a:S) else @s. x = SOME s) q) +
              t * tr_tensor_tropical_dist_of m v
                    ((\x. if x = NONE then (b:S) else @s. x = SOME s) p)
                    ((\x. if x = NONE then (b:S) else @s. x = SOME s) q)`
  (fun th -> MP_TAC(SPECL [`SOME (a:S)`; `NONE:S option`] th) THEN
             MP_TAC(SPECL [`NONE:S option`; `SOME (b:S)`] th)) THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM TR_TENSOR_TROPICAL_LAWS_DIST_MAP] THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [tr_tensor_tropical_dist_of] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_EDGE_IN; TR_TENSOR_TROPICAL_LAWS_IXNUMS2];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE; option_DISTINCT; option_INJ;
              TR_TENSOR_TROPICAL_LAWS_SELECT_SOME; UNWIND_THM1] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_dist_of m
      (\x. (w0:(num->(S option)layout#(idx->complex)->bool)->real)
             (tr_tensor_tropical_traj_map (k:S->S option) x)) a b =
    tr_tensor_tropical_dist_of m (v:(num->(S)layout#(idx->complex)->bool)->real) a b`
  MP_TAC THENL
   [REWRITE_TAC[tr_tensor_tropical_dist_of] THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
     TR_TENSOR_TROPICAL_LAWS_IXNUMS2];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS) THEN
  MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `(z:S) INSERT J`;
                 `\x. (w0:(num->(S option)layout#(idx->complex)->bool)->real)
                        (tr_tensor_tropical_traj_map (k:S->S option) x)`]
    TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:S`; `z:S`; `b:S`] o CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_between]);;

let tr_tensor_tropical_wire_family = new_definition
 `tr_tensor_tropical_wire_family m (s:I->bool) (d:I->I->real) <=>
    ?v. tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m s,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        !a b. a IN s /\ b IN s ==> tr_tensor_tropical_dist_of m v a b = d a b`;;

let TR_TENSOR_TROPICAL_LAWS_RESTRICT_PRICE = prove
 (`!m (J:S->bool) v.
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v
        ==> EXTENSIONAL (tr_tensor_tropical_traj_on m J)
              (RESTRICTION (tr_tensor_tropical_traj_on m J) v) /\
            tr_tensor_tropical_is_price
              (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
               tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
              (tr_tensor_tropical_tx m)
              (RESTRICTION (tr_tensor_tropical_traj_on m J) v) /\
            (!x. x IN tr_tensor_tropical_traj_on m J
                 ==> RESTRICTION (tr_tensor_tropical_traj_on m J) v x = v x)`,
  ASM_SMT_TAC[tr_tensor_tropical_is_price; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
    TR_TENSOR_TROPICAL_LAWS_STRUCTURE; tr_tensor_tropical_structure]);;

let TR_TENSOR_TROPICAL_LAWS_CLOSED_TOPSPACE = prove
 (`!M:A->bool.
        closed_in (product_topology M (\x. euclideanreal))
                  {v | EXTENSIONAL M v}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{v | EXTENSIONAL M v} =
                topspace (product_topology (M:A->bool) (\x. euclideanreal))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEANREAL; IN_CARTESIAN_PRODUCT];
    REWRITE_TAC[CLOSED_IN_TOPSPACE]]);;

let TR_TENSOR_TROPICAL_LAWS_DIST_OF_APPLY = prove
 (`!m (v:(num->(S)layout#(idx->complex)->bool)->real) a b.
        tr_tensor_tropical_dist_of m v a b =
        v (tr_tensor_tropical_ray m
             (tr_tensor_tropical_raw_obj
                (tr_tensor_tropical_raw_edge a b (ixnums 2))))`,
  REWRITE_TAC[tr_tensor_tropical_dist_of]);;

let TR_TENSOR_TROPICAL_WIRE_FAMILY = prove
 (`!m. tr_tensor_wire_geometry_family
             (tr_tensor_tropical_wire_family m:(I->bool)->(I->I->real)->bool)`,
  GEN_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_family; tr_tensor_tropical_wire_family] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `s:I->bool`; `\v:(num->(I)layout#(idx->complex)->bool)->real. T`]
      TR_TENSOR_TROPICAL_CLOSED_DIST_OF) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_CLOSED_TOPSPACE] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:I->I->real`; `dn:num->I->I->real`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `w:(num->(I)layout#(idx->complex)->bool)->real`
        STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      EXISTS_TAC `RESTRICTION (tr_tensor_tropical_traj_on m (s:I->bool))
                    (w:(num->(I)layout#(idx->complex)->bool)->real)` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_LAWS_RESTRICT_PRICE) THEN
      ASM_SIMP_TAC[TR_TENSOR_TROPICAL_LAWS_DIST_OF_APPLY; TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
        TR_TENSOR_TROPICAL_LAWS_IXNUMS2; GSYM TR_TENSOR_TROPICAL_LAWS_DIST_OF_APPLY];
      MESON_TAC[]];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_COMAP; TR_TENSOR_TROPICAL_DIST_OF_PULL;
      tr_tensor_wire_geometry_distance_pull];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_SCALE; TR_TENSOR_TROPICAL_LAWS_DIST_OF_APPLY];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `z:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `s:I->bool`;
                   `v:(num->(I)layout#(idx->complex)->bool)->real`;
                   `a:I`; `b:I`; `t:real`; `z:I`] TR_TENSOR_TROPICAL_IS_PRICE_INSERT) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_WIRE_LAWS_CONGR; TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS]]);;

let tr_tensor_tropical_pin = new_definition
 `tr_tensor_tropical_pin m (J:A->bool)
     (v:(num->(A)layout#(idx->complex)->bool)->real)
     (i:A->I) (s:I->bool) (d:I->I->real) <=>
    ?w. tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m s,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) w /\
        (!x. x IN tr_tensor_tropical_traj_on m J
             ==> w (tr_tensor_tropical_traj_map i x) = v x) /\
        (!a b. a IN s /\ b IN s ==> tr_tensor_tropical_dist_of m w a b = d a b)`;;

let TR_TENSOR_TROPICAL_LAWS_PIN_CLOSED = prove
 (`!m (J:A->bool) (s:I->bool) (v:(num->(A)layout#(idx->complex)->bool)->real) i.
        closed_in (product_topology (tr_tensor_tropical_traj_on m s)
                     (\x. euclideanreal))
          {w | EXTENSIONAL (tr_tensor_tropical_traj_on m s) w /\
               (!x. x IN tr_tensor_tropical_traj_on m J
                    ==> w (tr_tensor_tropical_traj_map i x) = v x)}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`product_topology (tr_tensor_tropical_traj_on m (s:I->bool)) (\x. euclideanreal)`;
    `\x:num->(A)layout#(idx->complex)->bool. x IN tr_tensor_tropical_traj_on m J`;
    `\(x:num->(A)layout#(idx->complex)->bool)
      (w:(num->(I)layout#(idx->complex)->bool)->real).
       w (tr_tensor_tropical_traj_map (i:A->I) x)`;
    `\(x:num->(A)layout#(idx->complex)->bool)
      (w:(num->(I)layout#(idx->complex)->bool)->real).
       (v:(num->(A)layout#(idx->complex)->bool)->real) x`]
   TR_TENSOR_TROPICAL_CLOSED_EQ_ALL) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_EVAL_CONTINUOUS; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
    IN_UNIV; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_TROPICAL_PIN = prove
 (`!m (J:A->bool) v.
        FINITE J /\ ~(J = {})
        ==> tr_tensor_wire_geometry_constraint
              (tr_tensor_tropical_wire_family m:(I->bool)->(I->I->real)->bool)
              (tr_tensor_tropical_pin m J v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_constraint; tr_tensor_tropical_pin;
              tr_tensor_tropical_wire_family] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `s:I->bool`;
                   `\w:(num->(I)layout#(idx->complex)->bool)->real.
                      !x. x IN tr_tensor_tropical_traj_on m (J:A->bool)
                          ==> w (tr_tensor_tropical_traj_map (i:A->I) x) =
                              (v:(num->(A)layout#(idx->complex)->bool)->real) x`]
      TR_TENSOR_TROPICAL_CLOSED_DIST_OF) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_LAWS_PIN_CLOSED] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:I->I->real`; `dn:num->I->I->real`]) THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_RESTRICT_PRICE; TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET;
      TR_TENSOR_TROPICAL_LAWS_DIST_OF_APPLY; TR_TENSOR_TROPICAL_LAWS_EDGE_IN;
      TR_TENSOR_TROPICAL_LAWS_IXNUMS2];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    EXISTS_TAC `\x. (w:(num->(I)layout#(idx->complex)->bool)->real)
                      (tr_tensor_tropical_traj_map (f:I->I) x)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_COMAP THEN
      EXISTS_TAC `t:I->bool` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_MAP_MAP; o_DEF];
      ASM_SIMP_TAC[TR_TENSOR_TROPICAL_DIST_OF_PULL; tr_tensor_wire_geometry_distance_pull]];
    MESON_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN X_GEN_TAC `z:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:tr_tensor_tropical_mode`; `s:I->bool`;
                   `w:(num->(I)layout#(idx->complex)->bool)->real`;
                   `a:I`; `b:I`; `t:real`; `z:I`] TR_TENSOR_TROPICAL_IS_PRICE_INSERT) THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_MAP_IN_SUBSET]]);;

let TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_PLANE = prove
 (`!m (J:S->bool) (J':S'->bool) v f p c.
        INFINITE(:S') /\
        FINITE J /\ ~(J = {}) /\ FINITE J' /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        (!a. a IN J ==> f a IN J') /\
        (!a b. a IN J /\ b IN J /\ f a = f b ==> a = b) /\
        &0 <= c /\
        (!a b. a IN J /\ b IN J
               ==> tr_tensor_tropical_dist_of m v a b <=
                   c * dist(p (f a):real^2,p (f b)))
        ==> ?w. tr_tensor_tropical_is_price
                  (tr_tensor_tropical_traj_on m J',tr_tensor_tropical_traj_one,
                   tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
                  (tr_tensor_tropical_tx m) w /\
                (!x. x IN tr_tensor_tropical_traj_on m J
                     ==> w (tr_tensor_tropical_traj_map f x) = v x) /\
                (!a b. a IN J' /\ b IN J'
                       ==> tr_tensor_tropical_dist_of m w a b <=
                           c * dist(p a,p b))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:S'->S`) THEN
  ABBREV_TAC `a0 = @a:S. a IN J` THEN
  ABBREV_TAC `i = \a:S. if a IN J then (f:S->S') a else f a0` THEN
  ABBREV_TAC `w0 = \y. (v:(num->(S)layout#(idx->complex)->bool)->real)
                         (tr_tensor_tropical_traj_map (g:S'->S) y)` THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_is_price
      (tr_tensor_tropical_traj_on m (IMAGE (f:S->S') J),tr_tensor_tropical_traj_one,
       tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
      (tr_tensor_tropical_tx m) w0`
  ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_COMAP THEN
    EXISTS_TAC `J:S->bool` THEN ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_tropical_traj_on m (J:S->bool)
        ==> (w0:(num->(S')layout#(idx->complex)->bool)->real)
              (tr_tensor_tropical_traj_map (i:S->S') x) = v x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->(S)layout#(idx->complex)->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "w0" THEN REWRITE_TAC[TR_TENSOR_TROPICAL_TRAJ_MAP_MAP] THEN
    SUBGOAL_THEN `tr_tensor_tropical_traj_map (\s. (g:S'->S) ((i:S->S') s)) x =
                  tr_tensor_tropical_traj_map (\s. s) x` SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_TRAJ_MAP_CONGR]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRAJ_MAP_ID; TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_OBJ];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(INST_TYPE [`:S`,`:A`; `:S'`,`:I`]
    TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP)) THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`tr_tensor_tropical_wire_family m:(S'->bool)->(S'->S'->real)->bool`;
    `tr_tensor_tropical_pin m (J:S->bool) (v:(num->(S)layout#(idx->complex)->bool)->real)
       :(S->S')->(S'->bool)->(S'->S'->real)->bool`;
    `IMAGE (f:S->S') J`; `J':S'->bool`;
    `tr_tensor_tropical_dist_of m
       (w0:(num->(S')layout#(idx->complex)->bool)->real)`;
    `i:S->S'`; `\x:S'. x`; `p:S'->real^2`; `c:real`]) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_WIRE_FAMILY; TR_TENSOR_TROPICAL_PIN;
               FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM_SMT_TAC[FUN_IN_IMAGE];
      ASM_SMT_TAC[tr_tensor_tropical_pin];
      ASM SET_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_DIST_OF_PULL; tr_tensor_wire_geometry_distance_pull]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_tropical_pin; o_DEF; TR_TENSOR_TROPICAL_LAWS_TRAJ_MAP_CONGR]);;

(* ------------------------------------------------------------------------- *)
(* Upper bounds from the synthetic predicate.                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_raw_wires = new_definition
 `tr_tensor_tropical_raw_wires (W:(S)wires) =
    tr_tensor_tropical_raw_pi (tr_tensor_wires_e W)
      (\i. tr_tensor_tropical_raw_edge (tr_tensor_wires_src W i)
             (tr_tensor_wires_dst W i) (tr_tensor_wires_alphabet W i))`;;

let TR_TENSOR_TROPICAL_RAW_WIRES_RAW = prove
 (`!W:(S)wires. tr_tensor_tropical_raw (tr_tensor_tropical_raw_wires W)`,
  ASM_SMT_TAC[tr_tensor_tropical_raw_wires; TR_TENSOR_TROPICAL_RAW_PI_RAW; TR_TENSOR_WIRES_VALID;
    TR_TENSOR_TROPICAL_RAW_EDGE_RAW]);;

let TR_TENSOR_TROPICAL_RAW_WIRES_ALLOWED = prove
 (`!m W:(S)wires.
        tr_tensor_tropical_obj_allowed
          (tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_wires W)) m`,
  ASM_SMT_TAC[tr_tensor_tropical_raw_wires; TR_TENSOR_TROPICAL_RAW_PI_OBJ; TR_TENSOR_WIRES_VALID;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_PROD; TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED]);;

let TR_TENSOR_TROPICAL_LAWS_RAW_MAP_PI = prove
 (`!(f:S->S') (E:B->bool) R.
        FINITE E
        ==> tr_tensor_tropical_raw_map f (tr_tensor_tropical_raw_pi E R) =
            tr_tensor_tropical_raw_pi E (\i. tr_tensor_tropical_raw_map f (R i))`,
  SIMP_TAC[tr_tensor_tropical_raw_map; tr_tensor_tropical_raw_pi;
           TR_TENSOR_LAYOUT_MAP_PI]);;

let TR_TENSOR_TROPICAL_IS_PRICE_WIRES_MAP = prove
 (`!m (J:S->bool) v (W:(S')wires) f.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        (!i. i IN tr_tensor_wires_e W
             ==> f (tr_tensor_wires_src W i) IN J /\
                 f (tr_tensor_wires_dst W i) IN J)
        ==> v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_map f
                       (tr_tensor_tropical_raw_wires W)))) =
            sum (tr_tensor_wires_e W)
              (\i. tr_tensor_tropical_dist_of m v (f (tr_tensor_wires_src W i))
                     (f (tr_tensor_wires_dst W i)) *
                   tr_tensor_bits (tr_tensor_wires_alphabet W i))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[tr_tensor_tropical_raw_wires; TR_TENSOR_TROPICAL_LAWS_RAW_MAP_PI; TR_TENSOR_WIRES_VALID;
    TR_TENSOR_TROPICAL_RAW_PI_OBJ] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_obj_product (tr_tensor_wires_e (W:(S')wires))
      (\i. tr_tensor_tropical_raw_obj
             (tr_tensor_tropical_raw_map (f:S'->S)
               (tr_tensor_tropical_raw_edge (tr_tensor_wires_src W i)
                  (tr_tensor_wires_dst W i) (tr_tensor_wires_alphabet W i)))) =
    tr_tensor_tropical_obj_product (tr_tensor_wires_e W)
      (\i. tr_tensor_tropical_raw_obj
             (tr_tensor_tropical_raw_edge (f (tr_tensor_wires_src W i))
               (f (tr_tensor_wires_dst W i)) (tr_tensor_wires_alphabet W i)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_TRJ_PRODUCT_CONG; TR_TENSOR_WIRES_VALID;
                TR_TENSOR_TROPICAL_RAW_MAP_EDGE; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
                TR_TENSOR_TROPICAL_RAW_EDGE_RAW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_TROPICAL_LAWS_V_PRODUCT o
    lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_WIRES_VALID; TR_TENSOR_TROPICAL_LAWS_EDGE_FACTS; SUM_EQ;
              TR_TENSOR_TROPICAL_IS_PRICE_EDGE]);;

let tr_tensor_tropical_endpoints = new_definition
 `tr_tensor_tropical_endpoints (W:(S)wires) =
    IMAGE (tr_tensor_wires_src W) (tr_tensor_wires_e W) UNION
    IMAGE (tr_tensor_wires_dst W) (tr_tensor_wires_e W)`;;

let TR_TENSOR_TROPICAL_ENDPOINTS_FINITE = prove
 (`!W:(S)wires. FINITE (tr_tensor_tropical_endpoints W)`,
  SIMP_TAC[tr_tensor_tropical_endpoints; FINITE_UNION; FINITE_IMAGE;
           TR_TENSOR_WIRES_VALID]);;

let TR_TENSOR_TROPICAL_SRC_MEM = prove
 (`!(W:(S)wires) i.
        i IN tr_tensor_wires_e W
        ==> tr_tensor_wires_src W i IN tr_tensor_tropical_endpoints W`,
  SIMP_TAC[tr_tensor_tropical_endpoints; IN_UNION; FUN_IN_IMAGE]);;

let TR_TENSOR_TROPICAL_DST_MEM = prove
 (`!(W:(S)wires) i.
        i IN tr_tensor_wires_e W
        ==> tr_tensor_wires_dst W i IN tr_tensor_tropical_endpoints W`,
  SIMP_TAC[tr_tensor_tropical_endpoints; IN_UNION; FUN_IN_IMAGE]);;

let TR_TENSOR_TROPICAL_FINITE_SITES = prove
 (`!A:real^2->bool.
        FINITE A /\ INFINITE(:I)
        ==> ?(J:I->bool) q r.
              FINITE J /\ ~(J = {}) /\
              (!x y. x IN J /\ y IN J /\ q x = q y ==> x = y) /\
              (!x. x IN A ==> r x IN J /\ q (r x) = x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(vec 0:real^2) INSERT A`; `(:I)`] CARD_LE_FINITE_INFINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2->I` ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:I->real^2`) THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (g:real^2->I) ((vec 0) INSERT A)`;
                        `q:I->real^2`; `g:real^2->I`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; IMAGE_EQ_EMPTY; NOT_INSERT_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ASM_SIMP_TAC[FUN_IN_IMAGE; IN_INSERT]]);;

let TR_TENSOR_TROPICAL_LAWS_SUPP_WIRES = prove
 (`!W:(S)wires.
        tr_tensor_layout_supp (tr_tensor_wires_layout W) SUBSET
        tr_tensor_tropical_endpoints W`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_wires_layout] THEN
  TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp (tr_tensor_layout_wire (tr_tensor_wires_src
    (W:(S)wires) i) (tr_tensor_wires_dst W i) (tr_tensor_wires_alphabet W i)) | i | i IN
    tr_tensor_wires_e W}` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PI; TR_TENSOR_WIRES_VALID]; ALL_TAC] THEN
  ASM_SMT_TAC[UNIONS_SUBSET; TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE;
    TR_TENSOR_WIRES_VALID; TR_TENSOR_TROPICAL_SRC_MEM; TR_TENSOR_TROPICAL_DST_MEM]);;

let TR_TENSOR_TROPICAL_IS_PRICE_VAL_SUPPLY = prove
 (`!(J:S->bool) w (p:S->real^2) c (L:(S)layout) TT C.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        (!a b. a IN J /\ b IN J /\ p a = p b ==> a = b) /\ &0 <= c /\
        (!a b. a IN J /\ b IN J
               ==> tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict w a b
                   <= c * dist(p a,p b)) /\
        tr_tensor_layout_supp L SUBSET J /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        tr_tensor_supply dist (tr_tensor_layout_map L p) TT C
        ==> tr_tensor_tropical_val_of w L TT <= c * C`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `W:(real^2)wires` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_tensor_supply]) THEN
  ABBREV_TAC `J' = IMAGE (p:S->real^2) J UNION tr_tensor_tropical_endpoints W` THEN
  SUBGOAL_THEN
   `FINITE (J':real^2->bool) /\ (!a. a IN J ==> (p:S->real^2) a IN J') /\
    IMAGE p J SUBSET J' /\ tr_tensor_tropical_endpoints W SUBSET J'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J'" THEN ASM_SIMP_TAC[FINITE_UNION; IN_UNION; SUBSET_UNION; FINITE_IMAGE;
      TR_TENSOR_TROPICAL_ENDPOINTS_FINITE; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J:S->bool`; `J':real^2->bool`;
                 `w:(num->(S)layout#(idx->complex)->bool)->real`; `p:S->real^2`;
                 `\x:real^2. x`; `c:real`] TR_TENSOR_TROPICAL_IS_PRICE_EXTEND_PLANE) THEN
  ASM_REWRITE_TAC[EUCLIDEAN_SPACE_INFINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->(real^2)layout#(idx->complex)->bool)->real`
      STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_VAL_OF_NE] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
      (tr_tensor_tropical_raw_obj (L:(S)layout,TT)) IN
    tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_LAWS_RAY_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
    (ASSUME `tr_tensor_tropical_ray tr_tensor_tropical_mode_strict
               (tr_tensor_tropical_raw_obj (L:(S)layout,TT)) IN
             tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J`)) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_MAP_RAY; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT; tr_tensor_tropical_raw;
    GSYM TR_TENSOR_TROPICAL_RAW_MAP_OBJ] THEN
  TRANS_TAC REAL_LE_TRANS `(u:(num->(real^2)layout#(idx->complex)->bool)->real)
    (tr_tensor_tropical_ray tr_tensor_tropical_mode_strict (tr_tensor_tropical_raw_obj
    (tr_tensor_tropical_raw_wires W)))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [tr_tensor_tropical_is_price]) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_LAWS_RAY_IN THEN
      REWRITE_TAC[tr_tensor_tropical_raw_map] THEN
      TRANS_TAC SUBSET_TRANS `IMAGE (p:S->real^2) (tr_tensor_layout_supp L)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; tr_tensor_layout_supp; IN_ELIM_THM;
                    TR_TENSOR_LAYOUT_REL_MAP; IN_IMAGE] THEN
        MESON_TAC[];
        ASM SET_TAC[]];
      MATCH_MP_TAC TR_TENSOR_TROPICAL_LAWS_RAY_IN THEN
      REWRITE_TAC[tr_tensor_tropical_raw_wires; tr_tensor_tropical_raw_pi;
        tr_tensor_tropical_raw_edge; GSYM tr_tensor_wires_layout] THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_LAWS_SUPP_WIRES];
      MATCH_MP_TAC TR_TENSOR_TROPICAL_TX_RAY_RES THEN
      ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT; TR_TENSOR_TROPICAL_RAW_WIRES_RAW;
        TR_TENSOR_TROPICAL_SIMULATION_RAW_MAP; tr_tensor_tropical_raw; tr_tensor_tropical_raw_map;
        tr_tensor_tropical_raw_wires; tr_tensor_tropical_raw_pi; tr_tensor_tropical_raw_edge;
        GSYM tr_tensor_wires_layout; GSYM tr_tensor_wires_tensor]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J':real^2->bool`;
                 `u:(num->(real^2)layout#(idx->complex)->bool)->real`;
                 `W:(real^2)wires`; `\x:real^2. x`]
    TR_TENSOR_TROPICAL_IS_PRICE_WIRES_MAP) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_ID] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_SRC_MEM; TR_TENSOR_TROPICAL_DST_MEM];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `c * tr_tensor_wires_cost dist (W:(real^2)wires)` THEN
  ASM_SMT_TAC[tr_tensor_wires_cost; SUM_LMUL; SUM_LE; TR_TENSOR_WIRES_VALID;
              REAL_MUL_ASSOC; REAL_LE_RMUL; TR_TENSOR_BITS_NONNEG; TR_TENSOR_TROPICAL_SRC_MEM;
              TR_TENSOR_TROPICAL_DST_MEM]);;

let TR_TENSOR_TROPICAL_LAWS_TPOW_NE = prove
 (`!(L:(S)layout) TT n.
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)))
        ==> ?x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n) /\
                ~(tr_tensor_tpow complex_ring TT n x = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixfun {j:num | j < n} (\j. x0:idx)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW;
    TR_TENSOR_TENSORS_COMPLEX; CPRODUCT_EQ_0; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]);;

let TR_TENSOR_TROPICAL_LAWS_VAL_TP_STEP = prove
 (`!(J:S->bool) w (p:S->real^2) c (L:(S)layout) TT C e.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        (!a b. a IN J /\ b IN J /\ p a = p b ==> a = b) /\ &0 <= c /\
        (!a b. a IN J /\ b IN J
               ==> tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict w a b
                   <= c * dist(p a,p b)) /\
        tr_tensor_layout_supp L SUBSET J /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        tr_tensor_tp dist (tr_tensor_layout_map L p) TT C /\ &0 < e
        ==> tr_tensor_tropical_val_of w L TT <=
            c * (C + e) +
            tr_tensor_tropical_charge tr_tensor_tropical_mode_strict J w * e`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o GEN_REWRITE_RULE I [tr_tensor_tp]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN
  SUBGOAL_THEN `0 < N + 1` MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`N + 1`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_short_supply] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `U:idx->idx->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_IS_PRICE_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`w:(num->(S)layout#(idx->complex)->bool)->real`;
                 `tr_tensor_layout_pow (L:(S)layout) n`;
                 `tr_tensor_tpow complex_ring (TT:idx->complex) n`;
                 `\x. vsum Is (\i. (U:idx->idx->complex) i x)`]
    TR_TENSOR_TROPICAL_LAWS_VAL_OF_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `c * ((C + e) * &n) + tr_tensor_tropical_charge
    tr_tensor_tropical_mode_strict (J:S->bool) (w:(num->(S)layout#(idx->complex)->bool)->real) * (e
    * &n)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_SUM_VAL THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_LAWS_TPOW_NE) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_VAL_SUPPLY; TR_TENSOR_LAYOUT_SUPP_POW;
                TR_TENSOR_LAYOUT_MAP_POW; TR_TENSOR_LAYOUT_REL_POW]]);;

let TR_TENSOR_TROPICAL_IS_PRICE_VAL_TP = prove
 (`!(J:S->bool) w (p:S->real^2) c (L:(S)layout) TT C.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w /\
        (!a b. a IN J /\ b IN J /\ p a = p b ==> a = b) /\ &0 <= c /\
        (!a b. a IN J /\ b IN J
               ==> tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict w a b
                   <= c * dist(p a,p b)) /\
        tr_tensor_layout_supp L SUBSET J /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        tr_tensor_tp dist (tr_tensor_layout_map L p) TT C
        ==> tr_tensor_tropical_val_of w L TT <= c * C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
  EXISTS_TAC `c + tr_tensor_tropical_charge tr_tensor_tropical_mode_strict (J:S->bool)
                    (w:(num->(S)layout#(idx->complex)->bool)->real)` THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`J:S->bool`; `w:(num->(S)layout#(idx->complex)->bool)->real`;
                 `p:S->real^2`; `c:real`; `L:(S)layout`; `TT:idx->complex`; `C:real`;
                 `inv(&k)`] TR_TENSOR_TROPICAL_LAWS_VAL_TP_STEP) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&k * (c * (C + inv(&k)) + tr_tensor_tropical_charge
    tr_tensor_tropical_mode_strict (J:S->bool) (w:(num->(S)layout#(idx->complex)->bool)->real) *
    inv(&k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < &k` THEN CONV_TAC REAL_FIELD]);;
