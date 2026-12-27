(* ========================================================================= *)
(* No fork from crossing. With stretch (inserting intermediate sites, with   *)
(* joint convexity: TR_SCHANUEL_TENSOR_PRICE_STRETCH) and the metric         *)
(* crossing inequality (RH_TENSOR_RATE_CROSSING_CROSSING), intermediate      *)
(* points are unique up to distance zero (a discrete random walk argument);  *)
(* hence joint convexity holds along existing intermediate points, the wire  *)
(* laws hold for all prices, and the geometry laws of                        *)
(* Tensor/tr_schanuel_cube_geodesic.ml hold.                                 *)
(*                                                                           *)
(*   RH_TENSOR_RATE_CROSSING_BETWEEN   betweenness from two distance bounds  *)
(*   RH_TENSOR_RATE_CROSSING_SPAN      stretch, with every site of t between *)
(*                                     the images of its two retractions     *)
(*   RH_TENSOR_RATE_CROSSING_NO_FORK   two points between x and y at the     *)
(*                                     same ratio are at distance zero       *)
(*   RH_TENSOR_RATE_CROSSING_JOINT     joint convexity along intermediate    *)
(*                                     points                                *)
(*   RH_TENSOR_RATE_CROSSING_WIRES     the wire laws of the distance of a    *)
(*                                     price                                 *)
(*   RH_TENSOR_RATE_CROSSING_GEOMETRY  the geometry laws                     *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_geodesic.ml and                         *)
(* Tensor/tr_schanuel_tensor_price_extension.ml;                             *)
(* Tensor/tr_tensor_wire_geometry_defs.ml).                                  *)
(* - A price is p with tr_schanuel_tensor_price_is_price k p, for a field k; *)
(*   its distance is tr_schanuel_tensor_price_price_d k p; betweenness is    *)
(*   tr_tensor_wire_geometry_between; the ratio is a real r with             *)
(*   0 <= r <= 1 (t names site sets here).                                   *)
(* - RH_TENSOR_RATE_CROSSING_SPAN: as in TR_SCHANUEL_TENSOR_PRICE_STRETCH,   *)
(*   the sites are a finite nonempty site set s of S and a finite nonempty   *)
(*   site set t of T: i maps s into t, f and g map t into s,                 *)
(*   f (i a) = a = g (i a) on s; that q pulls back to p along i is           *)
(*   q (tr_schanuel_tensor_price_obj_map k i x) = p x for the objects x      *)
(*   supported in s, the convexity bound is for the objects supported in t,  *)
(*   and the betweenness for the sites z of t.                               *)
(* - RH_TENSOR_RATE_CROSSING_NO_FORK is stated for all prices: the site type *)
(*   need not be finite (only finitely many sites are involved).             *)
(* - RH_TENSOR_RATE_CROSSING_JOINT: the price pulled back along c, at x, is  *)
(*   p (tr_schanuel_tensor_price_obj_map k c x), for the objects x on S.     *)
(* - RH_TENSOR_RATE_CROSSING_WIRES: the wire laws are                        *)
(*   tr_tensor_wire_geometry_wire_laws (:S)                                  *)
(*   (tr_schanuel_tensor_price_price_d k p).                                 *)
(* - RH_TENSOR_RATE_CROSSING_GEOMETRY: the geometry laws are                 *)
(*   tr_schanuel_cube_geodesic_geometry k (:S) (:T), for all types S, T.     *)
(* Proofs. The lemmas of the random walk argument are                        *)
(* RH_TENSOR_RATE_NO_FORK_SHIFT, _NO_FORK_ADVANCE and _NO_FORK_WALK. The     *)
(* induction of _NO_FORK_WALK runs on one infinite site type, stretching     *)
(* onto fresh sites outside a finite site set; RH_TENSOR_RATE_NO_FORK_INF is *)
(* the statement for an infinite site type, and                              *)
(* RH_TENSOR_RATE_CROSSING_NO_FORK for any S pulls the price back to S+num.  *)
(* RH_TENSOR_RATE_CROSSING_JOINT stretches onto T+S over the finite support  *)
(* of the object. RH_TENSOR_RATE_NO_FORK_EDGE_SUPP is a lemma on the edge    *)
(* objects (their supports); the distances of a stretched price are compared *)
(* by TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON and TR_SCHANUEL_CUBE_GEODESIC_D_LE.*)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_distance.ml";;
needs "RH/rh_tensor_rate_crossing.ml";;
needs "Tensor/tr_schanuel_tensor_price_extension.ml";;
needs "Tensor/tr_schanuel_cube_geodesic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_CROSSING_BETWEEN = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y z r.
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_d k p x z <=
        r * tr_schanuel_tensor_price_price_d k p x y /\
        tr_schanuel_tensor_price_price_d k p z y <=
        (&1 - r) * tr_schanuel_tensor_price_price_d k p x y
        ==> tr_tensor_wire_geometry_between
              (tr_schanuel_tensor_price_price_d k p) x y z r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_between] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE]);;

let RH_TENSOR_RATE_NO_FORK_EDGE_SUPP = prove
 (`!(k:A ring) (a:S) b (s:S->bool).
        a IN s /\ b IN s
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2)) IN
            tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a b (ixnums 2))) SUBSET s`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_MASK_EDGE_SUPP;
    TR_BASIC_FINITE_IXNUMS]);;

let RH_TENSOR_RATE_CROSSING_SPAN = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (s:S->bool) (t:T->bool)
    (i:S->T) (f:T->S) (g:T->S) (r:real).
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!a. a IN s ==> i a IN t) /\
        (!b. b IN t ==> f b IN s /\ g b IN s) /\
        (!a. a IN s ==> f (i a) = a /\ g (i a) = a) /\
        &0 <= r /\ r <= &1
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q (tr_schanuel_tensor_price_obj_map k i x) = p x) /\
                (!x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET t
                     ==> q x <=
                         (&1 - r) * p (tr_schanuel_tensor_price_obj_map k f x) +
                         r * p (tr_schanuel_tensor_price_obj_map k g x)) /\
                (!z. z IN t
                     ==> tr_tensor_wire_geometry_between
                           (tr_schanuel_tensor_price_price_d k q)
                           (i (f z)) (i (g z)) z r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_STRETCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:(T)layout#(idx->A)->real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th)))
   [TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON; TR_SCHANUEL_CUBE_GEODESIC_D_LE] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_BETWEEN; RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF]);;

let RH_TENSOR_RATE_NO_FORK_SHIFT = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y z z' w w' h.
        field k /\ tr_schanuel_tensor_price_is_price k p /\ &0 < h /\
        tr_schanuel_tensor_price_price_d k p x z + h +
        tr_schanuel_tensor_price_price_d k p z' y =
        tr_schanuel_tensor_price_price_d k p x y /\
        tr_schanuel_tensor_price_price_d k p x w + h +
        tr_schanuel_tensor_price_price_d k p w' y =
        tr_schanuel_tensor_price_price_d k p x y /\
        tr_schanuel_tensor_price_price_d k p z z' = h /\
        tr_schanuel_tensor_price_price_d k p w w' = h
        ==> &2 * tr_schanuel_tensor_price_price_d k p z w <=
            tr_schanuel_tensor_price_price_d k p z' w +
            tr_schanuel_tensor_price_price_d k p z w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`] RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`] TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sym") THEN DISCH_THEN(LABEL_TAC "self") THEN
  ABBREV_TAC `D = tr_schanuel_tensor_price_price_d (k:A ring) (p:(S)layout#(idx->A)->real)` THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_LOG_PRICE_LE_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `c = (D (z:S) (w':S) - D z' w) / &2 / h` THEN
  SUBGOAL_THEN `c * h = (D (z:S) (w':S) - D z' w) / &2` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ABBREV_TAC `eta_r = e / &2 / h` THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r * h = e / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eta_r" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `t = &2 * abs c + inv(&2 * eta_r) + &1` THEN
  SUBGOAL_THEN `&0 < t /\ &2 * c < t /\ --(&2 * c) < t /\ &1 < &2 * eta_r * t`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv(&2 * eta_r) /\ &2 * eta_r * inv(&2 * eta_r) = &1 /\
                  &0 <= eta_r * abs c` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < eta_r` THEN CONV_TAC REAL_FIELD;
        ASM_SMT_TAC[REAL_LE_MUL]];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_ADD_LDISTRIB];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(t pow 2 + &1 pow 2 + &2 * t * c) <= t + c + eta_r /\
                sqrt(t pow 2 + &1 pow 2 - &2 * t * c) <= t - c + eta_r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `c + eta_r` REAL_LE_POW_2) THEN MP_TAC(SPEC `eta_r - c` REAL_LE_POW_2) THEN
    ASM_SMT_TAC[REAL_LE_LSQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t * (t + &2 * c) /\ &0 < t * (t - &2 * c)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `x:S`; `y:S`; `z:S`; `w:S`;
                 `t:real`; `&1`; `&2 * t * c`; `z:S`; `z':S`; `w:S`; `w':S`]
    RH_TENSOR_RATE_CROSSING_CROSSING) THEN
  REWRITE_TAC[rh_tensor_rate_crossing_cost;
    ASSUME `tr_schanuel_tensor_price_price_d (k:A ring) (p:(S)layout#(idx->A)->real) = D`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "self" (fun th -> REWRITE_TAC[SPEC `w:S` th]) THEN
  REWRITE_TAC[ASSUME `D (z:S) (z':S) = h:real`; ASSUME `D (w:S) (w':S) = h:real`] THEN
  SUBGOAL_THEN
   `t * (D (x:S) (z:S) + h + D (z':S) (y:S)) = t * D x y /\
    t * (D x (w:S) + h + D (w':S) y) = t * D x y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt(t pow 2 + &1 pow 2 + &2 * t * c) * h <= (t + c + eta_r) * h /\
    sqrt(t pow 2 + &1 pow 2 - &2 * t * c) * h <= (t - c + eta_r) * h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_NO_FORK_ADVANCE = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (Fs:T->bool) x y z n a h.
        field k /\ tr_schanuel_tensor_price_is_price k p /\ FINITE Fs /\
        x IN Fs /\ y IN Fs /\ z IN Fs /\ ~(n IN Fs) /\ &0 <= a /\ &0 < h /\
        tr_schanuel_tensor_price_price_d k p x z + (a + h) =
        tr_schanuel_tensor_price_price_d k p x y /\
        tr_schanuel_tensor_price_price_d k p z y = a + h
        ==> ?q. tr_schanuel_tensor_price_is_price k q /\
                (!u v. u IN Fs /\ v IN Fs
                       ==> tr_schanuel_tensor_price_price_d k q u v =
                           tr_schanuel_tensor_price_price_d k p u v) /\
                tr_schanuel_tensor_price_price_d k q z n = h /\
                tr_schanuel_tensor_price_price_d k q x n + a =
                tr_schanuel_tensor_price_price_d k q x y /\
                tr_schanuel_tensor_price_price_d k q n y = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `Fs:T->bool`;
                 `(n:T) INSERT Fs`; `\u:T. u`; `\u:T. if u = n then z else u`;
                 `\u:T. if u = n then y else u`; `h / (a + h)`]
    RH_TENSOR_RATE_CROSSING_SPAN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; REAL_LE_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T)layout#(idx->A)->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "btw"))))) THEN
  EXISTS_TAC `q:(T)layout#(idx->A)->real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON)) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "btw" (MP_TAC o SPEC `n:T`) THEN
  ASM_SIMP_TAC[IN_INSERT; tr_tensor_wire_geometry_between] THEN
  SUBGOAL_THEN `h / (a + h) * (a + h) = h /\ (&1 - h / (a + h)) * (a + h) = a`
    (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 <= a` THEN UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`; `x:T`; `n:T`; `y:T`]
    RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T)layout#(idx->A)->real`; `x:T`; `z:T`; `n:T`]
    RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE) THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let RH_TENSOR_RATE_NO_FORK_WALK = prove
 (`!h. &0 < h
       ==> !n i j (k:A ring) (p:(T)layout#(idx->A)->real) (Fs:T->bool) x y z w.
             INFINITE (:T) /\ field k /\ tr_schanuel_tensor_price_is_price k p /\
             FINITE Fs /\ x IN Fs /\ y IN Fs /\ z IN Fs /\ w IN Fs /\ i + j <= n /\
             tr_schanuel_tensor_price_price_d k p x z + &i * h =
             tr_schanuel_tensor_price_price_d k p x y /\
             tr_schanuel_tensor_price_price_d k p z y = &i * h /\
             tr_schanuel_tensor_price_price_d k p x w + &j * h =
             tr_schanuel_tensor_price_price_d k p x y /\
             tr_schanuel_tensor_price_price_d k p w y = &j * h
             ==> tr_schanuel_tensor_price_price_d k p z w pow 2 <=
                 (&i * h - &j * h) pow 2 + (&i + &j) * h pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i j (k:A ring) (p:(T)layout#(idx->A)->real) (y:T) z w.
        field k /\ tr_schanuel_tensor_price_is_price k p /\ (i = 0 \/ j = 0) /\
        tr_schanuel_tensor_price_price_d k p z y = &i * h /\
        tr_schanuel_tensor_price_price_d k p w y = &j * h
        ==> tr_schanuel_tensor_price_price_d k p z w pow 2 <=
            (&i * h - &j * h) pow 2 + (&i + &j) * h pow 2`
  (LABEL_TAC "base") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `z:T`; `y:T`; `w:T`]
      RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `z:T`; `w:T`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `y:T`; `w:T`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (&i + &j) * h pow 2` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&i * h + &j * h) pow 2` THEN
    ASM_SMT_TAC[REAL_POW_LE2];
    ALL_TAC] THEN
  INDUCT_TAC THENL [ALL_TAC; POP_ASSUM(LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (ASM_CASES_TAC `i = 0 \/ j = 0` THENL
    [USE_THEN "base" MATCH_MP_TAC THEN EXISTS_TAC `y:T` THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM]) THEN
  TRY ASM_ARITH_TAC THEN
  SUBGOAL_THEN `?i':num. i = SUC i'` (X_CHOOSE_THEN `i':num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `?j':num. j = SUC j'` (X_CHOOSE_THEN `j':num` SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_SUC]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  SUBGOAL_THEN `&0 <= &i' * h /\ &0 <= &j' * h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n1:T. ~(n1 IN Fs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE; FINITE_SUBSET; SUBSET; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `Fs:T->bool`; `x:T`; `y:T`;
                 `z:T`; `n1:T`; `&i' * h`; `h:real`] RH_TENSOR_RATE_NO_FORK_ADVANCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(T)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?n2:T. ~(n2 IN n1 INSERT Fs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE; FINITE_SUBSET; SUBSET; IN_UNIV; FINITE_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q1:(T)layout#(idx->A)->real`; `(n1:T) INSERT Fs`; `x:T`;
                 `y:T`; `w:T`; `n2:T`; `&j' * h`; `h:real`]
    RH_TENSOR_RATE_NO_FORK_ADVANCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; IN_INSERT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:(T)layout#(idx->A)->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_d (k:A ring) (q2:(T)layout#(idx->A)->real) x y =
    tr_schanuel_tensor_price_price_d k (p:(T)layout#(idx->A)->real) x y /\
    tr_schanuel_tensor_price_price_d k q2 x z = tr_schanuel_tensor_price_price_d k p x z /\
    tr_schanuel_tensor_price_price_d k q2 x w = tr_schanuel_tensor_price_price_d k p x w /\
    tr_schanuel_tensor_price_price_d k q2 w y = tr_schanuel_tensor_price_price_d k p w y /\
    tr_schanuel_tensor_price_price_d k q2 z y = tr_schanuel_tensor_price_price_d k p z y /\
    tr_schanuel_tensor_price_price_d k q2 z w = tr_schanuel_tensor_price_price_d k p z w /\
    tr_schanuel_tensor_price_price_d k q2 z n1 = h /\
    tr_schanuel_tensor_price_price_d k q2 x n1 + &i' * h =
    tr_schanuel_tensor_price_price_d k p x y /\
    tr_schanuel_tensor_price_price_d k q2 n1 y = &i' * h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  REMOVE_THEN "ih" (fun ih ->
    MP_TAC(SPECL [`i':num`; `SUC j'`; `k:A ring`; `q2:(T)layout#(idx->A)->real`;
                  `(n2:T) INSERT (n1:T) INSERT Fs`; `x:T`; `y:T`; `n1:T`; `w:T`] ih) THEN
    MP_TAC(SPECL [`SUC i'`; `j':num`; `k:A ring`; `q2:(T)layout#(idx->A)->real`;
                  `(n2:T) INSERT (n1:T) INSERT Fs`; `x:T`; `y:T`; `z:T`; `n2:T`] ih)) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; GSYM REAL_OF_NUM_SUC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q2:(T)layout#(idx->A)->real`; `x:T`; `y:T`; `z:T`;
                 `n1:T`; `w:T`; `n2:T`; `h:real`] RH_TENSOR_RATE_NO_FORK_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `z:T`; `w:T`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `((tr_schanuel_tensor_price_price_d (k:A ring)
    (q2:(T)layout#(idx->A)->real) n1 w + tr_schanuel_tensor_price_price_d k q2 z n2) / &2) pow 2`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC
     `tr_schanuel_tensor_price_price_d (k:A ring) (q2:(T)layout#(idx->A)->real) n1 w -
      tr_schanuel_tensor_price_price_d k q2 z n2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC]);;

let RH_TENSOR_RATE_NO_FORK_INF = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) x y z w r.
        INFINITE (:T) /\ field k /\ tr_schanuel_tensor_price_is_price k p /\
        tr_tensor_wire_geometry_between
          (tr_schanuel_tensor_price_price_d k p) x y z r /\
        tr_tensor_wire_geometry_between
          (tr_schanuel_tensor_price_price_d k p) x y w r
        ==> tr_schanuel_tensor_price_price_d k p z w = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_between] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(&0 < a) ==> a = &0`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < tr_schanuel_tensor_price_price_d (k:A ring)
                  (p:(T)layout#(idx->A)->real) z y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `z:T`; `y:T`; `w:T`]
      RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `y:T`; `w:T`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_d (k:A ring) (p:(T)layout#(idx->A)->real) x z +
    tr_schanuel_tensor_price_price_d k p z y = tr_schanuel_tensor_price_price_d k p x y /\
    tr_schanuel_tensor_price_price_d k p x w + tr_schanuel_tensor_price_price_d k p z y =
    tr_schanuel_tensor_price_price_d k p x y /\
    tr_schanuel_tensor_price_price_d k p w y = tr_schanuel_tensor_price_price_d k p z y`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (can (find_term ((=) `r:real`)) o concl))) THEN
  ABBREV_TAC `dzw = tr_schanuel_tensor_price_price_d (k:A ring)
                      (p:(T)layout#(idx->A)->real) z w` THEN
  ABBREV_TAC `dzy = tr_schanuel_tensor_price_price_d (k:A ring)
                      (p:(T)layout#(idx->A)->real) z y` THEN
  MP_TAC(SPEC `(&2 * dzy pow 2) / dzw pow 2` REAL_ARCH_LT) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LT_DIV; REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * dzy pow 2 < &n * dzw pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `(&2 * dzy pow 2) / dzw pow 2 < &n` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `h = dzy / &n` THEN
  SUBGOAL_THEN `&0 < h /\ &n * h = dzy` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nh")) THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(n:num) + n`; `n:num`; `n:num`; `k:A ring`;
    `p:(T)layout#(idx->A)->real`; `{x:T,y,z,w}`; `x:T`; `y:T`; `z:T`; `w:T`]
    (MP (SPEC `h:real` RH_TENSOR_RATE_NO_FORK_WALK) (ASSUME `&0 < h`))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `dzw pow 2 <= &2 * &n * h pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&n * dzw pow 2 <= &n * (&2 * &n * h pow 2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&n * (&2 * &n * h pow 2) = &2 * dzy pow 2` SUBST1_TAC THENL
   [REMOVE_THEN "nh" (SUBST1_TAC o SYM) THEN CONV_TAC REAL_RING;
    ASM_REAL_ARITH_TAC]);;

let RH_TENSOR_RATE_NO_FORK_INF_SUM = prove
 (`INFINITE (:S+num)`,
  MATCH_MP_TAC INFINITE_SUPERSET THEN EXISTS_TAC `IMAGE (INR:num->S+num) (:num)` THEN
  ASM_SMT_TAC[INFINITE_IMAGE_INJ; num_INFINITE]);;

let RH_TENSOR_RATE_CROSSING_NO_FORK = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x y z w r.
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        tr_tensor_wire_geometry_between
          (tr_schanuel_tensor_price_price_d k p) x y z r /\
        tr_tensor_wire_geometry_between
          (tr_schanuel_tensor_price_price_d k p) x y w r
        ==> tr_schanuel_tensor_price_price_d k p z w = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_between] THEN STRIP_TAC THEN
  ABBREV_TAC `rr = \u:S+num. if (?a. u = INL a) then OUTL u else (x:S)` THEN
  ABBREV_TAC `q = tr_schanuel_tensor_price_price_pull (k:A ring)
                    (p:(S)layout#(idx->A)->real) (rr:S+num->S)` THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(S+num)layout#(idx->A)->real`; `INL x:S+num`;
                 `INL y:S+num`; `INL z:S+num`; `INL w:S+num`; `r:real`]
    RH_TENSOR_RATE_NO_FORK_INF) THEN
  ASM_SMT_TAC[tr_tensor_wire_geometry_between; RH_TENSOR_RATE_NO_FORK_INF_SUM;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; OUTL]);;

let RH_TENSOR_RATE_CROSSING_JOINT = prove
 (`!(k:A ring) (p:(T)layout#(idx->A)->real) (a:S->T) (b:S->T) (c:S->T) r x.
        field k /\ tr_schanuel_tensor_price_is_price k p /\
        &0 <= r /\ r <= &1 /\
        (!i. tr_tensor_wire_geometry_between
               (tr_schanuel_tensor_price_price_d k p) (a i) (b i) (c i) r) /\
        x IN tr_schanuel_tensor_price_obj k
        ==> p (tr_schanuel_tensor_price_obj_map k c x) <=
            (&1 - r) * p (tr_schanuel_tensor_price_obj_map k a x) +
            r * p (tr_schanuel_tensor_price_obj_map k b x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `tr_schanuel_tensor_price_obj_supp (k:A ring)
                   (x:(S)layout#(idx->A)) = {}` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (FST (x:(S)layout#(idx->A))) =
                tr_schanuel_tensor_price_obj_supp (k:A ring) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC `sx = tr_schanuel_tensor_price_obj_supp (k:A ring) (x:(S)layout#(idx->A))` THEN
  SUBGOAL_THEN `FINITE (sx:S->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_FINITE_SUPP]; ALL_TAC] THEN
  ABBREV_TAC `A0 = IMAGE (a:S->T) sx UNION IMAGE (b:S->T) sx UNION IMAGE (c:S->T) sx` THEN
  ABBREV_TAC `f = \u:T+S. if (?v. u = INR v) then (a:S->T) (OUTR u) else OUTL u` THEN
  ABBREV_TAC `g = \u:T+S. if (?v. u = INR v) then (b:S->T) (OUTR u) else OUTL u` THEN
  SUBGOAL_THEN `(!v. (f:T+S->T) (INL v) = v) /\ (!v. f (INR v) = (a:S->T) v) /\
                (!v. (g:T+S->T) (INL v) = v) /\ (!v. g (INR v) = (b:S->T) v)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[OUTL; OUTR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(T)layout#(idx->A)->real`; `A0:T->bool`;
                 `IMAGE (INL:T->T+S) A0 UNION IMAGE (INR:S->T+S) sx`;
                 `INL:T->T+S`; `f:T+S->T`; `g:T+S->T`; `r:real`]
    RH_TENSOR_RATE_CROSSING_SPAN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; FINITE_IMAGE; IMAGE_EQ_EMPTY; EMPTY_UNION; IN_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(T+S)layout#(idx->A)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pullq")
      (CONJUNCTS_THEN2 (LABEL_TAC "cvx") (LABEL_TAC "btw"))))) THEN
  USE_THEN "pullq" (ASSUME_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] TR_SCHANUEL_CUBE_GEODESIC_D_PULL_ON)) THEN
  SUBGOAL_THEN
   `!v:S. v IN sx
          ==> tr_schanuel_tensor_price_price_d (k:A ring)
                (q:(T+S)layout#(idx->A)->real) (INL ((c:S->T) v)) (INR v) = &0`
  (LABEL_TAC "zero") THENL
   [X_GEN_TAC `v:S` THEN ASM_SMT_TAC[RH_TENSOR_RATE_CROSSING_NO_FORK;
     tr_tensor_wire_geometry_between; IN_IMAGE];
    ALL_TAC] THEN
  REMOVE_THEN "pullq" (MP_TAC o SPEC
   `tr_schanuel_tensor_price_obj_map (k:A ring) (c:S->T) x`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP] THEN
  ANTS_TAC THENL [EXPAND_TAC "A0" THEN SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(T+S)layout#(idx->A)->real`; `x:(S)layout#(idx->A)`;
                 `sx:S->bool`; `\s:S. INL ((c:S->T) s):T+S`; `INR:S->T+S`]
    TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE) THEN
  ASM_SIMP_TAC[SUBSET_REFL; SUM_EQ_0] THEN
  REMOVE_THEN "cvx" (MP_TAC o SPEC
   `tr_schanuel_tensor_price_obj_map (k:A ring) (INR:S->T+S) x`) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; ETA_AX] THEN
  ANTS_TAC THENL [SET_TAC[]; REAL_ARITH_TAC]);;

let RH_TENSOR_RATE_CROSSING_WIRES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        field k /\ tr_schanuel_tensor_price_is_price k p
        ==> tr_tensor_wire_geometry_wire_laws (:S)
              (tr_schanuel_tensor_price_price_d k p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
              IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_PLACEMENT_METRIC_D_SELF];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM];
    ASM_SMT_TAC[RH_TENSOR_RATE_PLACEMENT_METRIC_TRIANGLE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                   `\i:bool. if i then (a:S) else a'`; `\i:bool. if i then (b:S) else b'`;
                   `\i:bool. if i then (z:S) else z'`; `t:real`;
                   `tr_schanuel_tensor_price_raw_obj (k:A ring)
                      (tr_schanuel_tensor_price_raw_edge k T F (ixnums 2))`]
      RH_TENSOR_RATE_CROSSING_JOINT) THEN
    REWRITE_TAC[TR_SCHANUEL_CUBE_GEODESIC_EDGE_MAP;
                GSYM tr_schanuel_tensor_price_price_d;
                TR_SCHANUEL_TENSOR_PRICE_BASIC_EDGE_OBJ_IN] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[rh_tensor_rate_crossing_cost; RH_TENSOR_RATE_CROSSING_CROSSING]]);;

let RH_TENSOR_RATE_CROSSING_GEOMETRY = prove
 (`!k:A ring. field k ==> tr_schanuel_cube_geodesic_geometry k (:S) (:T)`,
  ASM_SIMP_TAC[tr_schanuel_cube_geodesic_geometry; RH_TENSOR_RATE_CROSSING_WIRES;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_COMPACT; TR_SCHANUEL_TENSOR_PRICE_STRETCH]);;
