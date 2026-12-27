(* ========================================================================= *)
(* The block obstruction. If in modular mode prices realizing the plane are  *)
(* available (tr_tensor_tropical_wire_family at the Euclidean distances of   *)
(* any finite point configuration), then fixed-alphabet block discounts at   *)
(* every precision and entropy would give a modular transaction comparing a  *)
(* product of wires to a strictly cheaper basket of wires; this              *)
(* contradiction is the block obstruction, TR_TENSOR_TROPICAL_OBSTRUCTION.   *)
(*                                                                           *)
(* Encoding (as in Tensor/tr_tensor_tropical_laws.ml and                     *)
(* Tensor/tr_tensor_robust_block_spec.ml).                                   *)
(* - The block obstruction is the consequent of                              *)
(*   TR_TENSOR_TROPICAL_OBSTRUCTION, written out with                        *)
(*   tr_tensor_block_discount (Tensor/tr_tensor_robust_block_spec.ml).       *)
(* - The proof works at a site type I (any infinite type: the finite site    *)
(*   set of the proof, from TR_TENSOR_TROPICAL_FINITE_SITES, is a finite set *)
(*   of I).                                                                  *)
(* - The hypothesis on the plane quantifies over the finite nonempty sets    *)
(*   J:I->bool and the maps p:I->real^2, with                                *)
(*   tr_tensor_tropical_wire_family tr_tensor_tropical_mode_mod J d at the   *)
(*   distances d a b = dist(p a,p b).                                        *)
(* - The theorem is a schema in the type I (which occurs only in the         *)
(*   hypotheses); users choose I.                                            *)
(* - The lemmas TR_TENSOR_TROPICAL_BLK_... are internal: they are used only  *)
(*   in the proof of TR_TENSOR_TROPICAL_OBSTRUCTION (the budget and the      *)
(*   alphabet are basket data written out in the statements, the model is    *)
(*   the finite site set J with the maps q, r of                             *)
(*   TR_TENSOR_TROPICAL_FINITE_SITES, the target and the block are explicit  *)
(*   raws).                                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_tropical_laws.ml";;
needs "Tensor/tr_tensor_robust_block_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_TENSOR_TROPICAL_BLK_EXISTS_ONE = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_tropical_raw r /\
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj r)
          tr_tensor_tropical_mode_mod
        ==> ?x. x IN tr_tensor_layout_fmt (FST r) /\ SND r x = Cx(&1)`,
  REWRITE_TAC[TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ; tr_tensor_tropical_raw] THEN
  MESON_TAC[]);;

let TR_TENSOR_TROPICAL_BLK_NONNEG_OF_TP = prove
 (`!(J:S->bool) (q:S->real^2) (L:(S)layout) TT c.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        tr_tensor_layout_supp L SUBSET J /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0))) /\
        tr_tensor_tp dist (tr_tensor_layout_map L q) TT c
        ==> &0 <= c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`J:S->bool`; `(\x. &0):(num->(S)layout#(idx->complex)->bool)->real`;
    `q:S->real^2`; `&1`; `L:(S)layout`; `TT:idx->complex`; `c:real`]
    TR_TENSOR_TROPICAL_IS_PRICE_VAL_TP) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_ZERO; tr_tensor_tropical_dist_of;
              tr_tensor_tropical_val_of; DIST_POS_LE]);;

let TR_TENSOR_TROPICAL_BLK_NORM_ONE_SUB = prove
 (`!n d. 0 < n
         ==> inv(&2 pow n) < norm(Cx(&1) - Cx(&2) pow n * Cx(real_of_int d))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&2 <= &2 pow n` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2 pow n) < &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2];
    ALL_TAC] THEN
  DISJ_CASES_TAC(INT_ARITH `d:int <= &0 \/ &1 <= d`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_le; int_of_num_th]) THENL
   [SUBGOAL_THEN `&0 <= &2 pow n * --real_of_int d` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&2 pow n * &1 <= &2 pow n * real_of_int d` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
      ASM_REAL_ARITH_TAC]]);;

let TR_TENSOR_TROPICAL_BLK_RAW_WIRES = prove
 (`!W:(S)wires.
        FST (tr_tensor_tropical_raw_wires W) = tr_tensor_wires_layout W /\
        SND (tr_tensor_tropical_raw_wires W) =
          tr_tensor_wires_tensor complex_ring W`,
  REWRITE_TAC[tr_tensor_tropical_raw_wires; tr_tensor_tropical_raw_pi;
              tr_tensor_tropical_raw_edge; tr_tensor_wires_layout;
              tr_tensor_wires_tensor]);;

let TR_TENSOR_TROPICAL_BLK_TARGET = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r.
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x)
        ==> tr_tensor_layout_supp
              (FST (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W)))
            SUBSET J /\
            tr_tensor_layout_map
              (FST (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W)))
              q = tr_tensor_wires_layout W /\
            tr_tensor_layout_fmt
              (FST (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W))) =
            tr_tensor_wires_index W /\
            SND (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W)) =
            tr_tensor_wires_tensor complex_ring W /\
            tr_tensor_tropical_raw
              (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W)) /\
            tr_tensor_tropical_obj_allowed
              (tr_tensor_tropical_raw_obj
                (tr_tensor_tropical_raw_map r (tr_tensor_tropical_raw_wires W)))
              tr_tensor_tropical_mode_mod`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_raw_map; TR_TENSOR_TROPICAL_BLK_RAW_WIRES] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_SUPP_MAP] THEN
    MP_TAC(ISPEC `W:(real^2)wires` TR_TENSOR_TROPICAL_LAWS_SUPP_WIRES) THEN
    ASM SET_TAC[];
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_MAP_COMP))] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_ID; TR_TENSOR_LAYOUT_MAP_CONGR;
                TR_TENSOR_TROPICAL_LAWS_SUPP_WIRES];
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_WIRES_FMT_LAYOUT];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_WIRES_RAW; tr_tensor_tropical_raw;
                TR_TENSOR_TROPICAL_BLK_RAW_WIRES; TR_TENSOR_LAYOUT_REL_MAP];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_WIRES_ALLOWED; TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ;
                TR_TENSOR_TROPICAL_BLK_RAW_WIRES; TR_TENSOR_LAYOUT_REL_MAP]]);;

let TR_TENSOR_TROPICAL_BLK_IXNUMS_2 = prove
 (`FINITE (ixnums 2) /\ ~(ixnums 2 = {})`,
  ACCEPT_TAC TR_TENSOR_TROPICAL_LAWS_IXNUMS2);;

let TR_TENSOR_TROPICAL_BLK_BUDGET_BASKET = prove
 (`!m (J:I->bool) (q:I->real^2) P.
        FINITE J /\ (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\ &0 < P
        ==> tr_tensor_tropical_basket m
              {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
              (\x. tr_tensor_tropical_raw_obj
                     (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
              (\x. dist(q (FST x),q (SND x)) / P) /\
            (!x. x IN {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
                 ==> tr_tensor_layout_supp
                       (FST (tr_tensor_tropical_raw_obj
                         (tr_tensor_tropical_raw_edge (FST x) (SND x)
                            (ixnums 2)))) SUBSET J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_basket; FORALL_PAIR_THM; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(J:I->bool) CROSS J` THEN
    ASM_SMT_TAC[FINITE_CROSS; IN_CROSS];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_IN; TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
                TR_TENSOR_TROPICAL_BLK_IXNUMS_2; TR_TENSOR_TROPICAL_RAW_EDGE_ALLOWED;
                REAL_LT_DIV; DIST_POS_LT];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ; tr_tensor_tropical_raw_edge;
      TR_TENSOR_TROPICAL_LAWS_SUPP_WIRE; TR_TENSOR_TROPICAL_BLK_IXNUMS_2]]);;

let TR_TENSOR_TROPICAL_BLK_EDGE_PRICE = prove
 (`!m (J:I->bool) v a b.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on m J,tr_tensor_tropical_traj_one,
           tr_tensor_tropical_traj_mul,tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx m) v /\
        a IN J /\ b IN J
        ==> v (tr_tensor_tropical_ray m
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_edge a b (ixnums 2)))) =
            tr_tensor_tropical_dist_of m v a b`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_EDGE; TR_TENSOR_TROPICAL_BLK_IXNUMS_2;
              TR_TENSOR_TROPICAL_BITS_FIN_TWO]);;

let TR_TENSOR_TROPICAL_BLK_BUDGET_PRICE = prove
 (`!(J:I->bool) (q:I->real^2) P v.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\ &0 < P /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_mod) v /\
        (!a b. a IN J /\ b IN J
               ==> tr_tensor_tropical_dist_of tr_tensor_tropical_mode_mod v a b =
                   dist(q a,q b))
        ==> v (tr_tensor_tropical_basket_traj
                 {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
                 (\x. tr_tensor_tropical_raw_obj
                        (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
                 (\x. dist(q (FST x),q (SND x)) / P)) <= P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`; `J:I->bool`; `q:I->real^2`;
                 `P:real`] TR_TENSOR_TROPICAL_BLK_BUDGET_BASKET) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_PRICE_LE; TR_TENSOR_TROPICAL_BLK_EDGE_PRICE;
              REAL_DIV_RMUL]);;

let TR_TENSOR_TROPICAL_BLK_DIST_LE_BUDGET = prove
 (`!(J:I->bool) (q:I->real^2) P w.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\ &0 < P /\
        tr_tensor_tropical_is_price
          (tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict J,
           tr_tensor_tropical_traj_one,tr_tensor_tropical_traj_mul,
           tr_tensor_tropical_traj_sup)
          (tr_tensor_tropical_tx tr_tensor_tropical_mode_strict) w
        ==> !a b. a IN J /\ b IN J
                  ==> tr_tensor_tropical_dist_of tr_tensor_tropical_mode_strict
                        w a b <=
                      w (tr_tensor_tropical_basket_traj
                           {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
                           (\x. tr_tensor_tropical_raw_obj
                                  (tr_tensor_tropical_raw_edge (FST x) (SND x)
                                     (ixnums 2)))
                           (\x. dist(q (FST x),q (SND x)) / P)) / P *
                      dist(q a,q b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  UNDISCH_THEN
   `!a b:I. a IN J /\ b IN J /\ (q:I->real^2) a = q b ==> a = b`
   (fun qinj ->
  ASM_CASES_TAC `a:I = b` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[DIST_REFL; REAL_MUL_RZERO] THEN
    MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J:I->bool`;
                   `w:(num->(I)layout#(idx->complex)->bool)->real`]
      TR_TENSOR_TROPICAL_IS_PRICE_WIRE_LAWS) THEN
    ASM_SIMP_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
      REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J:I->bool`; `q:I->real^2`;
                 `P:real`] TR_TENSOR_TROPICAL_BLK_BUDGET_BASKET) THEN
  ASM_REWRITE_TAC[qinj]) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_tropical_mode_strict`; `J:I->bool`;
    `{x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}`;
    `\x:I#I. tr_tensor_tropical_raw_obj
               (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2))`;
    `\x:I#I. dist(q (FST x):real^2,q (SND x)) / P`;
    `w:(num->(I)layout#(idx->complex)->bool)->real`; `(a:I,b:I)`]
   TR_TENSOR_TROPICAL_BASKET_PRICE_LETTER_LE) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BLK_EDGE_PRICE]);;

let TR_TENSOR_TROPICAL_BLK_SCALE_LE = prove
 (`!L x y P. &0 <= L /\ x / P <= y ==> L / P * x <= y * L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `L * (x / P) <= L * y` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_BLK_BUDGET_TX = prove
 (`!(J:I->bool) (q:I->real^2) P (Is:B->bool) lt wt rr c.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\ &0 < P /\
        tr_tensor_tropical_basket tr_tensor_tropical_mode_strict Is lt wt /\
        (!i. i IN Is
             ==> tr_tensor_tropical_raw (rr i) /\
                 tr_tensor_tropical_raw_obj (rr i) = lt i /\
                 tr_tensor_layout_supp (FST (rr i)) SUBSET J /\
                 tr_tensor_tp dist (tr_tensor_layout_map (FST (rr i)) q)
                   (SND (rr i)) (c i) /\
                 c i / P <= wt i)
        ==> tr_tensor_tropical_tx tr_tensor_tropical_mode_strict
              (tr_tensor_tropical_basket_traj Is lt wt)
              (tr_tensor_tropical_basket_traj
                 {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
                 (\x. tr_tensor_tropical_raw_obj
                        (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
                 (\x. dist(q (FST x),q (SND x)) / P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_tropical_mode_strict`; `J:I->bool`; `q:I->real^2`;
                 `P:real`] TR_TENSOR_TROPICAL_BLK_BUDGET_BASKET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN Is
        ==> tr_tensor_layout_supp
              (FST ((lt:B->(I)layout#(idx->complex)) i)) SUBSET J`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ]; ALL_TAC] THEN
  ABBREV_TAC
   `y = tr_tensor_tropical_basket_traj
          {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
          (\x. tr_tensor_tropical_raw_obj
                 (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
          (\x. dist(q (FST x):real^2,q (SND x)) / P)` THEN
  SUBGOAL_THEN
   `y IN tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict (J:I->bool) /\
    tr_tensor_tropical_stable tr_tensor_tropical_mode_strict y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_IN; TR_TENSOR_TROPICAL_BASKET_STABLE]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_STABLE_COMPARE THEN
  EXISTS_TAC `J:I->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_TRAJ_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_STABLE]; ALL_TAC] THEN
  X_GEN_TAC `w:(num->(I)layout#(idx->complex)->bool)->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= w (y:num->(I)layout#(idx->complex)->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_LAWS_NONNEG]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_PRICE_LE THEN
  MAP_EVERY EXISTS_TAC [`tr_tensor_tropical_mode_strict`; `J:I->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:B` o
    check (can (find_term ((=) `rr:B->(I)layout#(idx->complex)`))
                       o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_TROPICAL_VAL_OF_RAW] THEN
  TRANS_TAC REAL_LE_TRANS `w (y:num->(I)layout#(idx->complex)->bool) / P * c (i:B)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_SCALE_LE THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_IS_PRICE_VAL_TP THEN
  MAP_EVERY EXISTS_TAC [`J:I->bool`; `q:I->real^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_BLK_DIST_LE_BUDGET];
    ASM_SMT_TAC[tr_tensor_tropical_raw]]);;

let TR_TENSOR_TROPICAL_BLK_TRIM_POWERS = prove
 (`!(A:(S)layout#(idx->complex)->bool) p h k (t:(S)layout#(idx->complex))
    r0 N n.
        tr_tensor_tropical_sim tr_tensor_tropical_mode_mod A p h k
          (FST t) (SND t) /\
        tr_tensor_tropical_raw r0 /\
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj r0)
          tr_tensor_tropical_mode_mod /\
        tr_tensor_tropical_raw_obj t =
        tr_tensor_tropical_obj_pow (tr_tensor_tropical_raw_obj r0) N /\
        n <= N
        ==> tr_tensor_tropical_sim tr_tensor_tropical_mode_mod A p h k
              (FST (tr_tensor_tropical_raw_power r0 n))
              (SND (tr_tensor_tropical_raw_power r0 n))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = tr_tensor_tropical_raw_power (r0:(S)layout#(idx->complex))
                    (N - n)` THEN
  ABBREV_TAC `s = tr_tensor_tropical_raw_power (r0:(S)layout#(idx->complex)) n` THEN
  MP_TAC(ISPEC `u:(S)layout#(idx->complex)` TR_TENSOR_TROPICAL_BLK_EXISTS_ONE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_POWER_OBJ; TR_TENSOR_TROPICAL_OBJ_ALLOWED_POW;
      tr_tensor_tropical_raw_power; TR_TENSOR_TROPICAL_RAW_PI_RAW; FINITE_NUMSEG_LT];
    DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_raw_obj (t:(S)layout#(idx->complex)) =
    tr_tensor_tropical_raw_obj (tr_tensor_tropical_raw_prod s u)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_PROD_OBJ; TR_TENSOR_TROPICAL_RAW_POWER_OBJ;
                TR_TENSOR_TROPICAL_TRJ_POW_ADD; TR_TENSOR_TROPICAL_RAW_OBJ_IN];
    ALL_TAC] THEN
  UNDISCH_TAC
   `tr_tensor_tropical_raw_obj (t:(S)layout#(idx->complex)) =
    tr_tensor_tropical_obj_pow (tr_tensor_tropical_raw_obj r0) N` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`tr_tensor_tropical_mode_mod`; `A:(S)layout#(idx->complex)->bool`;
    `p:num`; `h:num`; `k:num`; `t:(S)layout#(idx->complex)`;
    `tr_tensor_tropical_raw_prod (s:(S)layout#(idx->complex)) u`]
   TR_TENSOR_TROPICAL_SIM_ISO) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_PROD_FST_SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`tr_tensor_tropical_mode_mod`; `A:(S)layout#(idx->complex)->bool`;
    `p:num`; `h:num`; `k:num`;
    `tr_tensor_layout_prod (FST (s:(S)layout#(idx->complex)))
       (FST (u:(S)layout#(idx->complex)))`;
    `tr_tensor_tmul complex_ring (SND (s:(S)layout#(idx->complex)))
       (SND (u:(S)layout#(idx->complex)))`;
    `FST (s:(S)layout#(idx->complex))`; `\y:idx. ixpair y x`]
   TR_TENSOR_TROPICAL_SIM_PULL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_CONGR THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]);;

let TR_TENSOR_TROPICAL_BLK_PRODUCT_CONST = prove
 (`!(x:(S)layout#(idx->complex)) (H:B->bool).
        x IN tr_tensor_tropical_obj /\ FINITE H
        ==> tr_tensor_tropical_obj_product H (\h. x) =
            tr_tensor_tropical_obj_pow x (CARD H)`,
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; TR_TENSOR_TROPICAL_OBJ_PRODUCT_EMPTY; CARD_CLAUSES;
    TR_TENSOR_TROPICAL_TRJ_POW_0; TR_TENSOR_TROPICAL_OBJ_PRODUCT_INSERT;
    TR_TENSOR_TROPICAL_OBJ_POW_SUC; TR_TENSOR_TROPICAL_OBJ_MUL_SYM]);;

let TR_TENSOR_TROPICAL_BLK_BLOCK = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r (H:idx->bool).
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        FINITE H
        ==> tr_tensor_layout_supp
              (FST (tr_tensor_tropical_raw_pi H
                 (\h. tr_tensor_tropical_raw_map r
                        (tr_tensor_tropical_raw_wires W)))) SUBSET J /\
            tr_tensor_layout_map
              (FST (tr_tensor_tropical_raw_pi H
                 (\h. tr_tensor_tropical_raw_map r
                        (tr_tensor_tropical_raw_wires W)))) q =
            tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W) /\
            tr_tensor_layout_fmt
              (FST (tr_tensor_tropical_raw_pi H
                 (\h. tr_tensor_tropical_raw_map r
                        (tr_tensor_tropical_raw_wires W)))) =
            ixpi H (\h. tr_tensor_wires_index W) /\
            SND (tr_tensor_tropical_raw_pi H
                 (\h. tr_tensor_tropical_raw_map r
                        (tr_tensor_tropical_raw_wires W))) =
            tr_tensor_tpi complex_ring H
              (\h. tr_tensor_wires_tensor complex_ring W) /\
            (!k. tr_tensor_tropical_raw_obj
                   (tr_tensor_tropical_raw_power
                      (tr_tensor_tropical_raw_pi H
                         (\h. tr_tensor_tropical_raw_map r
                                (tr_tensor_tropical_raw_wires W))) k) =
                 tr_tensor_tropical_obj_pow
                   (tr_tensor_tropical_raw_obj
                      (tr_tensor_tropical_raw_map r
                         (tr_tensor_tropical_raw_wires W)))
                   (k * CARD H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_TARGET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] THENL
     [ALL_TAC; ALL_TAC; ALL_TAC;
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_POWER_OBJ; TR_TENSOR_TROPICAL_RAW_PI_OBJ;
        TR_TENSOR_TROPICAL_BLK_PRODUCT_CONST; TR_TENSOR_TROPICAL_TRJ_POW_MUL;
          TR_TENSOR_TROPICAL_RAW_OBJ_IN]]] THEN
  ASM_SIMP_TAC[tr_tensor_tropical_raw_pi; TR_TENSOR_LAYOUT_MAP_PI; TR_TENSOR_LAYOUT_REL_PI] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_SUPP_PI o
    lhand o snd) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `(t:I->bool) SUBSET u ==> s SUBSET t ==> s SUBSET u`) THEN
  ASM_SIMP_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC]);;

let TR_TENSOR_TROPICAL_BLK_NUMSEG_1 = prove
 (`{i:num | i < 1} = {0}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC);;

let TR_TENSOR_TROPICAL_BLK_DELTA_LE = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r delta p ent.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        0 < p /\ tr_tensor_block_discount W delta p ent
        ==> delta <= tr_tensor_wires_cost dist W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_block_discount] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Jw:(num->idx)->bool` STRIP_ASSUME_TAC o
    SPEC `1`) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `tr_tensor_tropical_raw_wires (W:(real^2)wires)`
    TR_TENSOR_TROPICAL_BLK_EXISTS_ONE) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_WIRES_RAW;
              TR_TENSOR_TROPICAL_RAW_WIRES_ALLOWED;
              TR_TENSOR_TROPICAL_BLK_RAW_WIRES; TR_TENSOR_WIRES_FMT_LAYOUT] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `X0 = ixfun (H:idx->bool) (\h. x0:idx)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixfun {i:num | i < 1} (\i. X0:idx)` o
    check (fun th -> can (find_term ((=) `tr_tensor_tpow:(complex)ring->(idx->complex)->num->idx->complex`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi; TR_TENSOR_TROPICAL_BLK_NUMSEG_1;
              RING_PRODUCT_SING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_SING; IN_SING] THEN
  SUBGOAL_THEN
   `ring_product complex_ring (H:idx->bool)
      (\h. tr_tensor_wires_tensor complex_ring (W:(real^2)wires)
            (ixapp H X0 h)) = Cx(&1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_RING_CLAUSES; RING_PRODUCT_EQ_1; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `dd:int`) THEN
  SUBGOAL_THEN
   `?f. f IN (Jw:(num->idx)->bool) /\ ~((z:idx->idx->complex) (f 0) X0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; TR_TENSOR_TROPICAL_BLK_NORM_ONE_SUB; LT_MULT;
                CARD_EQ_0; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:num->idx`) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_BLK_NUMSEG_1; SUM_SING] THEN
  MP_TAC(SPECL [`&0`; `tr_tensor_wires_cost dist (W:(real^2)wires) - delta`;
                `&(CARD(H:idx->bool))`] REAL_LE_LMUL_EQ) THEN
  ASM_SMT_TAC[CARD_EQ_0; TR_TENSOR_TROPICAL_BLK_NONNEG_OF_TP; TR_BASIC_IXFUN_IN_IXPI;
    IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_TROPICAL_BLK_ALPHABET = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r (H:idx->bool) (Iz:idx->bool)
    z price delta P.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        FINITE H /\ ~(H = {}) /\ FINITE Iz /\
        (!i. i IN Iz
             ==> tr_tensor_tp dist
                   (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                   (z i) (price i)) /\
        &0 < delta /\ &0 < P
        ==> tr_tensor_tropical_basket tr_tensor_tropical_mode_strict
              {i | i IN Iz /\
                   ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                       ~(z i x = Cx(&0))}
              (\i. tr_tensor_tropical_raw_obj
                     (FST (tr_tensor_tropical_raw_pi H
                        (\h. tr_tensor_tropical_raw_map r
                               (tr_tensor_tropical_raw_wires W))), z i))
              (\i. (price i + &(CARD H) * (delta / &4)) / P) /\
            (!i. i IN {i | i IN Iz /\
                           ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                               ~(z i x = Cx(&0))}
                 ==> tr_tensor_tropical_raw
                       (FST (tr_tensor_tropical_raw_pi H
                          (\h. tr_tensor_tropical_raw_map r
                                 (tr_tensor_tropical_raw_wires W))), z i) /\
                     tr_tensor_layout_supp
                       (FST (tr_tensor_tropical_raw_obj
                          (FST (tr_tensor_tropical_raw_pi H
                             (\h. tr_tensor_tropical_raw_map r
                                    (tr_tensor_tropical_raw_wires W))), z i)))
                     SUBSET J /\
                     &0 <= price i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ; tr_tensor_tropical_raw;
     TR_TENSOR_TROPICAL_BLK_NONNEG_OF_TP];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[tr_tensor_tropical_basket; TR_TENSOR_TROPICAL_OBJ_ALLOWED_STRICT] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_IN; REAL_LT_DIV; REAL_LT_MUL; CARD_EQ_0]);;

let TR_TENSOR_TROPICAL_BLK_RING_PRODUCT_ZERO = prove
 (`!(s:B->bool) f.
        FINITE s /\ (?i. i IN s /\ f i = Cx(&0))
        ==> ring_product complex_ring s f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = (i:B) INSERT (s DELETE i)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE;
               COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_MUL_LZERO]);;

let TR_TENSOR_TROPICAL_BLK_WORD_AVAIL = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r (H:idx->bool) (Iz:idx->bool)
    z price delta P n k (f:num->idx).
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        FINITE H /\ ~(H = {}) /\ FINITE Iz /\
        (!i. i IN Iz
             ==> tr_tensor_tp dist
                   (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                   (z i) (price i)) /\
        &0 < delta /\ &0 < P /\
        (tr_tensor_wires_cost dist W - delta * &3 / &4) * &k * &(CARD H)
        <= &n * P /\
        f IN cartesian_product {i | i < k} (\i. Iz) /\
        sum {i | i < k} (\i. price (f i)) <=
        (tr_tensor_wires_cost dist W - delta) * &k * &(CARD H)
        ==> tr_tensor_tropical_avail
              (tr_tensor_tropical_basket_traj
                 {i | i IN Iz /\
                      ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                          ~(z i x = Cx(&0))}
                 (\i. tr_tensor_tropical_raw_obj
                        (FST (tr_tensor_tropical_raw_pi H
                           (\h. tr_tensor_tropical_raw_map r
                                  (tr_tensor_tropical_raw_wires W))), z i))
                 (\i. (price i + &(CARD H) * (delta / &4)) / P) n)
              (tr_tensor_layout_pow
                 (FST (tr_tensor_tropical_raw_pi H
                    (\h. tr_tensor_tropical_raw_map r
                           (tr_tensor_tropical_raw_wires W)))) k)
              0 (tr_tensor_tpi complex_ring {i | i < k} (\i. z (f i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_ALPHABET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE I [IN_CARTESIAN_PRODUCT]) THEN
  REWRITE_TAC[tr_tensor_tropical_avail; TR_TENSOR_TROPICAL_BASKET_TRAJ_AT_N] THEN
  ASM_CASES_TAC
   `!i. i < k
        ==> ?x. x IN ixpi (H:idx->bool)
                       (\h. tr_tensor_wires_index (W:(real^2)wires)) /\
                ~((z:idx->idx->complex) ((f:num->idx) i) x = Cx(&0))` THENL
   [EXISTS_TAC
     `tr_tensor_tropical_raw_pi {i:num | i < k}
        (\i. FST (tr_tensor_tropical_raw_pi (H:idx->bool)
                (\h. tr_tensor_tropical_raw_map (r:real^2->I)
                       (tr_tensor_tropical_raw_wires (W:(real^2)wires)))),
             (z:idx->idx->complex) ((f:num->idx) i))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_PI_RAW; FINITE_NUMSEG_LT; IN_ELIM_THM];
      SIMP_TAC[TR_TENSOR_TROPICAL_RAW_PI_OBJ; FINITE_NUMSEG_LT] THEN
      MP_TAC(ISPECL
       [`tr_tensor_tropical_mode_strict`;
        `{i | i IN (Iz:idx->bool) /\
              ?x. x IN ixpi (H:idx->bool)
                         (\h. tr_tensor_wires_index (W:(real^2)wires)) /\
                  ~((z:idx->idx->complex) i x = Cx(&0))}`;
        `\i. tr_tensor_tropical_raw_obj
               (FST (tr_tensor_tropical_raw_pi (H:idx->bool)
                  (\h. tr_tensor_tropical_raw_map (r:real^2->I)
                         (tr_tensor_tropical_raw_wires (W:(real^2)wires)))),
                (z:idx->idx->complex) i)`;
        `\i. ((price:idx->real) i + &(CARD(H:idx->bool)) * (delta / &4)) / P`;
        `{i:num | i < k}`; `f:num->idx`] TR_TENSOR_TROPICAL_BASKET_WORD_MEM) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(SET_RULE
       `(s:(I)layout#(idx->complex)->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
      MATCH_MP_TAC TR_TENSOR_TROPICAL_BASKET_MENU_MONO THEN
      REWRITE_TAC[real_div; SUM_RMUL] THEN
      SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT] THEN
      ASM_SMT_TAC[real_div; REAL_LE_LDIV_EQ];
      REWRITE_TAC[tr_tensor_tropical_raw_pi; tr_tensor_layout_pow] THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_REALIZES_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM;
                 TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  EXISTS_TAC `tr_tensor_tropical_raw_one:(I)layout#(idx->complex)` THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ONE_RAW; TR_TENSOR_TROPICAL_RAW_ONE_OBJ] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_BASKET_ONE_MEM; REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  EXISTS_TAC `\p:idx. Cx(&0)` THEN
  REWRITE_TAC[COMPLEX_NORM_0; TR_TENSOR_TROPICAL_B_NN; COMPLEX_MUL_RZERO] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  X_GEN_TAC `x:idx` THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  DISCH_TAC THEN REWRITE_TAC[tr_tensor_tpi] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_RING_PRODUCT_ZERO THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXISTS_TAC `i0:num` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`{i:num | i < k}`;
    `\i:num. ixpi (H:idx->bool) (\h. tr_tensor_wires_index (W:(real^2)wires))`]
   TR_BASIC_IXAPP_IN_IXPI)) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ixpow]);;

let TR_TENSOR_TROPICAL_BLK_RAW_POWER = prove
 (`!(r:(S)layout#(idx->complex)) k.
        FST (tr_tensor_tropical_raw_power r k) =
        tr_tensor_layout_pow (FST r) k /\
        SND (tr_tensor_tropical_raw_power r k) =
        tr_tensor_tpow complex_ring (SND r) k`,
  REWRITE_TAC[tr_tensor_tropical_raw_power; tr_tensor_tropical_raw_pi;
              tr_tensor_layout_pow; tr_tensor_tpow]);;

let TR_TENSOR_TROPICAL_BLK_PLAY = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r (H:idx->bool) (Iz:idx->bool)
    z price delta P p n k e (Jw:(num->idx)->bool).
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        FINITE H /\ ~(H = {}) /\ FINITE Iz /\
        (!i. i IN Iz
             ==> tr_tensor_tp dist
                   (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                   (z i) (price i)) /\
        &0 < delta /\ &0 < P /\
        n <= k * CARD H /\
        (tr_tensor_wires_cost dist W - delta * &3 / &4) * &k * &(CARD H)
        <= &n * P /\
        FINITE Jw /\ Jw SUBSET cartesian_product {i | i < k} (\i. Iz) /\
        CARD Jw <= 2 EXP e /\
        (!f. f IN Jw
             ==> sum {i | i < k} (\i. price (f i)) <=
                 (tr_tensor_wires_cost dist W - delta) * &k * &(CARD H)) /\
        (!x. x IN ixpow (ixpi H (\h. tr_tensor_wires_index W)) k
             ==> ?d:int.
                   norm((tr_tensor_tpow complex_ring
                           (tr_tensor_tpi complex_ring H
                              (\h. tr_tensor_wires_tensor complex_ring W))
                           k x -
                         vsum Jw (\f. tr_tensor_tpi complex_ring
                                        {i | i < k} (\i. z (f i)) x)) -
                        Cx(&2) pow (p * k * CARD H) * Cx(real_of_int d))
                   <= inv(&2 pow (p * k * CARD H)))
        ==> tr_tensor_tropical_play tr_tensor_tropical_mode_mod (p * n) e 0
              (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_map r
                       (tr_tensor_tropical_raw_wires W))) n)
              (tr_tensor_tropical_basket_traj
                 {i | i IN Iz /\
                      ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                          ~(z i x = Cx(&0))}
                 (\i. tr_tensor_tropical_raw_obj
                        (FST (tr_tensor_tropical_raw_pi H
                           (\h. tr_tensor_tropical_raw_map r
                                  (tr_tensor_tropical_raw_wires W))), z i))
                 (\i. (price i + &(CARD H) * (delta / &4)) / P) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_TARGET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAY_AT_N; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    GSYM TR_TENSOR_TROPICAL_RAW_POWER_OBJ] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_SINGLETON THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_TRIM_POWERS THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_tropical_raw_power
       (tr_tensor_tropical_raw_pi (H:idx->bool)
          (\h. tr_tensor_tropical_raw_map (r:real^2->I)
                 (tr_tensor_tropical_raw_wires (W:(real^2)wires)))) k`;
    `k * CARD(H:idx->bool)`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->idx`,`:B`] TR_TENSOR_TROPICAL_SIM_INTRO) THEN
  MAP_EVERY EXISTS_TAC
   [`Jw:(num->idx)->bool`;
    `\f:num->idx. tr_tensor_tpi complex_ring {i | i < k}
                    (\i. (z:idx->idx->complex) (f i))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_BLK_RAW_POWER] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:num->idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_WORD_AVAIL THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `dd:int` o C MATCH_MP (ASSUME
   `x IN ixpow (ixpi (H:idx->bool)
                  (\h. tr_tensor_wires_index (W:(real^2)wires))) k`)) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_MONO THEN
  EXISTS_TAC `p * k * CARD(H:idx->bool)` THEN ASM_SMT_TAC[tr_tensor_tropical_close;
    tr_tensor_tropical_b; RE_CX; IM_CX; INTEGER_REAL_OF_INT; INTEGER_CLOSED;
    LE_MULT_LCANCEL]);;

let TR_TENSOR_TROPICAL_BLK_CARD_WORDS = prove
 (`!(Iz:idx->bool) K ent H n dr.
        FINITE Iz /\ 0 < dr /\ 2 * dr <= n /\ K * H <= 2 * n /\
        ent = inv(&4 * &dr) /\
        &(CARD Iz) <= &2 rpow (ent * &H)
        ==> CARD (cartesian_product {i:num | i < K} (\i. Iz)) <=
            2 EXP (n DIV dr)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_CARD_SMALL_OF_RATE THEN
  ASM_SIMP_TAC[TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; NPRODUCT_CONST; CARD_NUMSEG_LT;
    GSYM REAL_OF_NUM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 rpow (ent * &H)) pow K` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_ARITH `&0 <= &2`] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_ARITH `&1 <= &2`] THEN
  SUBGOAL_THEN `~(&dr = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2 * &dr) * &n = inv(&4 * &dr) * (&2 * &n)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(&dr = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_OF_NUM_MUL]);;

let TR_TENSOR_TROPICAL_BLK_RUN = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r (H:idx->bool) (Iz:idx->bool)
    z price delta P p dr.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        &0 < delta /\ &0 < P /\ tr_tensor_wires_cost dist W <= P + delta / &2 /\
        0 < dr /\
        FINITE H /\ ~(H = {}) /\ FINITE Iz /\
        &(CARD Iz) <= &2 rpow (inv(&4 * &dr) * &(CARD H)) /\
        (!i. i IN Iz
             ==> tr_tensor_tp dist
                   (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
                   (z i) (price i)) /\
        (!k. ?Jw. FINITE Jw /\
                  Jw SUBSET cartesian_product {i | i < k} (\i. Iz) /\
                  (!f. f IN Jw
                       ==> sum {i | i < k} (\i. price (f i)) <=
                           (tr_tensor_wires_cost dist W - delta) * &k *
                           &(CARD H)) /\
                  (!x. x IN ixpow (ixpi H (\h. tr_tensor_wires_index W)) k
                       ==> ?d:int.
                             norm((tr_tensor_tpow complex_ring
                                     (tr_tensor_tpi complex_ring H
                                        (\h. tr_tensor_wires_tensor
                                               complex_ring W))
                                     k x -
                                   vsum Jw (\f. tr_tensor_tpi complex_ring
                                                  {i | i < k}
                                                  (\i. z (f i)) x)) -
                                  Cx(&2) pow (p * k * CARD H) *
                                  Cx(real_of_int d))
                             <= inv(&2 pow (p * k * CARD H))))
        ==> tr_tensor_tropical_run tr_tensor_tropical_mode_mod p dr
              (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_map r
                       (tr_tensor_tropical_raw_wires W))))
              (tr_tensor_tropical_basket_traj
                 {i | i IN Iz /\
                      ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                          ~(z i x = Cx(&0))}
                 (\i. tr_tensor_tropical_raw_obj
                        (FST (tr_tensor_tropical_raw_pi H
                           (\h. tr_tensor_tropical_raw_map r
                                  (tr_tensor_tropical_raw_wires W))), z i))
                 (\i. (price i + &(CARD H) * (delta / &4)) / P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN EXISTS_TAC `0` THEN
  MP_TAC(SPEC `&(CARD(H:idx->bool)) * P / (delta / &4)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  EXISTS_TAC `N1 + CARD(H:idx->bool) + 2 * dr` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ABBREV_TAC `K = n DIV CARD(H:idx->bool) + 1` THEN
  SUBGOAL_THEN `n <= K * CARD(H:idx->bool) /\ K * CARD H <= n + CARD H`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Jw:(num->idx)->bool` STRIP_ASSUME_TAC o
    SPEC `K:num`) THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_PLAY THEN
  MAP_EVERY EXISTS_TAC
   [`J:I->bool`; `q:I->real^2`; `K:num`; `Jw:(num->idx)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `&(CARD(H:idx->bool)) * P <= &n * (delta / &4) /\
      P * (&K * &(CARD H)) <= P * (&n + &(CARD H)) /\
      (delta / &4) * &n <= (delta / &4) * (&K * &(CARD H)) /\
      (tr_tensor_wires_cost dist (W:(real^2)wires) - delta * &3 / &4) *
      (&K * &(CARD H)) <= (P - delta / &4) * (&K * &(CARD H))`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_MUL;
        REAL_LE_RMUL];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (cartesian_product {i:num | i < K} (\i. Iz:idx->bool))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_SUBSET; TR_BASIC_CARD_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_CARD_WORDS THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_BLK_TX = prove
 (`!(W:(real^2)wires) (J:I->bool) (q:I->real^2) r delta P.
        FINITE J /\ ~(J = {}) /\
        (!a b. a IN J /\ b IN J /\ q a = q b ==> a = b) /\
        (!x. x IN tr_tensor_tropical_endpoints W ==> r x IN J /\ q (r x) = x) /\
        &0 < delta /\ &0 < P /\ tr_tensor_wires_cost dist W <= P + delta / &2 /\
        (!p ent. &0 < ent ==> tr_tensor_block_discount W delta p ent)
        ==> tr_tensor_tropical_tx tr_tensor_tropical_mode_mod
              (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
                 (tr_tensor_tropical_raw_obj
                    (tr_tensor_tropical_raw_map r
                       (tr_tensor_tropical_raw_wires W))))
              (tr_tensor_tropical_basket_traj
                 {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
                 (\x. tr_tensor_tropical_raw_obj
                        (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
                 (\x. dist(q (FST x),q (SND x)) / P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_tx] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `dr:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p + 1`; `inv(&4 * &(dr * 2))`]) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[REAL_LT_INV]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_block_discount] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:idx->bool` (X_CHOOSE_THEN `Iz:idx->bool`
    (X_CHOOSE_THEN `z:idx->idx->complex` (X_CHOOSE_THEN `price:idx->real`
      STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_TARGET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_ALPHABET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `bt = tr_tensor_tropical_basket_traj
           {i | i IN Iz /\
                ?x. x IN ixpi H (\h. tr_tensor_wires_index W) /\
                    ~((z:idx->idx->complex) i x = Cx(&0))}
           (\i. tr_tensor_tropical_raw_obj
                  (FST (tr_tensor_tropical_raw_pi H
                     (\h. tr_tensor_tropical_raw_map (r:real^2->I)
                            (tr_tensor_tropical_raw_wires
                               (W:(real^2)wires)))), z i))
           (\i. ((price:idx->real) i + &(CARD(H:idx->bool)) * (delta / &4)) /
                P)` THEN
  SUBGOAL_THEN
   `bt IN tr_tensor_tropical_traj_on tr_tensor_tropical_mode_strict (J:I->bool) /\
    tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
      (tr_tensor_tropical_raw_obj
         (tr_tensor_tropical_raw_map (r:real^2->I)
            (tr_tensor_tropical_raw_wires W))) IN
    tr_tensor_tropical_traj_on tr_tensor_tropical_mode_mod (J:I->bool)`
  (CONJUNCTS_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_TRJ_TRAJ_ON_FACTS))
  THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_BASKET_TRAJ_IN; TR_TENSOR_TROPICAL_RAY_IN;
                TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_RUN_COMPOSE THEN
  MAP_EVERY EXISTS_TAC [`bt:num->(I)layout#(idx->complex)->bool`; `J:I->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "bt" THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_RUN THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p':num` THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_RUN_OF_STRICT THEN EXISTS_TAC `p':num` THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_tx tr_tensor_tropical_mode_strict bt
      (tr_tensor_tropical_basket_traj
         {x:I#I | FST x IN J /\ SND x IN J /\ ~(FST x = SND x)}
         (\x. tr_tensor_tropical_raw_obj
                (tr_tensor_tropical_raw_edge (FST x) (SND x) (ixnums 2)))
         (\x. dist(q (FST x):real^2,q (SND x)) / P))`
  MP_TAC THENL
   [EXPAND_TAC "bt" THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_BUDGET_TX THEN
    EXISTS_TAC
     `\i:idx. (FST (tr_tensor_tropical_raw_pi (H:idx->bool)
                 (\h. tr_tensor_tropical_raw_map (r:real^2->I)
                        (tr_tensor_tropical_raw_wires (W:(real^2)wires)))),
               (z:idx->idx->complex) i)` THEN
    EXISTS_TAC `price:idx->real` THEN
    ASM_SMT_TAC[REAL_LE_DIV2_EQ; REAL_LE_MUL];
    ASM_SMT_TAC[tr_tensor_tropical_tx]]);;

let TR_TENSOR_TROPICAL_OBSTRUCTION = prove
 (`INFINITE(:I) /\
   (!(J:I->bool) (p:I->real^2).
        FINITE J /\ ~(J = {})
        ==> tr_tensor_tropical_wire_family tr_tensor_tropical_mode_mod J
              (\a b. dist(p a,p b)))
   ==> !(W:(real^2)wires) delta.
       &0 < delta
       ==> ~(!p ent. &0 < ent ==> tr_tensor_block_discount W delta p ent)`,
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `tr_tensor_tropical_endpoints (W:(real^2)wires)`
    TR_TENSOR_TROPICAL_FINITE_SITES) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_ENDPOINTS_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:I->bool` (X_CHOOSE_THEN `q:I->real^2`
    (X_CHOOSE_THEN `r:real^2->I` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `delta <= tr_tensor_wires_cost dist (W:(real^2)wires)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_BLK_DELTA_LE THEN
    MAP_EVERY EXISTS_TAC
     [`J:I->bool`; `q:I->real^2`; `r:real^2->I`; `1`; `&1`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = tr_tensor_wires_cost dist (W:(real^2)wires) - delta / &2` THEN
  SUBGOAL_THEN `&0 < P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`J:I->bool`; `q:I->real^2`]) THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_wire_family] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(num->(I)layout#(idx->complex)->bool)->real`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `v (tr_tensor_tropical_ray tr_tensor_tropical_mode_mod
        (tr_tensor_tropical_raw_obj
           (tr_tensor_tropical_raw_map (r:real^2->I)
              (tr_tensor_tropical_raw_wires (W:(real^2)wires))))) =
    tr_tensor_wires_cost dist W`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`tr_tensor_tropical_mode_mod`; `J:I->bool`;
                   `v:(num->(I)layout#(idx->complex)->bool)->real`;
                   `W:(real^2)wires`; `r:real^2->I`]
      TR_TENSOR_TROPICAL_IS_PRICE_WIRES_MAP) THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SRC_MEM; TR_TENSOR_TROPICAL_DST_MEM; tr_tensor_wires_cost];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_BLK_TX) THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_BLK_BUDGET_PRICE; TR_TENSOR_TROPICAL_BLK_BUDGET_BASKET;
    tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_RAY_IN; TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ;
    TR_TENSOR_TROPICAL_BLK_TARGET; TR_TENSOR_TROPICAL_BASKET_TRAJ_IN]);;
