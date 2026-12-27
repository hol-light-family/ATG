(* ========================================================================= *)
(* Amplifying the price saving. With the geometric amplifier as a black box  *)
(* and a valid block obstruction, discounted modular approximations are      *)
(* impossible: the affine price bound of a table survives powers on scaled   *)
(* copies of the plane and pushing through routes, so a saving on a ready    *)
(* expansion of a power of a target gives a forbidden block discount. The    *)
(* main result, that amplifiers and the price upper bound of targets give    *)
(* the robust price, is the theorem TR_TENSOR_ROBUST_ROBUST_PRICE of         *)
(* Tensor/rh_price_tensor_height.ml, proved there with                       *)
(* TR_TENSOR_ROBUST_FORBID_TILE_TABLE and                                    *)
(* TR_TENSOR_ROBUST_NOT_READY_OF_DISCOUNT behind the theorem that states     *)
(* the block obstruction (TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK), which     *)
(* TR_TENSOR_ROBUST_FORBID_TILE_TABLE cites, and behind the theorem that     *)
(* states that every target has amplifiers (TR_TENSOR_HAS_AMPLIFIERS of      *)
(* Tensor/tr_tensor_robust_final.ml), which TR_TENSOR_ROBUST_ROBUST_PRICE    *)
(* cites; this file keeps the lemmas of these proofs.                        *)
(*                                                                           *)
(*   tr_tensor_robust_table_plan Ir J Tb L P c al be   a plan: the total is  *)
(*                           the zero-one scalar of P, divisible, priced     *)
(*   tr_tensor_robust_table_survives Ir J Tb L P r     for every route, a    *)
(*                           plan of Tb gives a plan whose push has bounded  *)
(*                           rows                                            *)
(*   tr_tensor_robust_table_ready Ir J Tb L P r        all powers on mapped  *)
(*                           copies of L survive                             *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_table.ml,                *)
(* Tensor/tr_tensor_robust_table_push.ml and                                 *)
(* Tensor/tr_tensor_robust_routes.ml): tables are                            *)
(* (B,C)tr_tensor_robust_table, the sets of rows and columns are finite sets *)
(* Ir:B->bool and J:C->bool; the table format is the format of the layout L; *)
(* the plane is real^2 with dist.                                            *)
(* - In tr_tensor_robust_table_plan the condition on the total is stated     *)
(*   on the format of L.                                                     *)
(* - tr_tensor_robust_table_survives quantifies over the layouts M with      *)
(*   nonempty format, and its row bound over the i in Ir and the z in the    *)
(*   format of M.                                                            *)
(* - tr_tensor_robust_table_ready quantifies over finite sets U of idx and   *)
(*   maps f : idx -> real^2 -> real^2; the power of the table over U has     *)
(*   rows and columns cartesian_product U and format                         *)
(*   ixpi U (\u. tr_tensor_layout_fmt L), with coordinates ixapp U x u.      *)
(* - No constant names the robust price, the existence of amplifiers or      *)
(*   the block obstruction: theorems state them                              *)
(*   (RH_PRICE_HEIGHT_TENSOR_ROBUST and                                      *)
(*   TR_TENSOR_TROPICAL_ASSEMBLY_STEP_BLOCK of                               *)
(*   Tensor/rh_price_tensor_height.ml, TR_TENSOR_HAS_AMPLIFIERS of           *)
(*   Tensor/tr_tensor_robust_final.ml).                                      *)
(* - The integer precisions are integer casts of the num products            *)
(*   (--(&(u * n)) and &(v * n)); that a power of Y does not vanish at x     *)
(*   is written with tr_tensor_tpow complex_ring.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_robust_table_push.ml";;
needs "Tensor/tr_tensor_robust_routes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The affine price bound under powers, pushes and the split table.          *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_TABLE_PRICED_MAP_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) c al be (U:D->bool) f r.
        FINITE Ir /\ FINITE J /\ FINITE U /\
        tr_tensor_robust_table_priced Ir J Tb L c al be /\ &0 <= r /\
        (!u x y. u IN U ==> dist(f u x,f u y) = r * dist(x,y))
        ==> tr_tensor_robust_table_priced
              (cartesian_product U (\k. Ir)) (cartesian_product U (\k. J))
              (tr_tensor_robust_table_power U Tb)
              (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (f u)))
              (r * (&(CARD U) * c)) (r * al) (r * be)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_priced] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`dist:real^2#real^2->real`; `U:D->bool`;
    `\u:D. tr_tensor_layout_map (L:(real^2)layout) ((f:D->real^2->real^2) u)`;
    `\u:D. tr_tensor_robust_table_z (Tb:(B,C)tr_tensor_robust_table)
             ((i:D->B) u) ((j:D->C) u)`;
    `\u:D. r * tr_tensor_robust_table_price (Tb:(B,C)tr_tensor_robust_table)
                 c al be ((i:D->B) u) ((j:D->C) u)`] TR_TENSOR_TP_TPI) THEN
  ASM_SIMP_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TP_MAP; tr_tensor_robust_table_priced];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
  EXISTS_TAC `sum U (\u:D. r * tr_tensor_robust_table_price
                    (Tb:(B,C)tr_tensor_robust_table) c al be ((i:D->B) u) ((j:D->C) u))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_robust_table_power; tr_tensor_robust_table_z];
    ASM_SIMP_TAC[SUM_LMUL; TR_TENSOR_ROBUST_TABLE_PRICE_SUM; tr_tensor_robust_table_price] THEN
    REAL_ARITH_TAC]);;

let TR_TENSOR_ROBUST_TABLE_PRICED_PUSH = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) (M:(real^2)layout)
    c al be ok d.
        tr_tensor_robust_table_priced Ir J Tb L c al be /\
        tr_tensor_robust_pays (tr_tensor_layout_prod L M) ok d
        ==> tr_tensor_robust_table_priced Ir J
              (tr_tensor_robust_table_push (tr_tensor_layout_fmt L) Tb ok) M
              (c + d) al be`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_table_priced; tr_tensor_robust_pays] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`dist:real^2#real^2->real`; `M:(real^2)layout`; `L:(real^2)layout`;
    `\p. tr_tensor_robust_table_z (Tb:(B,C)tr_tensor_robust_table) i j (ixsnd p) *
         tr_tensor_robust_ind ((ok:idx->bool) (ixpair (ixsnd p) (ixfst p)))`;
    `tr_tensor_robust_table_price (Tb:(B,C)tr_tensor_robust_table) c al be i j + d`]
    TR_TENSOR_TP_CONTRACT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_MUL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TP_PULL; TR_TENSOR_LAYOUT_LOCAL_SND];
      FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_PULL)) THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_PROD; TR_TENSOR_LAYOUT_LOCAL_FST;
                   TR_TENSOR_LAYOUT_LOCAL_SND]];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN ASM_SMT_TAC[tr_tensor_robust_table_price;
    TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS]);;

let TR_TENSOR_ROBUST_AMPLIFY_TP_NEG = prove
 (`!(L:(real^2)layout) TT p.
        tr_tensor_tp dist L TT p ==> tr_tensor_tp dist L (\x. --(TT x)) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x:idx. --Cx(&1) * (TT:idx->complex) x` THEN
  ASM_SIMP_TAC[TR_TENSOR_TP_SMUL] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let TR_TENSOR_ROBUST_TABLE_SPLIT_TABLE_PRICED = prove
 (`!(L:(real^2)layout) Y Z D w g h n u v al be.
        tr_tensor_tp dist L Y (w * &n) /\
        tr_tensor_tp dist L Z ((w - g) * &n) /\
        tr_tensor_tp dist L D ((w + h) * &n) /\
        &0 <= al /\ g = al + be * &u /\ h = be * &v - al
        ==> tr_tensor_robust_table_priced (:bool) (:bool option)
              (tr_tensor_robust_table_split_table Y Z D n (--(&(u * n))) (&(v * n)))
              L ((w - al) * &n + &2 * al) al be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `&0 <= al * &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_table_priced; IN_UNIV; tr_tensor_robust_table_split_table;
    tr_tensor_robust_table_z; tr_tensor_robust_table_price; tr_tensor_robust_table_a;
    tr_tensor_robust_table_d; FORALL_BOOL_THM; FORALL_OPTION_THM; option_DISTINCT; option_INJ;
    int_neg_th; int_of_num_th; GSYM REAL_OF_NUM_MUL; ETA_AX] THEN
  ASM_SMT_TAC[TR_TENSOR_TP_ZERO; TR_TENSOR_ROBUST_AMPLIFY_TP_NEG; TR_TENSOR_TP_MONO]);;

let TR_TENSOR_ROBUST_TABLE_PRICED_MONO = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) c c' al be.
        tr_tensor_robust_table_priced Ir J Tb L c al be /\ c <= c'
        ==> tr_tensor_robust_table_priced Ir J Tb L c' al be`,
  ASM_SMT_TAC[tr_tensor_robust_table_priced; tr_tensor_robust_table_price; TR_TENSOR_TP_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Plans, survival, readiness.                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_table_plan = new_definition
 `tr_tensor_robust_table_plan (Ir:B->bool) (J:C->bool)
     (Tb:(B,C)tr_tensor_robust_table) (L:(real^2)layout) (P:idx->bool)
     c al be <=>
    (!x. x IN tr_tensor_layout_fmt L
         ==> tr_tensor_robust_table_total Ir J Tb x = tr_tensor_robust_ind (P x)) /\
    tr_tensor_robust_table_divisible Ir J (tr_tensor_layout_fmt L) Tb /\
    tr_tensor_robust_table_priced Ir J Tb L c al be`;;

let tr_tensor_robust_table_survives = new_definition
 `tr_tensor_robust_table_survives (Ir:B->bool) (J:C->bool)
     (Tb:(B,C)tr_tensor_robust_table) (L:(real^2)layout) (P:idx->bool)
     (r:idx->idx->bool) <=>
    !M Q d ok.
      ~(tr_tensor_layout_fmt M = {}) /\
      tr_tensor_robust_is_route L P r M Q d ok
      ==> !c al be.
            tr_tensor_robust_table_plan Ir J Tb L P c al be
            ==> ?Sb. tr_tensor_robust_table_plan Ir J Sb L P c al be /\
                     !i z. i IN Ir /\ z IN tr_tensor_layout_fmt M
                           ==> norm(tr_tensor_robust_table_row J
                                      (tr_tensor_robust_table_push
                                         (tr_tensor_layout_fmt L) Sb ok) i z) <=
                               &2 rpow (--(tr_tensor_robust_table_a Sb i) +
                                        (tr_tensor_bits Ir +
                                         tr_tensor_bits (tr_tensor_layout_fmt M)))`;;

let tr_tensor_robust_table_ready = new_definition
 `tr_tensor_robust_table_ready (Ir:B->bool) (J:C->bool)
     (Tb:(B,C)tr_tensor_robust_table) (L:(real^2)layout) (P:idx->bool)
     (r:idx->idx->bool) <=>
    !(U:idx->bool) (f:idx->real^2->real^2).
      FINITE U
      ==> tr_tensor_robust_table_survives
            (cartesian_product U (\k. Ir)) (cartesian_product U (\k. J))
            (tr_tensor_robust_table_power U Tb)
            (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (f u)))
            (\x. !u. u IN U ==> P (ixapp U x u))
            (\x y. !u. u IN U ==> r (ixapp U x u) (ixapp U y u))`;;

let TR_TENSOR_ROBUST_TABLE_PLAN_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) P c al be
    (U:idx->bool) f s.
        FINITE Ir /\ FINITE J /\ FINITE U /\
        tr_tensor_robust_table_plan Ir J Tb L P c al be /\ &0 <= s /\
        (!u x y. u IN U ==> dist(f u x,f u y) = s * dist(x,y))
        ==> tr_tensor_robust_table_plan
              (cartesian_product U (\k. Ir)) (cartesian_product U (\k. J))
              (tr_tensor_robust_table_power U Tb)
              (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (f u)))
              (\x. !u. u IN U ==> P (ixapp U x u))
              (s * (&(CARD U) * c)) (s * al) (s * be)`,
  ASM_SIMP_TAC[tr_tensor_robust_table_plan; TR_TENSOR_ROBUST_TABLE_PRICED_MAP_POWER;
               TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP;
               TR_TENSOR_ROBUST_TABLE_DIVISIBLE_POWER; TR_TENSOR_ROBUST_TABLE_POWER_TOTAL;
               TR_TENSOR_ROBUST_IND_FORALL; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_TABLE_PLAN_PUSH = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) P r c al be
    (M:(real^2)layout) Q d.
        FINITE Ir /\ FINITE J /\
        tr_tensor_robust_table_plan Ir J Tb L P c al be /\
        tr_tensor_robust_table_survives Ir J Tb L P r /\
        ~(tr_tensor_layout_fmt M = {}) /\
        tr_tensor_robust_can_route L P r M Q d /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               P x /\ P y ==> r x y)
        ==> ?A. tr_tensor_robust_table_arch Ir J (tr_tensor_layout_fmt M) A /\
                tr_tensor_robust_table_plan Ir J A M Q
                  (c + d + al * (tr_tensor_bits Ir +
                                 tr_tensor_bits (tr_tensor_layout_fmt M)))
                  al be`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["fi";"fj";"plan";"surv";"mne";"route";"hr"] (CONJUNCTS th))) THEN
  USE_THEN "route" (X_CHOOSE_TAC `ok:idx->bool` o
    REWRITE_RULE[tr_tensor_robust_can_route]) THEN
  USE_THEN "surv" (MP_TAC o SPECL [`M:(real^2)layout`; `Q:idx->bool`; `d:real`;
                                   `ok:idx->bool`] o
    REWRITE_RULE[tr_tensor_robust_table_survives]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:real`; `al:real`; `be:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(B,C)tr_tensor_robust_table`
    (CONJUNCTS_THEN2 (LABEL_TAC "splan") (LABEL_TAC "srow"))) THEN
  EXISTS_TAC
   `tr_tensor_robust_table_mk
      (tr_tensor_robust_table_z
         (tr_tensor_robust_table_push (tr_tensor_layout_fmt (L:(real^2)layout))
            (S:(B,C)tr_tensor_robust_table) ok))
      (\i. tr_tensor_robust_table_a S i -
           (tr_tensor_bits (Ir:B->bool) +
            tr_tensor_bits (tr_tensor_layout_fmt (M:(real^2)layout))))
      (tr_tensor_robust_table_d S)` THEN
  USE_THEN "splan" (fun th -> MP_TAC th THEN
    REWRITE_TAC[tr_tensor_robust_table_plan] THEN
    DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC ["stot";"sdiv";"spri"]
      (CONJUNCTS th)))) THEN
  REWRITE_TAC[tr_tensor_robust_table_arch; tr_tensor_robust_table_total; tr_tensor_robust_table_row;
              tr_tensor_robust_table_divisible; tr_tensor_robust_table_priced;
              tr_tensor_robust_table_price;
              tr_tensor_robust_table_z; tr_tensor_robust_table_a;
              tr_tensor_robust_table_d] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_robust_table_row];
    MP_TAC(ISPECL [`Ir:B->bool`; `J:C->bool`; `S:(B,C)tr_tensor_robust_table`;
                   `L:(real^2)layout`; `P:idx->bool`; `r:idx->idx->bool`;
                   `M:(real^2)layout`; `Q:idx->bool`; `d:real`; `ok:idx->bool`]
      TR_TENSOR_ROBUST_TABLE_PUSH_TOTAL_ROUTE) THEN
    ASM_SIMP_TAC[tr_tensor_robust_table_total; tr_tensor_robust_table_row];
    MP_TAC(ISPECL [`Ir:B->bool`; `J:C->bool`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                   `S:(B,C)tr_tensor_robust_table`; `ok:idx->bool`;
                   `tr_tensor_layout_fmt (M:(real^2)layout)`]
      TR_TENSOR_ROBUST_TABLE_DIVISIBLE_PUSH) THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE; tr_tensor_robust_table_divisible;
      TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS];
    MP_TAC(ISPECL [`Ir:B->bool`; `J:C->bool`; `S:(B,C)tr_tensor_robust_table`;
                   `L:(real^2)layout`; `M:(real^2)layout`; `c:real`; `al:real`;
                   `be:real`; `ok:idx->bool`; `d:real`]
      TR_TENSOR_ROBUST_TABLE_PRICED_PUSH) THEN
    ASM_SMT_TAC[tr_tensor_robust_pays; tr_tensor_robust_is_route; tr_tensor_robust_table_priced;
                tr_tensor_robust_table_price; TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS]]);;

let TR_TENSOR_ROBUST_TABLE_CONTROLLED_READY = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (L:(real^2)layout) P r.
        FINITE Ir /\ FINITE J /\
        tr_tensor_robust_table_controlled Ir J (tr_tensor_layout_fmt L) Tb r
        ==> tr_tensor_robust_table_ready Ir J Tb L P r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_ready; tr_tensor_robust_table_survives] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  EXISTS_TAC `tr_tensor_robust_table_power (U:idx->bool) (Tb:(B,C)tr_tensor_robust_table)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`cartesian_product (U:idx->bool) (\k. Ir:B->bool)`;
    `cartesian_product (U:idx->bool) (\k. J:C->bool)`;
    `tr_tensor_robust_table_power (U:idx->bool) (Tb:(B,C)tr_tensor_robust_table)`;
    `tr_tensor_layout_pi U (\u. tr_tensor_layout_map (L:(real^2)layout)
                                  ((f:idx->real^2->real^2) u))`;
    `\x. !u. u IN (U:idx->bool) ==> (P:idx->bool) (ixapp U x u)`;
    `\x y. !u. u IN (U:idx->bool) ==> (r:idx->idx->bool) (ixapp U x u) (ixapp U y u)`;
    `M:(real^2)layout`; `Q:idx->bool`; `d:real`; `ok:idx->bool`]
   TR_TENSOR_ROBUST_TABLE_CONTROLLED_PUSH_ARCH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_LAYOUT_REL_PI;
                 TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_ROBUST_TABLE_CONTROLLED_POWER];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_table_arch; TR_TENSOR_ROBUST_TABLE_PUSH_FIELDS] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:idx->B` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:idx` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[RPOW_MONO_LE; TR_TENSOR_BITS_NONNEG]);;

(* ------------------------------------------------------------------------- *)
(* Forbidding savings.                                                       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_TARGET_IND = prove
 (`!(L:(real^2)layout) Y w x.
        tr_tensor_is_target L Y w /\ x IN tr_tensor_layout_fmt L
        ==> tr_tensor_robust_ind (~(Y x = Cx(&0))) = Y x`,
  SMT_TAC[TR_TENSOR_IS_TARGET_ZERO_OR_ONE; tr_tensor_robust_ind]);;

let TR_TENSOR_ROBUST_AMPLIFY_CAN_ROUTE_CONGR = prove
 (`!(L:(real^2)layout) P r M Q c P' r' Q'.
        tr_tensor_robust_can_route L P r M Q c /\
        (!x. x IN tr_tensor_layout_fmt L ==> (P x <=> P' x)) /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> (r x y <=> r' x y)) /\
        (!z. z IN tr_tensor_layout_fmt M ==> (Q z <=> Q' z))
        ==> tr_tensor_robust_can_route L P' r' M Q' c`,
  REWRITE_TAC[tr_tensor_robust_can_route] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ok:idx->bool` THEN
  TR_ASM_MATCH_MP_TAC TR_TENSOR_ROBUST_IS_ROUTE_CONGR THEN
  ASM_REWRITE_TAC[]);;

let TR_TENSOR_ROBUST_AMPLIFY_FMT_WIRES_PI = prove
 (`!(H:B->bool) (W:(real^2)wires).
        FINITE H
        ==> tr_tensor_layout_fmt
              (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W)) =
            ixpi H (\h. tr_tensor_wires_index W) /\
            ~(ixpi H (\h. tr_tensor_wires_index W) = {})`,
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_WIRES_FMT_LAYOUT] THEN
  ASM_SMT_TAC[TR_BASIC_IXPI_EQ_EMPTY; tr_tensor_wires_index; TR_BASIC_IXPROD_EQ_EMPTY;
              TR_TENSOR_WIRES_VALID]);;

let TR_TENSOR_ROBUST_AMPLIFY_WIRES_TOTAL = prove
 (`!(H:B->bool) (W:(real^2)wires) x.
        FINITE H /\ x IN ixpi H (\h. tr_tensor_wires_index W)
        ==> tr_tensor_robust_ind
              (!h. h IN H
                   ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp H x h) =
                         Cx(&0))) =
            cproduct H (\h. tr_tensor_wires_tensor complex_ring W (ixapp H x h))`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_IND_FORALL; CPRODUCT_EQ; TR_TENSOR_ROBUST_TARGET_IND;
    TR_TENSOR_WIRES_IS_TARGET; TR_TENSOR_WIRES_FMT_LAYOUT; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_AMPLIFY_PRICE_LEMMA = prove
 (`!R h n w cW delta al be p ent bI bWI.
        &0 < R /\ &0 <= h /\ &0 <= n /\ &0 <= al /\ &0 <= be /\
        bI <= ent * n * h /\
        al * (p + &2 * ent + bWI) + be * p <= R * delta
        ==> inv R * ((R * h) * ((w - &3 * delta) * n)) +
            n * ((cW - w + delta) * h) +
            inv R * al * (bI + n * h * bWI) +
            (inv R * al * (p + ent) + inv R * be * p) * (n * h)
            <= (cW - delta) * (n * h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv R * R = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `al * bI <= al * (ent * n * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(n * h) * (al * (p + &2 * ent + bWI) + be * p) <= (n * h) * (R * delta)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv R * (al * bI + (n * h) * (al * (bWI + p + ent) + be * p)) <=
    inv R * ((n * h) * (R * delta))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv R * ((n * h) * (R * delta)) = (n * h) * delta /\
                inv R * ((R * h) * ((w - &3 * delta) * n)) =
                h * ((w - &3 * delta) * n)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN UNDISCH_TAC `inv R * R = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_ROBUST_AMPLIFY_FORBID_STEP = prove
 (`!(Ir:B->bool) (J:C->bool) (L:(real^2)layout) Y w r al be delta
    (W:(real^2)wires) p ent R (U:idx->bool) (H:idx->bool)
    (place:idx->real^2->real^2) n Tb.
     FINITE Ir /\ ~(Ir = {}) /\ FINITE J /\ ~(J = {}) /\
     (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
            ~(Y x = Cx(&0)) /\ ~(Y y = Cx(&0)) ==> r x y) /\
     &0 <= al /\ &0 <= be /\ &0 < delta /\ 0 < R /\
     al * (&p + &2 * ent + tr_tensor_bits (tr_tensor_wires_index W)) + be * &p
       <= &R * delta /\
     FINITE U /\ FINITE H /\ ~(H = {}) /\ CARD U = R * CARD H /\
     (!u x y. u IN U ==> dist(place u x,place u y) = inv(&R) * dist(x,y)) /\
     tr_tensor_robust_can_route
        (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (place u)))
        (\x. !u. u IN U ==> ~(Y (ixapp U x u) = Cx(&0)))
        (\x y. !u. u IN U ==> r (ixapp U x u) (ixapp U y u))
        (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
        (\x. !h. h IN H
                 ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp H x h) =
                       Cx(&0)))
        ((tr_tensor_wires_cost dist W - w + delta) * &(CARD H)) /\
     0 < n /\
     tr_tensor_bits (cartesian_product U (\k. Ir) CROSS
                     cartesian_product U (\k. J)) <= ent * &n * &(CARD H) /\
     tr_tensor_robust_table_ready Ir J Tb (tr_tensor_layout_pow L n)
       (\x. ~(tr_tensor_tpow complex_ring Y n x = Cx(&0)))
       (\x y. !i. i < n ==> r (ixapp {i | i < n} x i) (ixapp {i | i < n} y i)) /\
     tr_tensor_robust_table_plan Ir J Tb (tr_tensor_layout_pow L n)
       (\x. ~(tr_tensor_tpow complex_ring Y n x = Cx(&0)))
       ((w - &3 * delta) * &n) al be
     ==> tr_tensor_block_discount W delta p ent`,
REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["fi";"ine";"fj";"jne";"hr";"al";"be";"dl";"rpos";"rbig";"fu";"fh";"hne";
    "cu";"scale";"route";"npos";"bits";"ready";"plan"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`Ir:B->bool`; `J:C->bool`; `Tb:(B,C)tr_tensor_robust_table`;
                 `tr_tensor_layout_pow (L:(real^2)layout) n`;
                 `\x. ~(tr_tensor_tpow complex_ring (Y:idx->complex) n x = Cx(&0))`;
                 `(w - &3 * delta) * &n`; `al:real`; `be:real`;
                 `U:idx->bool`; `place:idx->real^2->real^2`; `inv(&R)`]
    TR_TENSOR_ROBUST_TABLE_PLAN_POWER) THEN
  ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  DISCH_THEN(LABEL_TAC "pplan" o BETA_RULE) THEN
  USE_THEN "ready" (MP_TAC o SPECL [`U:idx->bool`; `place:idx->real^2->real^2`] o
    REWRITE_RULE[tr_tensor_robust_table_ready]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "surv" o BETA_RULE) THEN
  MP_TAC(ISPECL [`L:(real^2)layout`; `Y:idx->complex`; `r:idx->idx->bool`;
                 `W:(real^2)wires`; `U:idx->bool`; `H:idx->bool`;
                 `place:idx->real^2->real^2`;
                 `(tr_tensor_wires_cost dist (W:(real^2)wires) - w + delta) * &(CARD (H:idx->bool))`;
                 `n:num`] TR_TENSOR_ROBUST_AMPLIFIER_POW_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "proute") THEN
MP_TAC(ISPECL
   [`cartesian_product (U:idx->bool) (\k. Ir:B->bool)`;
    `cartesian_product (U:idx->bool) (\k. J:C->bool)`;
    `tr_tensor_robust_table_power (U:idx->bool) (Tb:(B,C)tr_tensor_robust_table)`;
    `tr_tensor_layout_pi U (\u. tr_tensor_layout_map
       (tr_tensor_layout_pow (L:(real^2)layout) n) ((place:idx->real^2->real^2) u))`;
    `\x. !u. u IN (U:idx->bool)
             ==> ~(tr_tensor_tpow complex_ring (Y:idx->complex) n (ixapp U x u) = Cx(&0))`;
    `\x y. !u. u IN (U:idx->bool)
               ==> !i:num. i < n ==> (r:idx->idx->bool) (ixapp {i | i < n} (ixapp U x u) i)
                                   (ixapp {i | i < n} (ixapp U y u) i)`;
    `inv(&R) * &(R * CARD (H:idx->bool)) * (w - &3 * delta) * &n`;
    `inv(&R) * al`; `inv(&R) * be`;
    `tr_tensor_layout_pi ({i:num | i < n} CROSS (H:idx->bool))
       (\h. tr_tensor_wires_layout (W:(real^2)wires))`;
    `\z. !h. h IN {i:num | i < n} CROSS (H:idx->bool)
             ==> ~(tr_tensor_wires_tensor complex_ring (W:(real^2)wires)
                     (ixapp ({i | i < n} CROSS H) z h) = Cx(&0))`;
    `&n * (tr_tensor_wires_cost dist (W:(real^2)wires) - w + delta) *
     &(CARD (H:idx->bool))`]
   TR_TENSOR_ROBUST_TABLE_PLAN_PUSH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE];
      ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE];
      USE_THEN "pplan" ACCEPT_TAC;
      USE_THEN "surv" ACCEPT_TAC;
      ASM_SIMP_TAC[TR_TENSOR_ROBUST_AMPLIFY_FMT_WIRES_PI; FINITE_CROSS; FINITE_NUMSEG_LT];
      ASM_SMT_TAC[TR_TENSOR_ROBUST_AMPLIFY_CAN_ROUTE_CONGR];
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP;
                   TR_TENSOR_LAYOUT_REL_POW] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      X_GEN_TAC `u:idx` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "hr" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(SIMP_RULE[tr_tensor_tpow; TR_TENSOR_ROBUST_TPI_NE_ZERO;
                               FINITE_NUMSEG_LT; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN TR_IX_TAC];
    DISCH_THEN(X_CHOOSE_THEN `A:(idx->B,idx->C)tr_tensor_robust_table`
      (CONJUNCTS_THEN2 (LABEL_TAC "aarch") (LABEL_TAC "aplan")))] THEN
SUBGOAL_THEN `FINITE ({i:num | i < n} CROSS (H:idx->bool)) /\
                CARD ({i:num | i < n} CROSS (H:idx->bool)) = n * CARD H /\
                ~({i:num | i < n} CROSS (H:idx->bool) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT;
                 CROSS_EQ_EMPTY] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (cartesian_product (U:idx->bool) (\k. Ir:B->bool)) /\
    ~(cartesian_product (U:idx->bool) (\k. Ir:B->bool) = {}) /\
    FINITE (cartesian_product (U:idx->bool) (\k. J:C->bool)) /\
    ~(cartesian_product (U:idx->bool) (\k. J:C->bool) = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; CARTESIAN_PRODUCT_EQ_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < n} CROSS (H:idx->bool)`; `W:(real^2)wires`]
    TR_TENSOR_ROBUST_AMPLIFY_FMT_WIRES_PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN
                                        LABEL_TAC "fmtm" th) ASSUME_TAC) THEN
MP_TAC(ISPECL
   [`cartesian_product (U:idx->bool) (\k. Ir:B->bool)`;
    `cartesian_product (U:idx->bool) (\k. J:C->bool)`;
    `{i:num | i < n} CROSS (H:idx->bool)`; `W:(real^2)wires`; `delta:real`;
    `ent:real`;
    `inv(&R) * &(R * CARD (H:idx->bool)) * (w - &3 * delta) * &n +
     &n * (tr_tensor_wires_cost dist (W:(real^2)wires) - w + delta) * &(CARD H) +
     (inv(&R) * al) *
     (tr_tensor_bits (cartesian_product (U:idx->bool) (\k. Ir:B->bool)) +
      tr_tensor_bits (ixpi ({i:num | i < n} CROSS H) (\h. tr_tensor_wires_index W)))`;
    `inv(&R) * al`; `inv(&R) * be`; `p:num`;
    `A:(idx->B,idx->C)tr_tensor_robust_table`]
   TR_TENSOR_ROBUST_TABLE_DISCOUNT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "aplan" (fun th -> USE_THEN "fmtm" (fun fm ->
    STRIP_ASSUME_TAC (REWRITE_RULE[tr_tensor_robust_table_plan; fm] th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
 [ASM_SMT_TAC[TR_TENSOR_ROBUST_AMPLIFY_WIRES_TOTAL];
ASM_SMT_TAC[TR_TENSOR_BITS_LE_IFF; FINITE_CROSS; CROSS_EQ_EMPTY; REAL_OF_NUM_MUL];
MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
SUBGOAL_THEN
   `tr_tensor_bits (ixpi ({i:num | i < n} CROSS (H:idx->bool))
                     (\h. tr_tensor_wires_index (W:(real^2)wires))) =
    (&n * &(CARD H)) * tr_tensor_bits (tr_tensor_wires_index W)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_BITS_FUN; GSYM REAL_OF_NUM_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL [`&R`; `&(CARD (H:idx->bool))`; `&n`; `w:real`;
                `tr_tensor_wires_cost dist (W:(real^2)wires)`; `delta:real`;
                `al:real`; `be:real`; `&p`; `ent:real`;
                `tr_tensor_bits (cartesian_product (U:idx->bool) (\k. Ir:B->bool))`;
                `tr_tensor_bits (tr_tensor_wires_index (W:(real^2)wires))`]
    TR_TENSOR_ROBUST_AMPLIFY_PRICE_LEMMA) THEN
  ASM_SMT_TAC[REAL_OF_NUM_MUL; TR_TENSOR_BITS_PROD; TR_TENSOR_BITS_NONNEG]]);;

let TR_TENSOR_ROBUST_SLOPE = prove
 (`!g h u v.
        &0 < g /\ &0 <= h /\ &0 <= u /\ u * h < v * g
        ==> ?al be. &0 < al /\ &0 <= be /\ g = al + be * u /\ h = be * v - al`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_MUL_LNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < u + v` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(v * g - u * h) / (u + v)`; `(g + h) / (u + v)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_FIELD
     `&0 < u + v ==> g = (v * g - u * h) / (u + v) + (g + h) / (u + v) * u`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_FIELD
     `&0 < u + v ==> h = (g + h) / (u + v) * v - (v * g - u * h) / (u + v)`) THEN
    ASM_REWRITE_TAC[]]);;

let TR_TENSOR_ROBUST_AMPLIFY_CONTROLLED_MONO = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb r r'.
        tr_tensor_robust_table_controlled Ir J X Tb r /\
        (!x y. x IN X /\ y IN X /\ r x y ==> r' x y)
        ==> tr_tensor_robust_table_controlled Ir J X Tb r'`,
  ASM_SMT_TAC[tr_tensor_robust_table_controlled]);;

let TR_TENSOR_ROBUST_AMPLIFY_DIV_BY_NEG = prove
 (`!z m. (?c:int. z = Cx(real_of_int c) / Cx(&2) pow m)
         ==> tr_tensor_robust_div_by z (--(&m))`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST1_TAC) THEN
  REWRITE_TAC[tr_tensor_robust_div_by] THEN EXISTS_TAC `c:int` THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; RPOW_NEG; RPOW_POW; CX_INV; CX_POW; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let TR_TENSOR_ROBUST_AMPLIFY_DIV_BY_POS = prove
 (`!z m. (?c:int. z = Cx(&2) pow m * Cx(real_of_int c))
         ==> tr_tensor_robust_div_by z (&m)`,
  ASM_SIMP_TAC[tr_tensor_robust_div_by; int_of_num_th; RPOW_POW; CX_POW]);;
