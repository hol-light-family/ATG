(* ========================================================================= *)
(* The sensor product formula for a general number field K, completing the   *)
(* sensor laws (the general version of                                       *)
(* RH/rh_activation_sensor_product_formula.ml, which is the case K = Q       *)
(* and whose last two laws have integer sensors). Damping a sensor           *)
(* (lowering all intercepts, then the head branch and the non-row side taps  *)
(* further) is paid by half-line fees beyond a valid cut; the barred limits  *)
(* exist (prices are trapped in a compact interval), are monotone and        *)
(* convex in a common lowering; every sensor family over O_K has an          *)
(* archimedean account; for the last law the product formula is applied to   *)
(* all sensors with intercept penalties (ERH_ACTIVATION_ARCH_PF_SENSOR),     *)
(* the non-uniform penalties are restored with the mask and dummy            *)
(* estimates, t goes to infinity and the old shifts are restored with their  *)
(* charge bound.                                                             *)
(*                                                                           *)
(*   ERH_ACTIVATION_SENSORS_LAW       the five sensor laws                   *)
(*                                                                           *)
(* Encoding (RH/erh_activation_sensor_law.ml,                                *)
(* RH/erh_activation_arch_sensor.ml, RH/erh_primes_digit_width.ml).          *)
(* ERH_ACTIVATION_SENSORS_LAW is the conjunction of the five sensor laws,    *)
(* for all types R, A, K. The first three laws are                           *)
(* RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO, _BAR_MONO and               *)
(* _CONVEX of RH/rh_activation_sensor_product_formula.ml; they and the       *)
(* other lemmas RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_... that do not depend  *)
(* on K are stated for any coefficient ring there. The number-field lemmas   *)
(* are ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED, _PF_PRICE and _PF_BAR  *)
(* of this file, with the width bound on O_K                                 *)
(* (erh_width_le (ring_of_integers k)), ERH_WIDTH_LE_OF_PLACE of             *)
(* RH/erh_primes_digit_width.ml (the width bound in the proof of             *)
(* ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED is the sum of the values    *)
(* of the infinite places on the signals) and                                *)
(* ERH_ACTIVATION_ARCH_PF_SENSOR of RH/erh_activation_arch_sensor.ml.        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_sensor_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_mask_integrable.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_activation_mask_price_api.ml";;
needs "RH/rh_activation_mask_price_convex.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/erh_activation_arch_sensor.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the number-field parts of the sensor laws over O_K.      *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED = prove
 (`!(k:K ring) (a:A ring) (S:(idx,K)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(K->A))).
        number_field k /\
        rh_pricing (ring_of_integers k) a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S
        ==> ?U. &0 <= U /\ erh_activation_sensors_charged k a S V pr U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. !i. i IN rh_activation_sensors_i (S:(idx,K)rh_activation_sensors)
            ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S i)
                  (d i)`
  (X_CHOOSE_TAC `d:idx->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[RH_ACTIVATION_TENT_EXISTS_VALID_CUT; rh_activation_sensors;
      rh_activation_sensors_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN rh_activation_sensors_i (S:(idx,K)rh_activation_sensors)
                    ==> &0 < (d:idx->real) i`
  ASSUME_TAC THENL [ASM_MESON_TAC[rh_activation_tent_valid_cut]; ALL_TAC] THEN
  SUBGOAL_THEN `!(x:K) w. w IN infinite_places (k:K ring) ==> &0 <= w x`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[infinite_places; FORALL_IN_IMAGE; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (infinite_places (k:K ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  ABBREV_TAC
   `h = \j. sum (rh_view_carrier (V:(real^2)view))
              (\l. sum (infinite_places (k:K ring))
                     (\w. w (rh_activation_sensors_z
                               (S:(idx,K)rh_activation_sensors) j l)))` THEN
  SUBGOAL_THEN `!j. &0 <= (h:idx->real) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE];
    ALL_TAC] THEN
  EXISTS_TAC `sum (rh_activation_sensors_i (S:(idx,K)rh_activation_sensors))
                (\j. (h:idx->real) j / d j) +
              &4 * sum (rh_activation_sensors_i S) (\j. &1 / d j)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[erh_activation_sensors_charged] THEN
  MAP_EVERY EXISTS_TAC [`h:idx->real`; `\j:idx. &0`; `d:idx->real`] THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ERH_WIDTH_LE_OF_PLACE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[rh_activation_sensors_over]; ALL_TAC] THEN
    X_GEN_TAC `w:K->real` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(h:idx->real) j` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "h" THEN ASM_SMT_TAC[REAL_LE_TRANS; SUM_POS_BOUND; SUM_POS_LE];
      MP_TAC(SPEC `(h:idx->real) j` REAL_EXP_LE_X) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`T1:(idx,K)rh_activation_sensors`; `u:real`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_NEG_0; REAL_EXP_0] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `a:A ring`;
                 `S:(idx,K)rh_activation_sensors`;
                 `T1:(idx,K)rh_activation_sensors`; `V:(real^2)view`;
                 `pr:(A->real)#(plane_price#(K->A))`;
                 `\j:idx. u * (h:idx->real) j`; `d:idx->real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_LOWER) THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[REAL_ARITH `(a + b) - b:real = a`]);;

let ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_PRICE = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (V:(real^2)view) (S:(idx,K)rh_activation_sensors) (h:idx->real)
    (R:idx->real) (d:idx->real) (D:(K->bool)->bool) (M:real) (c:real).
        number_field k /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
        (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
        (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers k)
                     (rh_activation_sensors_z S j l) (h j)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j)
                   (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c
        ==> ?C. !t. &0 < t
                    ==> ?av price.
                          (!v. v IN D
                               ==> rh_cold_price_sample a H k i (c / t) v (av v)
                                     (price v)) /\
                          M * rh_activation_sensors_price (ring_of_integers k) a
                                (rh_activation_sensors_lower S
                                   (\j. c / M * (h j + R j))) V
                                (erh_cold_price_global a H i) t <=
                          sum D (\v. tr_arith_place_weight k (INR v) *
                                     rh_activation_sensors_price
                                       (ring_of_integers k) a S V
                                       (erh_cold_price_sample_pricing k v i
                                          (av v) (price v)) t) +
                          c / t * C +
                          c * (&4 * sum (rh_activation_sensors_i S)
                                         (\j. exp(--(R j)) / d j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `a:A ring`;
                 `S:(idx,K)rh_activation_sensors`;
                 `V:(real^2)view`; `erh_cold_price_global (a:A ring) H (i:K->A)`;
                 `c / M`; `\j:idx. c / M * ((h:idx->real) j + (R:idx->real) j)`;
                 `\j:idx. c / M * exp(--((R:idx->real) j))`; `d:idx->real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_RESTORE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; ERH_COLD_PRICE_GLOBAL; REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:idx->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:(idx,K)rh_activation_sensors`; `V:(real^2)view`;
                 `h:idx->real`; `R:idx->real`; `dl:idx->real`; `a:A ring`;
                 `H:plane_price`; `k:K ring`; `i:K->A`]
    ERH_ACTIVATION_ARCH_PF_SENSOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ERH_WIDTH_LE_PLACE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `Sd = rh_activation_sensors_damp (S:(idx,K)rh_activation_sensors)
           (\j. c / M * ((h:idx->real) j + (R:idx->real) j))
           (\j. c / M * exp(--(R j))) (\j. c / M * (dl:idx->real) j)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`D:(K->bool)->bool`; `M:real`; `c:real`; `t:real`;
    `rh_activation_sensors_price (ring_of_integers (k:K ring)) (a:A ring) Sd V
       (erh_cold_price_global a H (i:K->A)) t + rh_activation_sensors_dummy Sd t`;
    `\(v:K->bool) (av:A->real) (price:plane_price).
        rh_activation_sensors_price (ring_of_integers (k:K ring)) (a:A ring)
          (S:(idx,K)rh_activation_sensors) V
          (erh_cold_price_sample_pricing k v (i:K->A) av price) t +
        rh_activation_sensors_dummy S t`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRESS_EQ;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_DAMP; ERH_COLD_PRICE_SAMPLE_PRICING;
      REAL_LE_DIV; ERH_COLD_PRICE_GLOBAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->A->real`
    (X_CHOOSE_THEN `price:(K->bool)->plane_price`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "le")))) THEN
  MAP_EVERY EXISTS_TAC [`av:(K->bool)->A->real`;
                        `price:(K->bool)->plane_price`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_dummy (S:(idx,K)rh_activation_sensors) t`;
    `rh_activation_sensors_price (ring_of_integers (k:K ring)) (a:A ring) Sd V
       (erh_cold_price_global a H (i:K->A)) t`;
    `rh_activation_sensors_dummy (Sd:(idx,K)rh_activation_sensors) t`;
    `sum (rh_activation_sensors_i (S:(idx,K)rh_activation_sensors))
         (\j. (c / M * exp(--((R:idx->real) j))) / (d:idx->real) j)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "le" MP_TAC THEN ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_RMUL];
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < M ==> M * (c * inv M * s) = c * s`) THEN
    ASM_SIMP_TAC[]]);;

let ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_BAR = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (V:(real^2)view) (S:(idx,K)rh_activation_sensors) (h:idx->real)
    (R:idx->real) (d:idx->real) (D:(K->bool)->bool) (M:real) (c:real)
    (Bv:(K->bool)->real).
        number_field k /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S /\
        (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
        (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers k)
                     (rh_activation_sensors_z S j l) (h j)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j)
                   (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c /\
        (!e. &0 < e
             ==> eventually
                   (\t. !v av price.
                          v IN D /\
                          rh_cold_price_sample a H k i (c / t) v av price /\
                          &0 <= c / t
                          ==> rh_activation_sensors_price (ring_of_integers k) a
                                S V (erh_cold_price_sample_pricing k v i av price)
                                t
                              <= Bv v + e)
                   rh_activation_bar_filter)
        ==> M * rh_activation_sensors_bar (ring_of_integers k) a
                  (rh_activation_sensors_lower S (\j. c / M * (h j + R j))) V
                  (erh_cold_price_global a H i) <=
            sum D (\v. tr_arith_place_weight k (INR v) * Bv v) +
            c * (&4 * sum (rh_activation_sensors_i S) (\j. exp(--(R j)) / d j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_PRICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "C")) THEN
  ABBREV_TAC `B0 = sum D (\v. tr_arith_place_weight (k:K ring) (INR v) *
                              (Bv:(K->bool)->real) v) +
                   c * (&4 * sum (rh_activation_sensors_i
                                    (S:(idx,K)rh_activation_sensors))
                                 (\j. exp(--((R:idx->real) j)) /
                                      (d:idx->real) j))` THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_RID] THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\t. M * rh_activation_sensors_price (ring_of_integers (k:K ring)) (a:A ring)
               (rh_activation_sensors_lower (S:(idx,K)rh_activation_sensors)
                  (\j. c / M * ((h:idx->real) j + (R:idx->real) j))) V
               (erh_cold_price_global a H (i:K->A)) t`;
    `\t. (B0 + e) + c / t * C`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC[ETA_AX; tendsto_real_def] THEN
    MATCH_MP_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER; ERH_COLD_PRICE_GLOBAL];
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    SUBGOAL_THEN `&0 = &0 * C` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_RMUL THEN
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INV_ZERO];
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / M` o check (fun th ->
    can (find_term ((=) `Bv:(K->bool)->real`)) (concl th) &&
    is_forall (concl th))) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "C" (MP_TAC o SPEC `t:real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->A->real`
    (X_CHOOSE_THEN `price:(K->bool)->plane_price` STRIP_ASSUME_TAC)) THEN
  TRANS_TAC REAL_LE_TRANS `sum D (\v. tr_arith_place_weight (k:K ring) (INR v) *
    ((Bv:(K->bool)->real) v + e / M)) + c / t * C + c * (&4 * sum
    (rh_activation_sensors_i (S:(idx,K)rh_activation_sensors)) (\j. exp(--((R:idx->real)
    j)) / (d:idx->real) j))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
      `x <= s1 + e + f ==> s1 <= s2 ==> x <= s2 + e + f`)) THEN
    ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL; TR_ARITH_PLACE_WEIGHT_POS;
      tr_arith_place; IN_IMAGE; REAL_LE_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB] THEN ASM_SIMP_TAC[SUM_ADD; SUM_RMUL] THEN
  ASM_SMT_TAC[REAL_DIV_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Sensor laws from the mask estimates and the product formula.              *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_SENSORS_LAW = prove
 (`(!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> limit euclideanreal (rh_activation_sensors_price r a S V pr)
                  (rh_activation_sensors_bar r a S V pr)
                  rh_activation_bar_filter) /\
    (!(r:R ring) (a:A ring) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A)))
      (S:(idx,R)rh_activation_sensors) (T':(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!j. j IN rh_activation_sensors_i S
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent S j) x
                      <= &0) \/
                 (?t. rh_activation_sensors_has T'
                        (rh_activation_sensors_z S j) t /\
                      !x. rh_activation_tent_w (rh_activation_sensors_tent S j)
                            x <= max (rh_activation_tent_w t x) (&0)))
        ==> rh_activation_sensors_bar r a S V pr <=
            rh_activation_sensors_bar r a T' V pr) /\
    (!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
      (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T'
        ==> (\x. rh_activation_sensors_bar r a
                   (rh_activation_sensors_append S
                      (rh_activation_sensors_lower T' (\j. x))) V pr)
            real_convex_on {x | &0 <= x}) /\
    (!(k:K ring) (a:A ring) (S:(idx,K)rh_activation_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(K->A))).
        number_field k /\ rh_pricing (ring_of_integers k) a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) S
        ==> ?U. &0 <= U /\ erh_activation_sensors_charged k a S V pr U) /\
    (!(a:A ring) (H:plane_price) (k:K ring)
      (i:K->A) (V:(real^2)view) (S:(idx,K)rh_activation_sensors)
      (T':(idx,K)rh_activation_sensors) (U:real) (h:real) (R:real)
      (M:real) (c:real) (d:idx->real) (D:(K->bool)->bool)
      (Bv:(K->bool)->real).
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          S /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          T' /\
        erh_activation_sensors_charged k a S V (erh_cold_price_global a H i)
          U /\
        &0 <= h /\ &0 <= R /\
        (!j l. j IN rh_activation_sensors_i T' /\ l IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers k)
                     (rh_activation_sensors_z T' j l) h) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent T' j)
                                              (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c /\
        (!e. &0 < e
             ==> eventually
                   (\t. !v av price.
                          v IN D /\
                          rh_cold_price_sample a H k i (c / t) v av price /\
                          &0 <= c / t
                          ==> rh_activation_sensors_price
                                (ring_of_integers k) a
                                (rh_activation_sensors_append S T') V
                                (erh_cold_price_sample_pricing k v i av price)
                                t
                              <= Bv v + e)
                   rh_activation_bar_filter)
        ==> M * rh_activation_sensors_bar (ring_of_integers k) a
                  (rh_activation_sensors_append S
                     (rh_activation_sensors_lower T' (\j. c / M * (h + R))))
                  V (erh_cold_price_global a H i) <=
            sum D (\v. tr_arith_place_weight k (INR v) * Bv v) +
            c * (U + &4 * sum (rh_activation_sensors_i T')
                              (\j. exp(--R) / d j)))`,
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_MONO];
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CONVEX];
    ASM_SMT_TAC[ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [erh_activation_sensors_charged]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:idx->real` (X_CHOOSE_THEN `R1:idx->real`
    (X_CHOOSE_THEN `d1:idx->real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
                 `k:K ring`; `i:K->A`; `V:(real^2)view`;
                 `rh_activation_sensors_append (S:(idx,K)rh_activation_sensors) T'`;
                 `rh_activation_sensors_elim (h1:idx->real) (\j:idx. h:real)`;
                 `rh_activation_sensors_elim (R1:idx->real) (\j:idx. R:real)`;
                 `rh_activation_sensors_elim (d1:idx->real) (d:idx->real)`;
                 `D:(K->bool)->bool`; `M:real`; `c:real`; `Bv:(K->bool)->real`]
    ERH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_BAR) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND;
               RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ELIM_LOWER;
               RH_ACTIVATION_SENSORS_LOWER_APPEND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY;
      RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM; RH_ACTIVATION_SENSORS_ELIM;
      REAL_LE_ADD] THEN
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_ELIM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_SUM_APPEND; RH_ACTIVATION_SENSORS_ELIM;
               RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_activation_sensors_lower (T':(idx,K)rh_activation_sensors)
       (\j. c / M * (h + R))`; `c / M`]) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER;
               REAL_LT_IMP_LE; REAL_LT_DIV] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LAW_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
       (rh_activation_sensors_append
          (rh_activation_sensors_lower (S:(idx,K)rh_activation_sensors)
             (\j. c / M * ((h1:idx->real) j + (R1:idx->real) j)))
          (rh_activation_sensors_lower (T':(idx,K)rh_activation_sensors)
             (\j. c / M * (h + R)))) V
       (erh_cold_price_global a H (i:K->A))`;
    `sum (rh_activation_sensors_i (S:(idx,K)rh_activation_sensors))
         (\j. exp(--((R1:idx->real) j)) / (d1:idx->real) j)`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M * (c / M * (U - &4 * sum (rh_activation_sensors_i
    (S:(idx,K)rh_activation_sensors)) (\j. exp(--((R1:idx->real) j)) / (d1:idx->real)
    j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < M ==> M * (c / M * x) = c * x`) THEN
    ASM_SIMP_TAC[]]);;
