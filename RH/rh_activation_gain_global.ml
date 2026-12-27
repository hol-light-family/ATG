(* ========================================================================= *)
(* Deriving activation from thermal comparisons (K = Q). A design of knobs   *)
(* (small independent profile changes of the new sensors, with directions    *)
(* per finite place) is covered place by place by the requested tags; the    *)
(* thermal comparison and the product formula of the sensor laws bound the   *)
(* penalized cold cost by the weighted step costs, and the differentiation   *)
(* lemma (RH_ACTIVATION_GAIN_PENALTY_BOUND of                                *)
(* RH/rh_activation_gain_variation.ml) charges the gains against the         *)
(* archimedean expenses.                                                     *)
(*                                                                           *)
(*   RH_ACTIVATION_GAIN_LAW      the activation bound                        *)
(*                                                                           *)
(* The theorem is the activation bound itself (no constant names it; the     *)
(* notes on its encoding are in RH/rh_activation_gain_statement.ml); it is   *)
(* polymorphic in the types A of the field of the cold price and K of the    *)
(* number field.                                                             *)
(*                                                                           *)
(* Encoding (RH/rh_activation_gain_thermal.ml,                               *)
(* RH/rh_activation_gain_statement.ml and RH/rh_activation_sensor_law.ml).   *)
(* The thermal comparison is not a hypothesis: the proof cites the theorem   *)
(* RH_ACTIVATION_GAIN_THERMAL (RH/rh_activation_gain_final.ml, which this    *)
(* file also needs). The sensor laws are not a hypothesis either: the proof  *)
(* cites the theorem RH_ACTIVATION_SENSORS_LAW                               *)
(* (RH/rh_activation_sensor_product_formula.ml, which this file also needs)  *)
(* for its convexity and its product formula, and its consequences           *)
(* RH_ACTIVATION_SENSORS_BAR_APPEND_MONO, _BAR_APPEND_LE (of that file), at  *)
(* the coefficient ring O_K = Z (:int), the field type (:A) of the cold      *)
(* prices and the number field type (:K).                                    *)
(* The design is internal to the proof: the knobs are the pairs ixpair j k   *)
(* of a new sensor j and a knob k of its perturbation                        *)
(* (RH_ACTIVATION_GAIN_PERTURB), the finite places of the design are the     *)
(* places of the model of Q above the primes of the certificates             *)
(* rh_activation_gain_gains (one place, of weight 1, above each prime:       *)
(* RH_ACTIVATION_GAIN_GLOBAL_P_PLACE and _PLACES), and the cover of the      *)
(* design is RH_ACTIVATION_GAIN_GLOBAL_COVER (the knobs of one sensor whose  *)
(* certificates use the prime are enumerated by an initial segment of num).  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_thermal.ml";;
needs "RH/rh_activation_gain_variation.ml";;
needs "RH/rh_activation_gain_perturb.ml";;
needs "Tensor/tr_arith_place_product.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/rh_activation_gain_final.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: lowered sensors, the cover of a place step, the places above the  *)
(* certificate primes, monotonicity of the limit price in appended sensors   *)
(* with the same indices and signals.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_GLOBAL_COVER = prove
 (`!(S:rh_int_sensors) (V:(real^2)view) (p:num) (c:real)
    (z:idx->int) (t0:rh_activation_tent) (d:real) (u:real) (peak:real)
    (rho:real) (dl:real) (ix:idx->bool) (center:idx->real)
    (tnt:(idx->real)->rh_activation_tent) (region:(idx->real)->bool)
    (th:idx->real) (ph:idx->real) (E:idx->num->bool) (nn:idx->num->num).
     rh_activation_gain_perturb t0 d u peak rho (dl / &2) ix center tnt region /\
     th IN region /\ ph IN region /\ &0 < dl /\ &0 < d /\
     (!k. k IN ix
          ==> th k - ph k =
              c * (if p IN E k then &(nn k p) * rh_primes_d_log p else &0)) /\
     (!k. k IN ix /\ p IN E k
          ==> nn k p <= p /\
              rh_bose_vtag integer_ring
                (rh_activation_sensors_bose integer_ring S V) p (nn k p) z
                (\g. !P:real^2.
                       d <= P$1 /\ P$1 <= u /\
                       abs(lib_rlog (P$1) - lib_rlog (center k)) <= rho
                       ==> rh_activation_tent_w t0 (P$1) + dl <=
                           rh_pl_fun g P))
     ==> rh_activation_gain_covered S V p c z (tnt th) (tnt ph)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_gain_perturb]) THEN
  SUBGOAL_THEN `FINITE {k | k IN ix /\ p IN (E:idx->num->bool) k}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{k | k IN ix /\ p IN (E:idx->num->bool) k}`;
                 `CARD {k | k IN ix /\ p IN (E:idx->num->bool) k}`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `N = CARD {k | k IN ix /\ p IN (E:idx->num->bool) k}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rh_activation_gain_covered] THEN
  EXISTS_TAC `{m:num | m < N}` THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  EXISTS_TAC `\m. (nn:idx->num->num) ((f:num->idx) m) p` THEN
  EXISTS_TAC `\m. (\g. !P:real^2.
                       d <= P$1 /\ P$1 <= u /\
                       abs(lib_rlog (P$1) - lib_rlog ((center:idx->real) ((f:num->idx) m))) <= rho
                       ==> rh_activation_tent_w t0 (P$1) + dl <=
                           rh_pl_fun g P)` THEN
  EXISTS_TAC `dl / &2` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC]) THEN
  (X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`th:idx->real`; `ph:idx->real`; `(P:real^2)$1`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `p IN (E:idx->num->bool) k` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:idx` o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "?!")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o EXISTENCE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp (concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "log")) (concl th))) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:pl` THEN DISCH_THEN(MP_TAC o SPEC `P:real^2`) THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1 /\ &0 < (center:idx->real) k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN ASM_REAL_ARITH_TAC));;

let RH_ACTIVATION_GAIN_GLOBAL_P_PLACE = prove
 (`!(k:K ring) p.
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        prime p
        ==> ?v. tr_arith_p_place k p = {v}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_SIMP_TAC[GSYM TR_ARITH_FIN_PLACE_P_PLACE_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_arith_p_place (k:K ring) p) /\
                CARD (tr_arith_p_place k p) <= 1` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CARD_LE_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:K->bool`) THEN EXISTS_TAC `v:K->bool` THEN
  ASM SET_TAC[]);;

let RH_ACTIVATION_GAIN_GLOBAL_PLACES = prove
 (`!(k:K ring) (Dpr:num->bool) (F:num->real).
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        FINITE Dpr /\ (!p. p IN Dpr ==> prime p)
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        tr_arith_fin_place_res_prime k v IN Dpr} /\
            (~(Dpr = {})
             ==> ~({v | v IN tr_arith_fin_place k /\
                        tr_arith_fin_place_res_prime k v IN Dpr} = {})) /\
            sum {v | v IN tr_arith_fin_place k /\
                     tr_arith_fin_place_res_prime k v IN Dpr}
                (\v. tr_arith_place_weight k (INR v) *
                     F (tr_arith_fin_place_res_prime k v)) =
            sum Dpr F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN Dpr ==> ?v. tr_arith_p_place (k:K ring) p = {v}`
  MP_TAC THENL
   [ASM_MESON_TAC[RH_ACTIVATION_GAIN_GLOBAL_P_PLACE]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `pl:num->K->bool`) THEN
  SUBGOAL_THEN
   `{v | v IN tr_arith_fin_place (k:K ring) /\
         tr_arith_fin_place_res_prime k v IN Dpr} =
    IMAGE (pl:num->K->bool) Dpr`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `v:K->bool` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `tr_arith_fin_place_res_prime (k:K ring) v`) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_SING; tr_arith_p_place; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_SING; tr_arith_p_place; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN Dpr
        ==> (pl:num->K->bool) p IN tr_arith_fin_place (k:K ring) /\
            tr_arith_fin_place_res_prime k (pl p) = p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    ASM_SIMP_TAC[EXTENSION; IN_SING; tr_arith_p_place; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM; TR_ARITH_PLACE_RAT_WEIGHT; tr_arith_place;
    IN_IMAGE]);;

let RH_ACTIVATION_GAIN_GLOBAL_BAR_MONO = prove
 (`!(a:A ring) (S:rh_int_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(int->A)))
    (T1:rh_int_sensors) (T2:rh_int_sensors).
        rh_pricing integer_ring a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\ rh_activation_sensors S /\
        rh_activation_sensors T1 /\ rh_activation_sensors T2 /\
        rh_activation_sensors_i T2 = rh_activation_sensors_i T1 /\
        rh_activation_sensors_z T2 = rh_activation_sensors_z T1 /\
        (!j s. j IN rh_activation_sensors_i T1
               ==> rh_activation_tent_w (rh_activation_sensors_tent T1 j) s <=
                   max (rh_activation_tent_w (rh_activation_sensors_tent T2 j) s)
                       (&0))
        ==> rh_activation_sensors_bar integer_ring a
              (rh_activation_sensors_append S T1) V pr <=
            rh_activation_sensors_bar integer_ring a
              (rh_activation_sensors_append S T2) V pr`,
  ASM_SMT_TAC[RH_ACTIVATION_SENSORS_BAR_APPEND_MONO; rh_activation_sensors_over; INTEGER_RING;
    rh_activation_sensors_has]);;

(* ------------------------------------------------------------------------- *)
(* Activation from thermal comparisons.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_LAW = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
     (V:(real^2)view) (S:rh_int_sensors)
     (T':rh_int_sensors) (U:real) (h:real) (r:real)
     (peak:real) (d:idx->real) (u:idx->real).
        number_field k /\ extension_degree (subfield_generated k {},k) I = 1 /\
        algebraically_closed_field a /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_sensors T' /\
        rh_activation_sensors_charged a S V (rh_cold_price_global a H k i) U /\
        &0 <= U /\ &0 <= h /\ &0 < r /\ &0 < peak /\
        (!j l. j IN rh_activation_sensors_i T' /\ l IN rh_view_carrier V
               ==> rh_width_le (rh_activation_sensors_z T' j l) h) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent_window (rh_activation_sensors_tent T' j)
                                           (d j) (u j) peak) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_gain_gains S V (rh_activation_sensors_z T' j)
                   (rh_activation_sensors_tent T' j) (d j) (u j) (h + r))
        ==> r / &2 *
            (rh_activation_sensors_bar integer_ring a
               (rh_activation_sensors_append S T') V
               (rh_cold_price_global a H k i) -
             rh_activation_sensors_bar integer_ring a S V
               (rh_cold_price_global a H k i)) <=
            peak * (U + &4 * exp(--(r / &2)) *
                        sum (rh_activation_sensors_i T') (\j. &1 / d j))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_pricing integer_ring (a:A ring)
                  (rh_cold_price_global a H (k:K ring) i)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_COLD_PRICE_GLOBAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!T1:rh_int_sensors.
       rh_activation_sensors T1
       ==> rh_activation_sensors_over integer_ring (rh_view_carrier (V:(real^2)view)) T1`
  ASSUME_TAC THENL
   [SIMP_TAC[rh_activation_sensors_over; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
  ASM_CASES_TAC `rh_activation_sensors_i (T':rh_int_sensors) = {}`
  THENL
   [MP_TAC(ISPECL [`integer_ring`; `a:A ring`; `S:rh_int_sensors`;
                   `V:(real^2)view`; `rh_cold_price_global (a:A ring) H (k:K ring) i`;
                   `T':rh_int_sensors`] RH_ACTIVATION_SENSORS_BAR_APPEND_LE) THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; SUM_CLAUSES; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= p * U /\ &0 <= q * (y - x) ==> q * (x - y) <= p * U`) THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (ABBREV_TAC `TI = rh_activation_sensors_i (T':rh_int_sensors)`) THEN
  (SUBGOAL_THEN `FINITE (TI:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
    [rh_activation_gain_gains]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`rho:idx->real`; `dl:idx->real`; `Dg:idx->real->num->bool`;
    `ng:idx->real->num->num`] THEN
  DISCH_THEN(LABEL_TAC "gains") THEN
  SUBGOAL_THEN
   `!j. j IN (TI:idx->bool)
        ==> ?ix center tnt region.
              rh_activation_gain_perturb
                (rh_activation_sensors_tent (T':rh_int_sensors) j)
                (d j) (u j) peak ((rho:idx->real) j) ((dl:idx->real) j / &2)
                ix center tnt region`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_GAIN_PERTURB; REAL_HALF; rh_activation_sensors];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`IX:idx->idx->bool`; `CEN:idx->idx->real`;
    `TNT:idx->(idx->real)->rh_activation_tent`; `REG:idx->(idx->real)->bool`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[rh_activation_gain_perturb; IN_REAL_INTERVAL] th))) THEN
  (SUBGOAL_THEN
   `!j. j IN (TI:idx->bool)
        ==> ?e. &0 < e /\
                !th. (!kk. kk IN (IX:idx->idx->bool) j ==> abs(th kk) < e)
                     ==> th IN (REG:idx->(idx->real)->bool) j`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:idx->real` (LABEL_TAC "ee"))) THEN
  (SUBGOAL_THEN
   `!th:idx->real.
        rh_activation_sensors
          (rh_activation_sensors_mk TI
             (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
             (rh_activation_sensors_z (T':rh_int_sensors)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_activation_sensors; rh_activation_sensors_i; rh_activation_sensors_tent];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE (ixsigma (TI:idx->bool) (IX:idx->idx->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `DU = UNIONS (IMAGE (\x:idx. (Dg:idx->real->num->bool) (ixfst x)
                                 ((CEN:idx->idx->real) (ixfst x) (ixsnd x)))
                       (ixsigma (TI:idx->bool) (IX:idx->idx->bool)))` THEN
  SUBGOAL_THEN `FINITE (DU:num->bool) /\ (!p. p IN DU ==> prime p) /\ ~(DU = {})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "DU" THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE; EMPTY_UNIONS;
      NOT_FORALL_THM; NOT_IMP; FINITE_IMAGE] THEN
    REWRITE_TAC[TR_BASIC_IN_IXSIGMA; LEFT_IMP_EXISTS_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      ASM_SMT_TAC[TR_BASIC_IXPAIR];
      UNDISCH_TAC `~((TI:idx->bool) = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN DISCH_THEN(X_CHOOSE_TAC `j:idx`) THEN
      SUBGOAL_THEN `?kk. kk IN (IX:idx->idx->bool) j` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ixpair j kk` THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`j:idx`; `kk:idx`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[TR_BASIC_IXPAIR; MEMBER_NOT_EMPTY] THEN ASM_SMT_TAC[SUM_CLAUSES]];
    ALL_TAC] THEN
  ABBREV_TAC `PL = {v | v IN tr_arith_fin_place (k:K ring) /\
                        tr_arith_fin_place_res_prime k v IN (DU:num->bool)}` THEN
  SUBGOAL_THEN `(PL:(K->bool)->bool) SUBSET tr_arith_fin_place k` ASSUME_TAC THENL
   [EXPAND_TAC "PL" THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `M = sum (PL:(K->bool)->bool)
                      (\v. tr_arith_place_weight (k:K ring) (INR v))` THEN
  SUBGOAL_THEN `FINITE (PL:(K->bool)->bool) /\ ~(PL = {}) /\ &0 < M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `DU:num->bool`; `\p:num. &1`]
      RH_ACTIVATION_GAIN_GLOBAL_PLACES) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RID; REAL_OF_NUM_LT; CARD_EQ_0;
                 ARITH_RULE `0 < n <=> ~(n = 0)`];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `AA = \(v:K->bool) (x:idx).
           if tr_arith_fin_place_res_prime (k:K ring) v IN
              (Dg:idx->real->num->bool) (ixfst x) ((CEN:idx->idx->real) (ixfst x) (ixsnd x))
           then &((ng:idx->real->num->num) (ixfst x) (CEN (ixfst x) (ixsnd x))
                    (tr_arith_fin_place_res_prime k v)) *
                rh_primes_d_log (tr_arith_fin_place_res_prime k v)
           else &0` THEN
  MP_TAC(ISPECL
   [`ixsigma (TI:idx->bool) (IX:idx->idx->bool)`;
    `{th:idx->real | !j. j IN (TI:idx->bool)
                         ==> (\kk. th (ixpair j kk)) IN (REG:idx->(idx->real)->bool) j}`;
    `\th:idx->real.
        rh_activation_sensors_bar integer_ring (a:A ring)
          (rh_activation_sensors_append (S:rh_int_sensors)
             (rh_activation_sensors_mk TI
                (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
                (rh_activation_sensors_z T')))
          (V:(real^2)view) (rh_cold_price_global a H (k:K ring) i)`;
    `\(th:idx->real) (t:real).
        rh_activation_sensors_bar integer_ring (a:A ring)
          (rh_activation_sensors_append (S:rh_int_sensors)
             (rh_activation_sensors_lower
                (rh_activation_sensors_mk TI
                   (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
                   (rh_activation_sensors_z T'))
                (\j. t)))
          (V:(real^2)view) (rh_cold_price_global a H (k:K ring) i)`;
    `PL:(K->bool)->bool`; `\v:K->bool. tr_arith_place_weight (k:K ring) (INR v)`;
    `AA:(K->bool)->idx->real`; `peak:real`; `h + r / &2`; `r / &2`;
    `U + &4 * sum (TI:idx->bool) (\j. exp(--(r / &2)) / d j)`;
    `rh_activation_sensors_bar integer_ring (a:A ring)
       (rh_activation_sensors_append (S:rh_int_sensors) T')
       (V:(real^2)view) (rh_cold_price_global a H (k:K ring) i)`;
    `rh_activation_sensors_bar integer_ring (a:A ring) (S:rh_int_sensors)
       (V:(real^2)view) (rh_cold_price_global a H (k:K ring) i)`;
    `M:real`]
   RH_ACTIVATION_GAIN_PENALTY_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[real_div; SUM_LMUL; REAL_MUL_LID]]) THEN
  (REPEAT CONJ_TAC) THENL
  [(REWRITE_TAC[rh_activation_gain_lowering; IN_ELIM_THM] THEN REPEAT CONJ_TAC) THENL
  [(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_tent;
                  rh_activation_sensors_z] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max b (&0)`) THEN
  FIRST_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_ACTIVATION_GAIN_PERTURB_MONO) o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA]);
   (X_GEN_TAC `x:idx->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 RH_ACTIVATION_SENSORS_LAW))) THEN
  ASM_SIMP_TAC[]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j s. j IN (TI:idx->bool)
          ==> rh_activation_tent_w
                (rh_activation_tent_lower
                  ((TNT:idx->(idx->real)->rh_activation_tent) j
                     (\kk. x (ixpair j kk))) t) s =
              rh_activation_tent_w (TNT j (\kk. y (ixpair j kk))) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_ACTIVATION_GAIN_PERTURB_SHIFT) o
      C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_LOWER; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY;
    rh_activation_sensors_i; rh_activation_sensors_tent; rh_activation_sensors_z] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC)];
   (EXISTS_TAC `inf (IMAGE (ee:idx->real)
                     (TI:idx->bool))` THEN
  ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:idx->real` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  USE_THEN "ee" (MATCH_MP_TAC o CONJUNCT2 o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixpair j kk` o check (fun th ->
    is_forall (concl th) && can (find_term ((=) `x:idx->real`)) (concl th))) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA]);
   (X_GEN_TAC `x:idx->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSORS_BAR_APPEND_LE THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_LOWER; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY;
    rh_activation_sensors_i; rh_activation_sensors_tent] THEN
  MAP_EVERY X_GEN_TAC [`j:idx`; `s:real`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_LOWER] THEN
  MATCH_MP_TAC(REAL_ARITH `w <= p /\ &0 < p ==> w - max p (&0) <= &0`) THEN
  ASM_SIMP_TAC[]);
   (X_GEN_TAC `x:idx->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_tent;
                  rh_activation_sensors_z] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `&0 < rh_activation_tent_w (rh_activation_sensors_tent (T':rh_int_sensors) j) s` THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max b (&0)`) THEN ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC]);
   (ASM_REAL_ARITH_TAC);
   (ASM_REAL_ARITH_TAC);
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
  MATCH_MP_TAC TR_ARITH_PLACE_WEIGHT_POS THEN
  ASM_REWRITE_TAC[tr_arith_place; IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
  EXISTS_TAC `v:K->bool` THEN ASM SET_TAC[]);
   (X_GEN_TAC `x:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` (X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC)) THEN
  EXPAND_TAC "AA" THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  MP_TAC(ISPECL [`k:K ring`; `(DU:num->bool)`;
                 `\p:num. if p IN (Dg:idx->real->num->bool) j ((CEN:idx->idx->real) j kk)
                          then &((ng:idx->real->num->num) j (CEN j kk) p) *
                               rh_primes_d_log p
                          else &0`] RH_ACTIVATION_GAIN_GLOBAL_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN (DU:num->bool) /\ p IN (Dg:idx->real->num->bool) j ((CEN:idx->idx->real) j kk)} =
    Dg j (CEN j kk)` SUBST1_TAC THENL
   [EXPAND_TAC "DU" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `p:num` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ixpair j kk` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXSIGMA];
    ALL_TAC] THEN
  REMOVE_THEN "gains" (MP_TAC o SPEC `(CEN:idx->idx->real) j kk` o CONJUNCT2 o
    CONJUNCT2 o C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH
   `x = y ==> h + r <= x ==> (h + r / &2) + r / &2 <= y`) THEN
  REWRITE_TAC[]);
   (REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a:A ring`; `H:plane_price`; `k:K ring`; `i:K->A`;
    `V:(real^2)view`; `S:rh_int_sensors`;
    `rh_activation_sensors_mk TI
       (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. (x:idx->real) (ixpair j kk)))
       (rh_activation_sensors_z (T':rh_int_sensors))`;
    `U:real`; `h:real`; `r / &2`; `M:real`; `c:real`; `d:idx->real`; `PL:(K->bool)->bool`;
    `\v:K->bool.
        rh_activation_sensors_bar integer_ring (a:A ring)
          (rh_activation_sensors_append (S:rh_int_sensors)
             (rh_activation_sensors_mk TI
                (\j. (TNT:idx->(idx->real)->rh_activation_tent) j
                       (\kk. x (ixpair j kk) - c * (AA:(K->bool)->idx->real) v (ixpair j kk)))
                (rh_activation_sensors_z T')))
          (V:(real^2)view) (rh_cold_price_global a H (k:K ring) i)`]
   (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 RH_ACTIVATION_SENSORS_LAW))))) THEN
  REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_z;
              rh_activation_sensors_tent] THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]]) THEN
  (ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]) THEN
  (X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EVENTUALLY_FORALL; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:A ring`; `H:plane_price`; `k:K ring`; `i:K->A`;
    `V:(real^2)view`; `S:rh_int_sensors`;
    `rh_activation_sensors_mk TI
       (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. (x:idx->real) (ixpair j kk)))
       (rh_activation_sensors_z (T':rh_int_sensors))`;
    `\j:idx. (TNT:idx->(idx->real)->rh_activation_tent) j
               (\kk. x (ixpair j kk) - c * (AA:(K->bool)->idx->real) v (ixpair j kk))`;
    `v:K->bool`; `c:real`]
    RH_ACTIVATION_GAIN_THERMAL) THEN
  REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_z;
              rh_activation_sensors_tent] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[IMP_CONJ]]) THEN
  (ASM_SIMP_TAC[] THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (d:idx->real) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent_window]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_ACTIVATION_GAIN_GLOBAL_COVER) o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  MAP_EVERY EXISTS_TAC
   [`\kk. (Dg:idx->real->num->bool) j ((CEN:idx->idx->real) j kk)`;
    `\kk. (ng:idx->real->num->num) j ((CEN:idx->idx->real) j kk)`] THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "AA" THEN REWRITE_TAC[TR_BASIC_IXPAIR]) THEN
  (REPEAT STRIP_TAC THEN REAL_ARITH_TAC)]);;
