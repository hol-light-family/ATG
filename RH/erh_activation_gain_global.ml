(* ========================================================================= *)
(* Deriving activation from thermal comparisons, for a general number field  *)
(* K (the general version of RH/rh_activation_gain_global.ml, which is the   *)
(* case K = Q). A design of knobs (small independent profile changes of the  *)
(* new sensors, with directions per finite place) is covered place by place  *)
(* by the requested tags; the thermal comparison and the product formula of  *)
(* the sensor laws bound the penalized cold cost by the weighted step costs, *)
(* and the differentiation lemma (RH_ACTIVATION_GAIN_PENALTY_BOUND of        *)
(* RH/rh_activation_gain_variation.ml) charges the gains against the         *)
(* archimedean expenses.                                                     *)
(*                                                                           *)
(*   ERH_ACTIVATION_GAIN_LAW      the activation bound                       *)
(*                                                                           *)
(* Encoding (RH/erh_activation_gain_thermal.ml,                              *)
(* RH/erh_activation_gain_statement.ml and                                   *)
(* RH/erh_activation_sensor_law.ml). The theorem is the activation bound     *)
(* itself (no constant names it; the notes on its encoding are in            *)
(* RH/erh_activation_gain_statement.ml). The thermal comparison is not a     *)
(* hypothesis: the proof cites the theorem ERH_ACTIVATION_GAIN_THERMAL       *)
(* (RH/erh_activation_gain_final.ml, which this file also needs). The        *)
(* sensor laws are not a hypothesis either: the proof cites the theorem      *)
(* ERH_ACTIVATION_SENSORS_LAW (RH/erh_activation_sensor_product_formula.ml,  *)
(* which this file also needs) at the coefficient type K of O_K              *)
(* (ring_of_integers k is a subring of k:K ring), the field type A of the    *)
(* cold prices and the number field type K, for its convexity and its        *)
(* product formula at the coefficient ring O_K. The design is internal to    *)
(* the proof: the knobs are the pairs ixpair j k of a new sensor j and a     *)
(* knob k of its perturbation (RH_ACTIVATION_GAIN_PERTURB), the finite       *)
(* places of the design are the union of the places of the certificates      *)
(* erh_activation_gain_gains at the knob centers, with their place weights   *)
(* (ERH_ACTIVATION_GAIN_GLOBAL_WEIGHTS; in the case K = Q there was one      *)
(* place of weight 1 above each prime), and the cover of the design is       *)
(* ERH_ACTIVATION_GAIN_GLOBAL_COVER (the knobs of one sensor whose           *)
(* certificates use the place are enumerated by an initial segment of num).  *)
(* The bars of two designs with the same indices and signals are compared by *)
(* ERH_ACTIVATION_GAIN_GLOBAL_BAR_MONO. The product formula clause of the    *)
(* sensor law and the thermal comparison are applied to a family given by    *)
(* its constructor: ERH_ACTIVATION_GAIN_GLOBAL_LAW_MK and _THERMAL_MK.       *)
(* RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY of                       *)
(* RH/rh_activation_sensor_product_formula.ml and                            *)
(* RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER, which do not depend on   *)
(* K, are reused.                                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_activation_gain_thermal.ml";;
needs "RH/rh_activation_gain_variation.ml";;
needs "RH/rh_activation_gain_perturb.ml";;
needs "RH/rh_activation_gain_global.ml";;
needs "RH/rh_activation_sensor_product_formula.ml";;
needs "RH/erh_activation_sensor_product_formula.ml";;
needs "RH/erh_activation_gain_final.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the cover of a place step by the requested tags and the  *)
(* weights of the places of a design.                                        *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_GLOBAL_COVER = prove
 (`!(k:K ring) (S:(idx,K)rh_activation_sensors) (V:(real^2)view) (Pl:K->bool)
    (c:real) (z:idx->K) (t0:rh_activation_tent) (d:real) (u:real) (peak:real)
    (rho:real) (dl:real) (ix:idx->bool) (center:idx->real)
    (tnt:(idx->real)->rh_activation_tent) (region:(idx->real)->bool)
    (th:idx->real) (ph:idx->real) (E:idx->(K->bool)->bool) (nn:idx->(K->bool)->num).
     rh_activation_gain_perturb t0 d u peak rho (dl / &2) ix center tnt region /\
     th IN region /\ ph IN region /\ &0 < dl /\ &0 < d /\
     (!kk. kk IN ix
           ==> th kk - ph kk =
               c * (if Pl IN E kk
                    then &(nn kk Pl) *
                         rh_primes_d_log (tr_arith_fin_place_res_prime k Pl)
                    else &0)) /\
     (!kk. kk IN ix /\ Pl IN E kk
           ==> nn kk Pl <= tr_arith_fin_place_res_prime k Pl /\
               rh_bose_vtag (tr_arith_fin_place_whole k Pl)
                 (rh_activation_sensors_bose (tr_arith_fin_place_whole k Pl) S V)
                 (tr_arith_fin_place_res_prime k Pl) (nn kk Pl) z
                (\g. !P:real^2.
                       d <= P$1 /\ P$1 <= u /\
                       abs(lib_rlog (P$1) - lib_rlog (center kk)) <= rho
                       ==> rh_activation_tent_w t0 (P$1) + dl <=
                           rh_pl_fun g P))
     ==> erh_activation_gain_covered k S V Pl c z (tnt th) (tnt ph)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_activation_gain_perturb]) THEN
  SUBGOAL_THEN `FINITE {kk | kk IN ix /\ Pl IN (E:idx->(K->bool)->bool) kk}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{kk | kk IN ix /\ Pl IN (E:idx->(K->bool)->bool) kk}`;
                 `CARD {kk | kk IN ix /\ Pl IN (E:idx->(K->bool)->bool) kk}`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `N = CARD {kk | kk IN ix /\ Pl IN (E:idx->(K->bool)->bool) kk}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[erh_activation_gain_covered] THEN
  EXISTS_TAC `{m:num | m < N}` THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  EXISTS_TAC `\m. (nn:idx->(K->bool)->num) ((f:num->idx) m) Pl` THEN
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
  DISCH_THEN(X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Pl IN (E:idx->(K->bool)->bool) kk` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `kk:idx` o check (fun th ->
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
  SUBGOAL_THEN `&0 < (P:real^2)$1 /\ &0 < (center:idx->real) kk` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN ASM_REAL_ARITH_TAC));;

let ERH_ACTIVATION_GAIN_GLOBAL_WEIGHTS = prove
 (`!(k:K ring) (D:(K->bool)->bool).
        number_field k /\ FINITE D /\ D SUBSET tr_arith_fin_place k
        ==> (!v. v IN D ==> &0 < tr_arith_place_weight k (INR v)) /\
            (~(D = {}) ==> &0 < sum D (\v. tr_arith_place_weight k (INR v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN D ==> &0 < tr_arith_place_weight (k:K ring) (INR v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; tr_arith_place; IN_IMAGE];
    ASM_REWRITE_TAC[]] THEN
  ASM_SMT_TAC[SUM_POS_LT]);;

(* ------------------------------------------------------------------------- *)
(* The bar of an appended family is monotone in the appended family when the *)
(* index set and the signals agree and the tents dominate.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_GLOBAL_BAR_MONO = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (T1:(idx,R)rh_activation_sensors) (T2:(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T1 /\
        rh_activation_sensors_over r (rh_view_carrier V) T2 /\
        rh_activation_sensors_i T2 = rh_activation_sensors_i T1 /\
        rh_activation_sensors_z T2 = rh_activation_sensors_z T1 /\
        (!j s. j IN rh_activation_sensors_i T1
               ==> rh_activation_tent_w (rh_activation_sensors_tent T1 j) s <=
                   max (rh_activation_tent_w (rh_activation_sensors_tent T2 j) s)
                       (&0))
        ==> rh_activation_sensors_bar r a
              (rh_activation_sensors_append S T1) V pr <=
            rh_activation_sensors_bar r a
              (rh_activation_sensors_append S T2) V pr`,
  ASM_SMT_TAC[RH_ACTIVATION_SENSORS_BAR_APPEND_MONO; rh_activation_sensors_has]);;

(* ------------------------------------------------------------------------- *)
(* The comparison clause of the sensor law and the thermal comparison for a  *)
(* second family that is given by its constructor.                           *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_GLOBAL_LAW_MK =
  (GEN_ALL o REWRITE_RULE[rh_activation_sensors_i; rh_activation_sensors_z;
     rh_activation_sensors_tent] o
   INST [`rh_activation_sensors_mk ix tnt (z:idx->idx->K)`,
         `T':(idx,K)rh_activation_sensors`] o SPEC_ALL)
  (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 ERH_ACTIVATION_SENSORS_LAW))));;

let ERH_ACTIVATION_GAIN_GLOBAL_THERMAL_MK =
  (GEN_ALL o REWRITE_RULE[rh_activation_sensors_i; rh_activation_sensors_z;
     rh_activation_sensors_tent; IMP_IMP; RIGHT_IMP_FORALL_THM] o
   INST [`rh_activation_sensors_mk ix tnt (z:idx->idx->K)`,
         `T':(idx,K)rh_activation_sensors`] o SPEC_ALL)
  ERH_ACTIVATION_GAIN_THERMAL;;

(* ------------------------------------------------------------------------- *)
(* Activation from thermal comparisons.                                      *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_GAIN_LAW = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
     (V:(real^2)view) (S:(idx,K)rh_activation_sensors)
     (T':(idx,K)rh_activation_sensors) (U:real) (h:real) (r:real)
     (peak:real) (d:idx->real) (u:idx->real).
        number_field k /\
        algebraically_closed_field a /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          S /\
        rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V)
          T' /\
        erh_activation_sensors_charged k a S V (erh_cold_price_global a H i)
          U /\
        &0 <= U /\ &0 <= h /\ &0 < r /\ &0 < peak /\
        (!j l. j IN rh_activation_sensors_i T' /\ l IN rh_view_carrier V
               ==> erh_width_le (ring_of_integers k)
                     (rh_activation_sensors_z T' j l) h) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent_window (rh_activation_sensors_tent T' j)
                                           (d j) (u j) peak) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> erh_activation_gain_gains k S V (rh_activation_sensors_z T' j)
                   (rh_activation_sensors_tent T' j) (d j) (u j) (h + r))
        ==> r / &2 *
            (rh_activation_sensors_bar (ring_of_integers k) a
               (rh_activation_sensors_append S T') V
               (erh_cold_price_global a H i) -
             rh_activation_sensors_bar (ring_of_integers k) a S V
               (erh_cold_price_global a H i)) <=
            peak * (U + &4 * exp(--(r / &2)) *
                        sum (rh_activation_sensors_i T') (\j. &1 / d j))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_pricing (ring_of_integers (k:K ring)) (a:A ring)
                  (erh_cold_price_global a H (i:K->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_COLD_PRICE_GLOBAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `rh_activation_sensors_i (T':(idx,K)rh_activation_sensors) = {}`
  THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `a:A ring`; `S:(idx,K)rh_activation_sensors`;
                   `V:(real^2)view`; `erh_cold_price_global (a:A ring) H (i:K->A)`;
                   `T':(idx,K)rh_activation_sensors`]
       RH_ACTIVATION_SENSORS_BAR_APPEND_LE) THEN
    ASM_SIMP_TAC[NOT_IN_EMPTY; SUM_CLAUSES; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= p * U /\ &0 <= q * (y - x) ==> q * (x - y) <= p * U`) THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (ABBREV_TAC `TI = rh_activation_sensors_i (T':(idx,K)rh_activation_sensors)`) THEN
  (MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `rh_view_carrier (V:(real^2)view)`;
                  `T':(idx,K)rh_activation_sensors`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE (BINDER_CONV o RAND_CONV)
    [erh_activation_gain_gains]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`rho:idx->real`; `dl:idx->real`; `Dg:idx->real->(K->bool)->bool`;
    `ng:idx->real->(K->bool)->num`] THEN
  DISCH_THEN(LABEL_TAC "gains") THEN
  SUBGOAL_THEN
   `!j. j IN (TI:idx->bool)
        ==> ?ix center tnt region.
              rh_activation_gain_perturb
                (rh_activation_sensors_tent (T':(idx,K)rh_activation_sensors) j)
                (d j) (u j) peak ((rho:idx->real) j) ((dl:idx->real) j / &2)
                ix center tnt region`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_GAIN_PERTURB; REAL_HALF];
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
        rh_activation_sensors_over (ring_of_integers (k:K ring))
          (rh_view_carrier (V:(real^2)view))
          (rh_activation_sensors_mk TI
             (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
             (rh_activation_sensors_z (T':(idx,K)rh_activation_sensors)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_activation_sensors_over; rh_activation_sensors; rh_activation_sensors_i;
      rh_activation_sensors_tent; rh_activation_sensors_z];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `FINITE (ixsigma (TI:idx->bool) (IX:idx->idx->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXSIGMA THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `DU = UNIONS (IMAGE (\x:idx. (Dg:idx->real->(K->bool)->bool) (ixfst x)
                                 ((CEN:idx->idx->real) (ixfst x) (ixsnd x)))
                       (ixsigma (TI:idx->bool) (IX:idx->idx->bool)))` THEN
  SUBGOAL_THEN
   `FINITE (DU:(K->bool)->bool) /\ DU SUBSET tr_arith_fin_place (k:K ring) /\
    ~(DU = {})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "DU" THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; EMPTY_UNIONS; NOT_FORALL_THM; NOT_IMP;
      UNIONS_SUBSET; FINITE_IMAGE] THEN
    REWRITE_TAC[TR_BASIC_IN_IXSIGMA; LEFT_IMP_EXISTS_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      UNDISCH_TAC `~((TI:idx->bool) = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN DISCH_THEN(X_CHOOSE_TAC `j:idx`) THEN
      SUBGOAL_THEN `?kk. kk IN (IX:idx->idx->bool) j` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
      EXISTS_TAC `ixpair j kk` THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`j:idx`; `kk:idx`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[TR_BASIC_IXPAIR; MEMBER_NOT_EMPTY] THEN ASM_SMT_TAC[SUM_CLAUSES]];
    ALL_TAC] THEN
  ABBREV_TAC `M = sum (DU:(K->bool)->bool)
                      (\v. tr_arith_place_weight (k:K ring) (INR v))` THEN
  MP_TAC(ISPECL [`k:K ring`; `DU:(K->bool)->bool`]
    ERH_ACTIVATION_GAIN_GLOBAL_WEIGHTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (ABBREV_TAC
   `AA = \(v:K->bool) (x:idx).
           if v IN (Dg:idx->real->(K->bool)->bool) (ixfst x)
                     ((CEN:idx->idx->real) (ixfst x) (ixsnd x))
           then &((ng:idx->real->(K->bool)->num) (ixfst x) (CEN (ixfst x) (ixsnd x)) v) *
                rh_primes_d_log (tr_arith_fin_place_res_prime (k:K ring) v)
           else &0` THEN
  MP_TAC(ISPECL
   [`ixsigma (TI:idx->bool) (IX:idx->idx->bool)`;
    `{th:idx->real | !j. j IN (TI:idx->bool)
                         ==> (\kk. th (ixpair j kk)) IN (REG:idx->(idx->real)->bool) j}`;
    `\th:idx->real.
        rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
          (rh_activation_sensors_append (S:(idx,K)rh_activation_sensors)
             (rh_activation_sensors_mk TI
                (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
                (rh_activation_sensors_z T')))
          (V:(real^2)view) (erh_cold_price_global a H (i:K->A))`;
    `\(th:idx->real) (t:real).
        rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
          (rh_activation_sensors_append (S:(idx,K)rh_activation_sensors)
             (rh_activation_sensors_lower
                (rh_activation_sensors_mk TI
                   (\j. (TNT:idx->(idx->real)->rh_activation_tent) j (\kk. th (ixpair j kk)))
                   (rh_activation_sensors_z T'))
                (\j. t)))
          (V:(real^2)view) (erh_cold_price_global a H (i:K->A))`;
    `DU:(K->bool)->bool`; `\v:K->bool. tr_arith_place_weight (k:K ring) (INR v)`;
    `AA:(K->bool)->idx->real`; `peak:real`; `h + r / &2`; `r / &2`;
    `U + &4 * sum (TI:idx->bool) (\j. exp(--(r / &2)) / d j)`;
    `rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
       (rh_activation_sensors_append (S:(idx,K)rh_activation_sensors) T')
       (V:(real^2)view) (erh_cold_price_global a H (i:K->A))`;
    `rh_activation_sensors_bar (ring_of_integers (k:K ring)) (a:A ring)
       (S:(idx,K)rh_activation_sensors) (V:(real^2)view)
       (erh_cold_price_global a H (i:K->A))`;
    `M:real`]
   RH_ACTIVATION_GAIN_PENALTY_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[real_div; SUM_LMUL; REAL_MUL_LID]]) THEN
  (REPEAT CONJ_TAC) THENL
  [(REWRITE_TAC[rh_activation_gain_lowering; IN_ELIM_THM] THEN REPEAT CONJ_TAC) THENL
  [(REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_tent;
                  rh_activation_sensors_z] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max b (&0)`) THEN
  FIRST_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_ACTIVATION_GAIN_PERTURB_MONO) o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA]);
   (X_GEN_TAC `x:idx->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 ERH_ACTIVATION_SENSORS_LAW))) THEN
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
  MATCH_MP_TAC ERH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY; rh_activation_sensors_i;
    rh_activation_sensors_tent; rh_activation_sensors_z] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC)];
   (EXISTS_TAC `inf (IMAGE (ee:idx->real) (TI:idx->bool))` THEN
  ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:idx->real` THEN DISCH_THEN(LABEL_TAC "x") THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  USE_THEN "ee" (MATCH_MP_TAC o CONJUNCT2 o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  X_GEN_TAC `kk:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REMOVE_THEN "x" (MP_TAC o SPEC `ixpair j kk`) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA]);
   (X_GEN_TAC `x:idx->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSORS_BAR_APPEND_LE THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY; rh_activation_sensors_i;
    rh_activation_sensors_tent] THEN
  MAP_EVERY X_GEN_TAC [`j:idx`; `s:real`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_LOWER] THEN
  MATCH_MP_TAC(REAL_ARITH `w <= p /\ &0 < p ==> w - max p (&0) <= &0`) THEN
  ASM_SIMP_TAC[]);
   (X_GEN_TAC `x:idx->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ERH_ACTIVATION_GAIN_GLOBAL_BAR_MONO THEN
  ASM_REWRITE_TAC[rh_activation_sensors_i; rh_activation_sensors_tent;
                  rh_activation_sensors_z] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `&0 < rh_activation_tent_w
           (rh_activation_sensors_tent (T':(idx,K)rh_activation_sensors) j) s` THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= max b (&0)`) THEN ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC]);
   (ASM_REAL_ARITH_TAC);
   (ASM_REAL_ARITH_TAC);
   (ASM_SIMP_TAC[REAL_LT_IMP_LE]);
   (X_GEN_TAC `x:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` (X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC)) THEN
  EXPAND_TAC "AA" THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR; COND_RAND; REAL_MUL_RZERO;
    GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{v | v IN (DU:(K->bool)->bool) /\
         v IN (Dg:idx->real->(K->bool)->bool) j ((CEN:idx->idx->real) j kk)} =
    Dg j (CEN j kk)` SUBST1_TAC THENL
   [EXPAND_TAC "DU" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `v:K->bool` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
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
  STRIP_TAC THEN MATCH_MP_TAC ERH_ACTIVATION_GAIN_GLOBAL_LAW_MK) THEN
  (ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]) THEN
  (X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EVENTUALLY_FORALL; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place (k:K ring)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN MATCH_MP_TAC ERH_ACTIVATION_GAIN_GLOBAL_THERMAL_MK) THEN
  (ASM_SIMP_TAC[] THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (d:idx->real) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent_window]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] ERH_ACTIVATION_GAIN_GLOBAL_COVER) o
    C MP (ASSUME `(j:idx) IN (TI:idx->bool)`) o SPEC `j:idx`) THEN
  MAP_EVERY EXISTS_TAC
   [`\kk. (Dg:idx->real->(K->bool)->bool) j ((CEN:idx->idx->real) j kk)`;
    `\kk. (ng:idx->real->(K->bool)->num) j ((CEN:idx->idx->real) j kk)`] THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "AA" THEN REWRITE_TAC[TR_BASIC_IXPAIR]) THEN
  (REPEAT STRIP_TAC THEN REAL_ARITH_TAC)]);;
