(* ========================================================================= *)
(* The probe rules (the version of the theorem of the ERH paper used here).  *)
(* For a view Tv on a finite label set and a cold price J over Z/q, a        *)
(* tariff (probe costs and depth models) whose band costs are bounded by     *)
(* finite read costs, and whose depth bounds a copy price increment on one   *)
(* shell; the rulebook is the existence of such rules for every view.        *)
(*                                                                           *)
(*   rh_probes_rules q J Tv dr di dh cost   the probe rules                  *)
(*   (the rulebook: no proposition; it is the statement of                   *)
(*    RH_PROBES_RULEBOOK, RH/rh_reflection_probes_main.ml)                   *)
(*   rh_probes_vector_group q Is            the group of the vectors over Is *)
(*                                          with entries in Z/q              *)
(*   rh_probes_vector_signal Is x           the coded vector signal          *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_tariff.ml and RH/rh_read_cost.ml).      *)
(* - rh_probes_rules is a polymorphic predicate on the tariff data           *)
(*   dr di dh cost (on one type A, as rh_probes_tariff): the tariff          *)
(*   conjunct, then the bound on the band costs and the bound on the copy    *)
(*   price increment. The cold price is a value function                     *)
(*   J:(real^2)layout->(idx->int)->real option (the hypotheses               *)
(*   rh_cold_price (integer_mod_ring q) J and prime q are in                 *)
(*   RH_PROBES_RULEBOOK); the view is Tv (T is a HOL constant), its labels   *)
(*   are the carrier.                                                        *)
(* - The index sets of the two bounds are finite sets Is:num->bool, the      *)
(*   vector signals are x:idx->num->int with residue values on the carrier   *)
(*   and Is (as in the convexity conjunct of rh_probes_tariff); the          *)
(*   component signal at a is RESTRICTION (carrier) (\e. x e a). For the     *)
(*   read cost and the copy of such a signal the vectors are coded in idx:   *)
(*   rh_probes_vector_signal Is x e is the ixfun code over Is of the Ixn     *)
(*   (num_of_int (x e a)), and the group of the vectors (lanewise addition   *)
(*   mod q) is rh_probes_vector_group q Is on the format                     *)
(*   ixpi Is (\a. ixnums q). For Is the numbers below n these are the word   *)
(*   codes of RH/rh_reflection_mirror_spec.ml and the group                  *)
(*   rh_resonance_lane_group q n of RH/rh_resonance_secant_spec.ml, by       *)
(*   unfolding the definitions.                                              *)
(* - The read cost is rh_cold_price_read_cost (integer_mod_ring q) J         *)
(*   (rh_probes_vector_group q Is) Tv (rh_probes_vector_signal Is x) Fp      *)
(*   (F is a HOL constant); the profile is Fp:rh_profile with values         *)
(*   rh_profile_fun Fp; the value of f:pl at P is rh_pl_fun f P; the         *)
(*   central price is rh_price_center; the view with the copy of x at V is   *)
(*   rh_view_sup Tv (rh_view_copy (carrier) V                                *)
(*   (rh_probes_vector_signal Is x)); that rho is homogeneous is             *)
(*   rh_pl_homog rho; that g is measurable is                                *)
(*   (lift o g) measurable_on (:real^2); the radial integral over the set    *)
(*   where rho has its values in [1,q] is rh_radial_integral of the          *)
(*   integrand times the indicator; the number of indices is CARD Is; the    *)
(*   inner product is dot.                                                   *)
(* - The rulebook: no proposition names it. It is the statement of the       *)
(*   theorem RH_PROBES_RULEBOOK (RH/rh_reflection_probes_main.ml), at the    *)
(*   type of the depth algebras that its proof builds (rh_probes_rules is    *)
(*   polymorphic in that type), for the views with a finite nonempty         *)
(*   carrier.                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_tariff.ml";;
needs "RH/rh_read_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Vectors over Is with entries in Z/q, coded in idx.                        *)
(* ------------------------------------------------------------------------- *)

let rh_probes_vector_group = new_definition
 `rh_probes_vector_group (q:num) (Is:I->bool) =
    group(ixpi Is (\a. ixnums q),
          ixfun Is (\a. Ixn 0),
          (\w. ixfun Is (\a. Ixn ((q - (@j. ixapp Is w a = Ixn j)) MOD q))),
          (\v w. ixfun Is (\a. Ixn (((@j. ixapp Is v a = Ixn j) +
                                     (@j. ixapp Is w a = Ixn j)) MOD q))))`;;

let rh_probes_vector_signal = new_definition
 `rh_probes_vector_signal (Is:I->bool) (x:idx->I->int) =
    \e. ixfun Is (\a. Ixn (num_of_int (x e a)))`;;

(* Lemmas: decoding the letters of a word of ixpi Is (\a. ixnums q). *)

let RH_PROBES_API_SELECT_LEMMA = prove
 (`!x:A. (@y. x = y) = x`,
  GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

let RH_PROBES_API_VAL_LEMMA = prove
 (`!(Is:I->bool) b a.
        FINITE Is /\ a IN Is
        ==> (@j. ixapp Is (ixfun Is (\a. Ixn (b a))) a = Ixn j) = b a`,
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IDX_INJ; RH_PROBES_API_SELECT_LEMMA]);;

let RH_PROBES_API_CODE_LEMMA = prove
 (`!q (Is:I->bool) w.
        FINITE Is /\ w IN ixpi Is (\a. ixnums q)
        ==> (!a. a IN Is ==> (@j. ixapp Is w a = Ixn j) < q) /\
            w = ixfun Is (\a. Ixn (@j. ixapp Is w a = Ixn j))`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_IN_IXNUMS; TR_BASIC_IXFUN_IXAPP;
    TR_BASIC_IXFUN_EQ]);;

let RH_PROBES_API_IN_LEMMA = prove
 (`!q (Is:I->bool) b.
        FINITE Is /\ (!a. a IN Is ==> b a < q)
        ==> ixfun Is (\a. Ixn (b a)) IN ixpi Is (\a. ixnums q)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IN_IXNUMS]);;

let RH_PROBES_API_MOD_LEMMA = prove
 (`!q x y. ~(q = 0)
           ==> (x + y MOD q) MOD q = (x + y) MOD q /\
               (x MOD q + y) MOD q = (x + y) MOD q`,
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let RH_PROBES_API_EXT_LEMMA = prove
 (`!q (Is:I->bool) w b.
     FINITE Is /\ w IN ixpi Is (\a. ixnums q) /\
     (!a. a IN Is ==> b a = (@j. ixapp Is w a = Ixn j))
     ==> ixfun Is (\a. Ixn (b a)) = w`,
  ASM_SMT_TAC[RH_PROBES_API_CODE_LEMMA; TR_BASIC_IXFUN_EQ]);;

let RH_PROBES_VECTOR_GROUP_OPERATIONS = prove
 (`!q (Is:I->bool).
        ~(q = 0) /\ FINITE Is
        ==> group_operations (rh_probes_vector_group q Is) =
            (ixpi Is (\a. ixnums q),
             ixfun Is (\a. Ixn 0),
             (\w. ixfun Is (\a. Ixn ((q - (@j. ixapp Is w a = Ixn j)) MOD q))),
             (\v w. ixfun Is (\a. Ixn (((@j. ixapp Is v a = Ixn j) +
                                        (@j. ixapp Is w a = Ixn j)) MOD q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_probes_vector_group; GSYM(CONJUNCT2 group_tybij)] THEN
  SUBGOAL_THEN
   `!w. w IN ixpi (Is:I->bool) (\a. ixnums q)
        ==> (!a. a IN Is ==> (@j. ixapp Is w a = Ixn j) < q) /\
            w = ixfun Is (\a. Ixn (@j. ixapp Is w a = Ixn j))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_API_CODE_LEMMA]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_PROBES_API_IN_LEMMA THEN ASM_SIMP_TAC[LE_1];
    ASM_SIMP_TAC[RH_PROBES_API_IN_LEMMA; MOD_LT_EQ];
    ASM_SIMP_TAC[RH_PROBES_API_IN_LEMMA; MOD_LT_EQ];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RH_PROBES_API_VAL_LEMMA; RH_PROBES_API_MOD_LEMMA; ADD_ASSOC];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_PROBES_API_EXT_LEMMA THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[RH_PROBES_API_VAL_LEMMA; ADD_CLAUSES; MOD_LT];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; RH_PROBES_API_VAL_LEMMA;
                 RH_PROBES_API_MOD_LEMMA] THEN
    ASM_SMT_TAC[MOD_REFL]]);;

let RH_PROBES_VECTOR_GROUP = prove
 (`!q (Is:I->bool).
        ~(q = 0) /\ FINITE Is
        ==> group_carrier (rh_probes_vector_group q Is) =
            ixpi Is (\a. ixnums q) /\
            abelian_group (rh_probes_vector_group q Is) /\
            FINITE (group_carrier (rh_probes_vector_group q Is)) /\
            CARD (group_carrier (rh_probes_vector_group q Is)) =
            q EXP (CARD Is)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[group_carrier; group_mul; abelian_group;
               RH_PROBES_VECTOR_GROUP_OPERATIONS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_EQ];
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS];
    ASM_SIMP_TAC[TR_BASIC_CARD_IXPI; TR_BASIC_FINITE_IXNUMS;
                 TR_BASIC_CARD_IXNUMS; NPRODUCT_CONST]]);;

(* The group rh_probes_vector_group q Is needs ~(q = 0). *)
let RH_PROBES_VECTOR_SIGNAL_IN = prove
 (`!q (Is:I->bool) (x:idx->I->int) e.
        ~(q = 0) /\ FINITE Is /\
        (!a. a IN Is ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> rh_probes_vector_signal Is x e IN
            group_carrier (rh_probes_vector_group q Is)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PROBES_VECTOR_GROUP;
    rh_probes_vector_signal] THEN
  MATCH_MP_TAC RH_PROBES_API_IN_LEMMA THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:I`) THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Probe rules.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_probes_rules = new_definition
 `rh_probes_rules (q:num) (J:plane_price_int)
                  (Tv:(real^2)view)
                  (dr:(((idx->int)#pl)->bool)->A ring)
                  (di:(((idx->int)#pl)->bool)->(idx->int)->A)
                  (dh:(((idx->int)#pl)->bool)->A->(real^2->real)->bool)
                  (cost:(((idx->int)#pl)->bool)->real) <=>
    rh_probes_tariff q Tv dr di dh cost /\
    (!(Is:num->bool) (x:idx->num->int) (f:pl) (Fp:rh_profile).
        FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        rh_probes_is_probe f /\
        (!P. rh_pl_fun f P <= rh_profile_fun Fp P)
        ==> cost (rh_probes_single_band (rh_view_carrier Tv) Is x f) <=
            rh_cold_price_read_cost (integer_mod_ring q) J
              (rh_probes_vector_group q Is) Tv
              (rh_probes_vector_signal Is x) Fp) /\
    (!X (Is:num->bool) (x:idx->num->int) (g:real^2->real) (V:real^2) (rho:pl).
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q)) /\
        (lift o g) measurable_on (:real^2) /\ (!P. &0 <= g P) /\
        (!a. a IN Is
             ==> dh X (di X (RESTRICTION (rh_view_carrier Tv) (\e. x e a))) g) /\
        rh_pl_homog rho /\ (!P. ~(P = vec 0) ==> &0 < rh_pl_fun rho P)
        ==> rh_price_center (integer_mod_ring q) J
              (rh_view_sup Tv
                 (rh_view_copy (rh_view_carrier Tv) V
                    (rh_probes_vector_signal Is x))) -
            rh_price_center (integer_mod_ring q) J Tv <=
            cost X +
            &(CARD Is) *
            rh_radial_integral
              (\P. if &1 <= rh_pl_fun rho P /\ rh_pl_fun rho P <= &q
                   then max (V dot P - g P) (&0) else &0))`;;
