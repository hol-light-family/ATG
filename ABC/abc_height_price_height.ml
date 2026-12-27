(* ========================================================================= *)
(* The all-places tensor-power height obstruction (a variant of the height   *)
(* obstruction of the abc paper for integral tensors, from the               *)
(* archimedean obstruction rh_price_height_arch_only). For an integral       *)
(* tensor TT of price h and rates a with negative mean, for all large n the  *)
(* n-th power cannot be approximated at every place v, with rate n a v, by   *)
(* tensors cheaper by n delta: gluing on a large fixed power gives two       *)
(* cheaper correctors (at the finite and at the infinite places) and the     *)
(* patched obstruction applies (ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION of      *)
(* ABC/abc_height_price_patched.ml).                                         *)
(*                                                                           *)
(*   ABC_HEIGHT_PRICE_BLEND_MEAN    the mean of the blended rates            *)
(*   ABC_HEIGHT_PRICE_HEIGHT        the height obstruction for integral      *)
(*                                  tensors                                  *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_height_price_offers.ml and               *)
(* ABC/abc_height_price_patched.ml).                                         *)
(* - ABC_HEIGHT_PRICE_BLEND_MEAN: that rates have a mean is                  *)
(*   tr_arith_gauge_has_mean k (the number field k is explicit, with         *)
(*   number_field k for the mean of the arch term); the means are ma, mb.    *)
(* - ABC_HEIGHT_PRICE_HEIGHT: the archimedean obstruction is                 *)
(*   rh_price_height_arch_only k H; the tensor is integral,                  *)
(*   TT x IN ring_carrier(ring_of_integers k) on the format; for all large   *)
(*   n is ?N. !n. N <= n ==> ...; for every place is                         *)
(*   !v. v IN tr_arith_place k; the approximating tensors Y are tensors on   *)
(*   the format of tr_tensor_layout_pow L n with values in ring_carrier k    *)
(*   (a conjunct inside the existential); the difference of the n-th power   *)
(*   and Y is pointwise ring_sub k on that format.                           *)
(* - The internal lemma ABC_HEIGHT_PRICE_EXISTS_BOUND gives a light bound    *)
(*   for an integral tensor.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_height_price_offers.ml";;
needs "Tensor/rh_price_height_arch_only.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
needs "ABC/abc_height_price_glue.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_arith_place_value.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The mean of the blended rates.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_BLEND_MEAN = prove
 (`!(k:A ring) a b ma mb theta.
        number_field k /\
        tr_arith_gauge_has_mean k a ma /\ tr_arith_gauge_has_mean k b mb
        ==> tr_arith_gauge_has_mean k
              (\v. abc_height_price_blend v theta (a v) (b v))
              ((&1 - theta) * ma + theta * mb + &2)`,
  ASM_SIMP_TAC[abc_height_price_blend; TR_ARITH_GAUGE_HAS_MEAN_ADD;
    TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL; TR_ARITH_GAUGE_HAS_MEAN_ARCH]);;

(* ------------------------------------------------------------------------- *)
(* The height obstruction for integral tensors.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemma: a light bound for an integral tensor.                     *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_EXISTS_BOUND = prove
 (`!(k:A ring) (X:idx->bool) (TT:idx->A) a.
        number_field k /\
        (!x. x IN X ==> TT x IN ring_carrier (ring_of_integers k)) /\
        tr_arith_gauge_light k a
        ==> ?b. tr_arith_gauge_light k b /\
                (!v. v IN tr_arith_place k
                     ==> abc_height_price_bound k v X TT (b v)) /\
                (!v. v IN tr_arith_place k ==> a v <= b v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`; `TT:idx->A`;
                 `\w:A->real. abs((a:(A->real)+(A->bool)->real) (INL w))`]
         ABC_HEIGHT_PRICE_BOUND_INF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\v. abs((a:(A->real)+(A->bool)->real) v) +
                  tr_arith_gauge_arch v C` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_ARITH_GAUGE_LIGHT_ADD THEN
    ASM_SIMP_TAC[TR_ARITH_GAUGE_LIGHT_ABS; TR_ARITH_GAUGE_LIGHT_ARCH];
    REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE; ABC_HEIGHT_PRICE_GA_INF;
                ABC_HEIGHT_PRICE_GA_FIN; REAL_ADD_RID] THEN
    ASM_SMT_TAC[abc_height_price_bound; TR_ARITH_FIN_PLACE_IS_INTEGRAL_IFF;
      RING_OF_INTEGERS_SUBSET; REAL_EXP_LE_X];
    ASM_SMT_TAC[TR_ARITH_FORALL_IN_PLACE; ABC_HEIGHT_PRICE_GA_INF;
      ABC_HEIGHT_PRICE_GA_FIN]]);;

let ABC_HEIGHT_PRICE_HEIGHT = prove
 (`!(k:A ring) (H:plane_price) s L TT h a mu
    delta.
        number_field k /\ rh_cold_price k H /\
        rh_price_height_arch_only k H /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        H L TT = SOME h /\
        tr_arith_gauge_has_mean k a mu /\ mu < &0 /\ &0 < delta
        ==> ?N. !n.
              N <= n
              ==> ~(!v. v IN tr_arith_place k
                        ==> ?Y. (!x. x IN tr_tensor_layout_fmt
                                            (tr_tensor_layout_pow L n)
                                     ==> Y x IN ring_carrier k) /\
                                rh_bot_le (H (tr_tensor_layout_pow L n) Y)
                                          (SOME(&n * h - &n * delta)) /\
                                abc_height_price_bound k v
                                  (tr_tensor_layout_fmt
                                     (tr_tensor_layout_pow L n))
                                  (\x. ring_sub k (tr_tensor_tpow k TT n x)
                                                  (Y x))
                                  (&n * a v))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_arith_gauge_has_mean]) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `TT:idx->A`; `a:(A->real)+(A->bool)->real`]
         ABC_HEIGHT_PRICE_EXISTS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(A->real)+(A->bool)->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `mb = tr_arith_gauge_mean (k:A ring) b` THEN
  MP_TAC(SPECL [`mu:real`; `mb - mu:real`]
         RH_PRICE_HEIGHT_OBSTRUCTION_SMALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `S = {P | P IN tr_arith_fin_place (k:A ring) /\
                       ~((a:(A->real)+(A->bool)->real) (INR P) = &0)}` THEN
  SUBGOAL_THEN `FINITE (S:(A->bool)->bool) /\ S SUBSET tr_arith_fin_place k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    UNDISCH_TAC `tr_arith_gauge_light (k:A ring) a` THEN
    REWRITE_TAC[tr_arith_gauge_light] THEN
    DISCH_THEN(MP_TAC o ISPEC `\v:(A->real)+(A->bool). OUTR v` o
      MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_SMT_TAC[IN_IMAGE; OUTR; ABC_HEIGHT_PRICE_PLACE_LEMMA];
    ALL_TAC]) THEN
  (MP_TAC(SPECL [`--(mu + theta * (mb - mu))`; `&3`]
          RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `N1:num`)] THEN
  MP_TAC(SPECL [`theta * delta`;
                `&2 * rh_price_height_toll s + &1 +
                 theta * abc_height_price_overhead (k:A ring) s S`]
         RH_PRICE_HEIGHT_OBSTRUCTION_LARGE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `N2:num`)] THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:plane_price`;
                 `s:real^2->bool`; `tr_tensor_layout_pow (L:(real^2)layout) n`;
                 `tr_tensor_tpow k (TT:idx->A) n`; `S:(A->bool)->bool`;
                 `&n * h`; `&n * delta`;
                 `\v. &n * (a:(A->real)+(A->bool)->real) v`]
         ABC_HEIGHT_PRICE_PATCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW;
        RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_INTEGRAL];
      MATCH_MP_TAC ABC_HEIGHT_PRICE_FEE_POW THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "S" THEN ASM_SMT_TAC[]];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `FF:idx->A` (X_CHOOSE_THEN `AA:idx->A`
     (MP_TAC o BETA_RULE o SPECL
       [`s:real^2->bool`;
        `\v. &n * (b:(A->real)+(A->bool)->real) v + tr_arith_gauge_arch v (&1)`;
        `theta:real`;
        `(&1 - theta) * (&n * mu + &1) + theta * (&n * mb + &1) + &2`] o
      MATCH_MP (ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ e ==> f <=> d ==> a /\ b /\ c /\ e ==> f`]
       ABC_HEIGHT_PRICE_PATCHED_OBSTRUCTION))))]) THEN
  (ASM_REWRITE_TAC[RH_PRICE_HEIGHT_OBSTRUCTION_TPOW_CARRIER] THEN
  REPEAT CONJ_TAC) THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `v:(A->real)+(A->bool)` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN
  MATCH_MP_TAC ABC_HEIGHT_PRICE_BOUND_MONO THEN
  EXISTS_TAC `&n * (b:(A->real)+(A->bool)->real) v` THEN
  ASM_SMT_TAC[ABC_HEIGHT_PRICE_BOUND_POW; TR_TENSOR_LAYOUT_FINITE;
    TR_ARITH_GAUGE_ARCH_NONNEG];
    ASM_SMT_TAC[REAL_LE_RADD; REAL_LE_LMUL; REAL_POS];
    MATCH_MP_TAC ABC_HEIGHT_PRICE_BLEND_MEAN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_ADD THEN
  ASM_SIMP_TAC[TR_ARITH_GAUGE_HAS_MEAN_ARCH] THEN
  MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL THEN
  ASM_SMT_TAC[TR_ARITH_GAUGE_LIGHT_HAS_MEAN];
    ASM_REAL_ARITH_TAC]);;
