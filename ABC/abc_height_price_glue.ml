(* ========================================================================= *)
(* Patching an integral tensor from local choices. Given at every place v a  *)
(* tensor Y v of price at most h - g approximating TT at v with rate a v,    *)
(* linear combinations glue them into one corrector FF for all finite        *)
(* places (by the Chinese remainder theorem, with the rates outside a        *)
(* finite set S of finite places zero) and one corrector AA for all          *)
(* infinite places (by weak approximation), losing the price overhead        *)
(* (depending only on the sites and the sets of places) and one nat at       *)
(* infinity.                                                                 *)
(*                                                                           *)
(*   abc_height_price_overhead k s S     the overhead                        *)
(*   ABC_HEIGHT_PRICE_PATCH              the patching                        *)
(*                                                                           *)
(* Encoding (that of ABC/abc_height_price_offers.ml and                      *)
(* ABC/abc_height_price_patched.ml).                                         *)
(* - abc_height_price_overhead: S is a set S:(A->bool)->bool (where it is    *)
(*   used, FINITE S /\ S SUBSET tr_arith_fin_place k); the field k is an     *)
(*   explicit argument; the numbers of places are CARD S and                 *)
(*   CARD(infinite_places k); the logarithm of these cardinals is lib_rlog   *)
(*   (0 at 0: S may be empty); the width is tr_tensor_flat_width s.          *)
(* - ABC_HEIGHT_PRICE_PATCH: that TT is integral is                          *)
(*   TT x IN ring_carrier(ring_of_integers k) on the format; that the rates  *)
(*   outside S are zero is                                                   *)
(*   !P. P IN tr_arith_fin_place k /\ ~(P IN S) ==> a (INR P) = &0; the      *)
(*   local choices Y are tensors with values in ring_carrier k on the        *)
(*   format (a conjunct inside the existential); the conclusion is           *)
(*   ?FF AA. abc_height_price_patched ...                                    *)
(* - Lemmas: ABC_HEIGHT_PRICE_GLUE_INF (the gluing at the infinite places,   *)
(*   with the weak approximation TR_ARITH_PLACE_WEAK_APPROX) and             *)
(*   ABC_HEIGHT_PRICE_COMBINATION (the price of a combination); the          *)
(*   finite-place gluing is RH_PRICE_HEIGHT_OBSTRUCTION_GLUE of              *)
(*   Tensor/rh_price_height_obstruction.ml.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_height_price_patched.ml";;
needs "Tensor/rh_price_arch.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_arith_place_approx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The overhead of patching.                                                 *)
(* ------------------------------------------------------------------------- *)

let abc_height_price_overhead = new_definition
 `abc_height_price_overhead (k:A ring) (s:real^2->bool)
                            (S:(A->bool)->bool) =
    max (tr_tensor_flat_width s * lib_rlog(&(CARD S)))
        (tr_tensor_flat_width s * lib_rlog(&(CARD(infinite_places k))))`;;

(* ------------------------------------------------------------------------- *)
(* Patching an integral tensor.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: gluing at the infinite places and the price of a         *)
(* combination.                                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_HEIGHT_PRICE_GLUE_INF = prove
 (`!(k:A ring) (X:idx->bool) (TT:idx->A) (Y:(A->real)->idx->A)
    (r:(A->real)->real).
        number_field k /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!w x. w IN infinite_places k /\ x IN X ==> Y w x IN ring_carrier k) /\
        (!w. w IN infinite_places k
             ==> abc_height_price_bound k (INL w) X
                   (\x. ring_sub k (TT x) (Y w x)) (r w))
        ==> ?e. (!w. w IN infinite_places k ==> e w IN ring_carrier k) /\
                !w. w IN infinite_places k
                    ==> abc_height_price_bound k (INL w) X
                          (\x. ring_sub k (TT x)
                                 (ring_sum k (infinite_places k)
                                    (\i. ring_mul k (e i) (Y i x))))
                          (r w + &1)`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_INFINITE_PLACES) THEN
  ABBREV_TAC `S = \w:A->real. sum (infinite_places k)
                     (\i. rh_price_arch_eu w X ((Y:(A->real)->idx->A) i))` THEN
  SUBGOAL_THEN `!w:A->real. &0 <= (S:(A->real)->real) w` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[SUM_POS_LE; RH_PRICE_ARCH_EU_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:A->real. i IN infinite_places k
        ==> ?d. d IN ring_carrier k /\
                !w. w IN infinite_places k
                    ==> w (ring_sub k d (if w = i then ring_1 k else ring_0 k))
                        <= exp(r w) / ((S:(A->real)->real) w + &1)`
  MP_TAC THENL
   [X_GEN_TAC `i:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `IMAGE INL (infinite_places k):((A->real)+(A->bool))->bool`;
      `\v:(A->real)+(A->bool). if v = INL i then ring_1 k else ring_0 k:A`;
      `\v:(A->real)+(A->bool).
         exp(r(OUTL v)) / ((S:(A->real)->real) (OUTL v) + &1)`]
     TR_ARITH_PLACE_WEAK_APPROX) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; OUTL] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ABC_HEIGHT_PRICE_PLACE_LEMMA];
        ASM_SMT_TAC[RING_0; RING_1; REAL_LT_DIV;
          REAL_EXP_POS_LT]];
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[TR_ARITH_PLACE_ABV_INF]];
    ALL_TAC]) THEN
  (DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `d:(A->real)->A`) THEN
  EXISTS_TAC `d:(A->real)->A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:A->real. i IN infinite_places k
                ==> ring_sub k (d i) (if w = i then ring_1 k else ring_0 k)
                    IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_0; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `Dl = \x:idx. ring_sum k (infinite_places k)
           (\i. ring_mul k (ring_sub k ((d:(A->real)->A) i)
                                (if w = i then ring_1 k else ring_0 k))
                           ((Y:(A->real)->idx->A) i x))` THEN
  SUBGOAL_THEN `!x:idx. x IN X ==> (Dl:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [EXPAND_TAC "Dl" THEN REWRITE_TAC[RING_SUM];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN X
        ==> (Dl:idx->A) x =
            ring_sub k
              (ring_sum k (infinite_places k)
                 (\i. ring_mul k ((d:(A->real)->A) i)
                                 ((Y:(A->real)->idx->A) i x)))
              (Y w x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN EXPAND_TAC "Dl" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (infinite_places k)
        (\i. ring_sub k (ring_mul k ((d:(A->real)->A) i)
                           ((Y:(A->real)->idx->A) i x))
                        (if i = w then Y w x else ring_0 k))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUB_RDISTRIB; RING_MUL_LID; RING_1;
       RING_SUB_RZERO; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `abc_height_price_bound k (INL w) X (Dl:idx->A) ((r:(A->real)->real) w)`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_height_price_bound] THEN EXPAND_TAC "Dl" THEN
    TRANS_TAC REAL_LE_TRANS `sum (infinite_places k) (\i. rh_price_arch_eu w X (\x.
      ring_mul k (ring_sub k ((d:(A->real)->A) i) (if w = i then ring_1 k else
      ring_0 k)) ((Y:(A->real)->idx->A) i x)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `X:idx->bool`;
                     `infinite_places (k:A ring)`;
                     `\i:A->real x:idx.
                        ring_mul k (ring_sub k ((d:(A->real)->A) i)
                                     (if w = i then ring_1 k else ring_0 k))
                                   ((Y:(A->real)->idx->A) i x)`]
             RH_PRICE_ARCH_EU_SUM_LE) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `sum (infinite_places k) (\i. exp((r:(A->real)->real)
      w) / ((S:(A->real)->real) w + &1) * rh_price_arch_eu w X
      ((Y:(A->real)->idx->A) i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `X:idx->bool`;
                     `ring_sub k ((d:(A->real)->A) i)
                        (if w = i then ring_1 k else ring_0 k)`;
                     `(Y:(A->real)->idx->A) i`] RH_PRICE_ARCH_EU_SMUL) THEN
      ASM_SMT_TAC[REAL_LE_RMUL; RH_PRICE_ARCH_EU_NONNEG];
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    SUBGOAL_THEN
     `sum (infinite_places k)
          (\i. rh_price_arch_eu w X ((Y:(A->real)->idx->A) i)) =
      (S:(A->real)->real) w`
    SUBST1_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (S:(A->real)->real) w + &1` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD
     `&0 < s + &1 ==> e / (s + &1) * s = e - e / (s + &1)`] THEN
    ASM_SMT_TAC[REAL_LE_DIV; REAL_EXP_POS_LE];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `INL w:(A->real)+(A->bool)`; `X:idx->bool`;
                 `\x. ring_sub k ((TT:idx->A) x) ((Y:(A->real)->idx->A) w x)`;
                 `\x. ring_neg k ((Dl:idx->A) x)`;
                 `(r:(A->real)->real) w`] ABC_HEIGHT_PRICE_BOUND_ADD) THEN
  ASM_SIMP_TAC[ABC_HEIGHT_PRICE_PLACE_LEMMA; RING_SUB; RING_NEG; RING_SUM;
    ABC_HEIGHT_PRICE_BOUND_NEG; ABC_HEIGHT_PRICE_GA_INF] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC ABC_HEIGHT_PRICE_BOUND_CONGR THEN
  ASM_SIMP_TAC[RING_SUM; RING_RULE
   `ring_add r (ring_sub r p q) (ring_neg r (ring_sub r u q)) =
    ring_sub r p u:A`]));;

let ABC_HEIGHT_PRICE_COMBINATION = prove
 (`!(k:A ring) (H:plane_price) s L (J:B->bool)
    h g c (Y:B->idx->A) d.
        rh_cold_price k H /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\ FINITE J /\
        tr_tensor_flat_width s * lib_rlog(&(CARD J)) <= c /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> Y i x IN ring_carrier k) /\
        (!i. i IN J ==> d i IN ring_carrier k) /\
        (!i. i IN J ==> rh_bot_le (H L (Y i)) (SOME(h - g)))
        ==> rh_bot_le (H L (\x. ring_sum k J (\i. ring_mul k (d i) (Y i x))))
                      (SOME(h - (g - c)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `rh_triv_av (k:A ring)`;
                 `H:plane_price`; `J:B->bool`;
                 `s:real^2->bool`; `L:(real^2)layout`;
                 `\i x. ring_mul k ((d:B->A) i) ((Y:B->idx->A) i x)`;
                 `SOME(h - g:real)`] RH_PRICE_VAL_SUM_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RH_BOT_LE_TRANS; ABC_HEIGHT_PRICE_FEE_SMUL_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_BOT_ADD; RH_BOT_LE]);;

let ABC_HEIGHT_PRICE_PATCH = prove
 (`!(k:A ring) (H:plane_price) s L TT S h g a.
        number_field k /\ rh_cold_price k H /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        FINITE S /\ S SUBSET tr_arith_fin_place k /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        H L TT = SOME h /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN S) ==> a (INR P) = &0) /\
        (!v. v IN tr_arith_place k
             ==> ?Y. (!x. x IN tr_tensor_layout_fmt L
                          ==> Y x IN ring_carrier k) /\
                     rh_bot_le (H L Y) (SOME(h - g)) /\
                     abc_height_price_bound k v (tr_tensor_layout_fmt L)
                       (\x. ring_sub k (TT x) (Y x)) (a v))
        ==> ?FF AA. abc_height_price_patched k H L TT h
                      (g - abc_height_price_overhead k s S)
                      (\v. a v + tr_arith_gauge_arch v (&1)) FF AA`,
  (REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `Y:((A->real)+(A->bool))->idx->A`) THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L:(real^2)layout)
        ==> (TT:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`;
                 `\P. (a:(A->real)+(A->bool)->real) (INR P)`;
                 `tr_tensor_layout_fmt (L:(real^2)layout)`; `TT:idx->A`;
                 `\Q:A->bool. (Y:((A->real)+(A->bool))->idx->A) (INR Q)`]
         RH_PRICE_HEIGHT_OBSTRUCTION_GLUE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; ABC_HEIGHT_PRICE_PLACE_LEMMA;
     abc_height_price_bound];
    DISCH_THEN(X_CHOOSE_THEN `d:(A->bool)->A` STRIP_ASSUME_TAC)]) THEN
  (RULE_ASSUM_TAC BETA_RULE THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(real^2)layout)`;
                 `TT:idx->A`;
                 `\w:A->real. (Y:((A->real)+(A->bool))->idx->A) (INL w)`;
                 `\w:A->real. (a:(A->real)+(A->bool)->real) (INL w)`]
         ABC_HEIGHT_PRICE_GLUE_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; ABC_HEIGHT_PRICE_PLACE_LEMMA];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(A->real)->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `!Q. Q IN S ==> Q IN tr_arith_fin_place (k:A ring)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q x. Q IN S /\ x IN tr_tensor_layout_fmt L
           ==> (Y:((A->real)+(A->bool))->idx->A) (INR Q) x IN ring_carrier k) /\
    (!Q. Q IN S ==> rh_bot_le ((H:plane_price) L
                                  (Y (INR Q))) (SOME(h - g))) /\
    (!w x. w IN infinite_places k /\ x IN tr_tensor_layout_fmt L
           ==> Y (INL w) x IN ring_carrier k) /\
    (!w. w IN infinite_places k
         ==> rh_bot_le (H L (Y (INL w))) (SOME(h - g)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_HEIGHT_PRICE_PLACE_LEMMA];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\x. ring_sum k S
           (\Q. ring_mul k ((d:(A->bool)->A) Q)
                  ((Y:((A->real)+(A->bool))->idx->A) (INR Q) x))`;
    `\x. ring_sum k (infinite_places k)
           (\i. ring_mul k ((e:(A->real)->A) i)
                  ((Y:((A->real)+(A->bool))->idx->A) (INL i) x))`] THEN
  ASM_REWRITE_TAC[abc_height_price_patched; RING_SUM] THEN REPEAT CONJ_TAC) THENL
   [MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `H:plane_price`; `s:real^2->bool`;
    `L:(real^2)layout`; `S:(A->bool)->bool`; `h:real`; `g:real`;
    `abc_height_price_overhead (k:A ring) s S`;
    `\Q:A->bool. (Y:((A->real)+(A->bool))->idx->A) (INR Q)`;
    `d:(A->bool)->A`] ABC_HEIGHT_PRICE_COMBINATION)) THEN
  ASM_SIMP_TAC[abc_height_price_overhead; REAL_LE_MAX; REAL_LE_REFL];
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `H:plane_price`; `s:real^2->bool`;
    `L:(real^2)layout`; `infinite_places (k:A ring)`; `h:real`; `g:real`;
    `abc_height_price_overhead (k:A ring) s S`;
    `\w:A->real. (Y:((A->real)+(A->bool))->idx->A) (INL w)`;
    `e:(A->real)->A`] ABC_HEIGHT_PRICE_COMBINATION)) THEN
  ASM_SMT_TAC[abc_height_price_overhead; FINITE_INFINITE_PLACES];
    ASM_SMT_TAC[abc_height_price_bound; ABC_HEIGHT_PRICE_GA_FIN];
    ASM_SMT_TAC[ABC_HEIGHT_PRICE_GA_INF]]);;
