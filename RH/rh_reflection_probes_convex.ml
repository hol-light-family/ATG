(* ========================================================================= *)
(* Convexity of rate suprema. To bound a cost, bound each implementation:    *)
(* every request at an intermediate scale has antecedents at the two         *)
(* endpoints; scale each mask according to its request. The joint convexity  *)
(* inequality relates the costs of three batches (RH_PROBES_COST_LE_CONVEX); *)
(* in particular the cost of a batch with one band of probes at a varying    *)
(* common scale is convex in the scale (RH_PROBES_COST_CONVEX_BAND).         *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_implementation.ml,                      *)
(* RH/rh_reflection_probes_tariff.ml and                                     *)
(* RH/rh_reflection_probes_batch.ml).                                        *)
(* - The modulus is prime (prime q), the labels are the carrier of the view  *)
(*   Tv, FINITE and nonempty, and the cold price is J with                   *)
(*   rh_cold_price (integer_mod_ring q) J.                                   *)
(* - Batches are in rh_probes_batch q (rh_view_carrier Tv); a good batch is  *)
(*   rh_probes_good; the rates are rh_probes_rates q J Tv X; that c is the   *)
(*   least upper bound of a set is written out (an upper bound below every   *)
(*   upper bound). A request z is a pair: its PL function scaled by b is     *)
(*   rh_pl_smul b (SND z), its signal is FST z.                              *)
(* - RH_PROBES_COST_CONVEX_BAND: the index set of the band is a FINITE set   *)
(*   Is of any type I; x is x:idx->I->int with residue values; the band at   *)
(*   the scale t is rh_probes_single_band (rh_view_carrier Tv) Is x          *)
(*   (rh_pl_smul t f); convexity is real_convex_on of the set of t with      *)
(*   0 < t.                                                                  *)
(* - The proof uses the scale convexity of mask prices                       *)
(*   (RH_PRICING_MASK_PRICE_LE_SCALE of                                      *)
(*   RH/rh_activation_mask_price_convex.ml).                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_implementation.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_activation_mask_price_convex.ml";;
needs "RH/rh_pressure_mask_affine.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PROBES_COST_LE_CONVEX = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (Z:((idx->int)#pl)->bool) X Y cZ cX cY u v.
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        Z IN rh_probes_batch q (rh_view_carrier Tv) /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\
        Y IN rh_probes_batch q (rh_view_carrier Tv) /\
        rh_probes_good Z /\
        (!w. w IN rh_probes_rates q J Tv Z ==> w <= cZ) /\
        (!b. (!w. w IN rh_probes_rates q J Tv Z ==> w <= b) ==> cZ <= b) /\
        (!w. w IN rh_probes_rates q J Tv X ==> w <= cX) /\
        (!b. (!w. w IN rh_probes_rates q J Tv X ==> w <= b) ==> cX <= b) /\
        (!w. w IN rh_probes_rates q J Tv Y ==> w <= cY) /\
        (!b. (!w. w IN rh_probes_rates q J Tv Y ==> w <= b) ==> cY <= b) /\
        &0 <= u /\ &0 <= v /\ u + v = &1 /\
        (!z. z IN Z
             ==> ?b c. &0 < b /\ &0 < c /\ u * b + v * c = &1 /\
                       (FST z,rh_pl_smul b (SND z)) IN X /\
                       (FST z,rh_pl_smul c (SND z)) IN Y)
        ==> cZ <= u * cX + v * cY`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  X_GEN_TAC `w:real` THEN REWRITE_TAC[rh_probes_rates; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (X_CHOOSE_THEN `As:idx->bool`
    (X_CHOOSE_THEN `M:idx->rh_mask` (X_CHOOSE_THEN `x:idx->idx->int`
      STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
    MATCH_MP RH_PROBES_IMPLEMENTS_MARGIN o CONJ (ASSUME `FINITE (As:idx->bool)`)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:idx->pl` (LABEL_TAC "hf")) THEN
  SUBGOAL_THEN
   `?bs cs. !i. i IN As
                ==> &0 < bs i /\ &0 < cs i /\ u * bs i + v * cs i = &1 /\
                    ((x:idx->idx->int) i,rh_pl_smul (bs i) ((fs:idx->pl) i)) IN X /\
                    (x i,rh_pl_smul (cs i) (fs i)) IN Y`
  (X_CHOOSE_THEN `bs:idx->real` (X_CHOOSE_THEN `cs:idx->real`
     (LABEL_TAC "hbc"))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S (r:idx->real).
        (!i. i IN As ==> &0 < r i /\
                         ((x:idx->idx->int) i,rh_pl_smul (r i) ((fs:idx->pl) i)) IN S)
        ==> rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As
              (\i. rh_mask_scale (M i) (r i)) x -
            rh_price_center (integer_mod_ring q) J Tv IN
            rh_probes_rates q J Tv S`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PROBES_RATE_MEM THEN
    ASM_SIMP_TAC[RH_MASK_SCALE_VALID; rh_probes_implements] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    EXISTS_TAC `rh_pl_smul ((r:idx->real) i) ((fs:idx->pl) i)` THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(r:idx->real) i * d` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; RH_MASK_SCALE_PROFILE_APPLY; RH_PL_SMUL_APPLY] THEN
    X_GEN_TAC `P:real^2` THEN
    USE_THEN "hf" (MP_TAC o SPEC `P:real^2` o CONJUNCT2 o
      C MATCH_MP (ASSUME `(i:idx) IN As`) o SPEC `i:idx`) THEN
    REWRITE_TAC[REAL_ARITH `a * b - a * c = a * (b - c)`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ABBREV_TAC `ctr = rh_price_center (integer_mod_ring q)
    (J:plane_price_int) (Tv:(real^2)view)` THEN
  ABBREV_TAC `pb = rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As
              (\i. rh_mask_scale (M i) ((bs:idx->real) i)) x` THEN
  ABBREV_TAC `pc = rh_pricing_mask_price (integer_mod_ring q) (integer_mod_ring q)
              (rh_cold_price_pricing (integer_mod_ring q) J) t Tv As
              (\i. rh_mask_scale (M i) ((cs:idx->real) i)) x` THEN
  SUBGOAL_THEN `pb - ctr <= cX /\ pc - ctr <= cY` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `integer_mod_ring q`;
                 `rh_cold_price_pricing (integer_mod_ring q) J`; `t:real`;
                 `Tv:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->int`; `u:real`; `v:real`; `bs:idx->real`;
                 `cs:idx->real`] RH_PRICING_MASK_PRICE_LE_SCALE) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_PRICING] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_IMPLEMENTS_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `u * (pb - ctr) <= u * cX /\ v * (pc - ctr) <= v * cY`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `u * ctr + v * ctr = ctr` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; REAL_MUL_LID];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: scaling of PL functions.                                 *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_CONVEX_SMUL_ONE = prove
 (`!f:pl. rh_pl_smul (&1) f = f`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SMUL_APPLY]);;

let RH_PROBES_CONVEX_SMUL_SMUL = prove
 (`!r s (f:pl). rh_pl_smul r (rh_pl_smul s f) = rh_pl_smul (r * s) f`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SMUL_APPLY]);;

let RH_PROBES_COST_CONVEX_BAND = prove
 (`!q (J:plane_price_int) (Tv:(real^2)view)
    (cost:(((idx->int)#pl)->bool)->real) X (f:pl) (Is:I->bool)
    (x:idx->I->int).
        prime q /\
        rh_cold_price (integer_mod_ring q) J /\
        FINITE (rh_view_carrier Tv) /\ ~(rh_view_carrier Tv = {}) /\
        (!Y. Y IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good Y
             ==> (!w. w IN rh_probes_rates q J Tv Y ==> w <= cost Y) /\
                 (!b. (!w. w IN rh_probes_rates q J Tv Y ==> w <= b)
                      ==> cost Y <= b)) /\
        X IN rh_probes_batch q (rh_view_carrier Tv) /\ rh_probes_good X /\
        rh_probes_is_probe f /\ FINITE Is /\
        (!e a. e IN rh_view_carrier Tv /\ a IN Is
               ==> x e a IN ring_carrier (integer_mod_ring q))
        ==> (\t. cost (X UNION
                       rh_probes_single_band (rh_view_carrier Tv) Is x
                         (rh_pl_smul t f)))
            real_convex_on {t:real | &0 < t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[real_convex_on; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:real`; `c:real`; `u:real`; `v:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < u * b + v * c` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `a = u * b + v * c` THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> (X:((idx->int)#pl)->bool) UNION
            rh_probes_single_band (rh_view_carrier (Tv:(real^2)view))
              (Is:I->bool) (x:idx->I->int) (rh_pl_smul t f) IN
            rh_probes_batch q (rh_view_carrier Tv) /\
            rh_probes_good
              (X UNION rh_probes_single_band (rh_view_carrier Tv) Is x
                         (rh_pl_smul t f))`
  (LABEL_TAC "good") THENL
   [ASM_SIMP_TAC[RH_PROBES_BATCH_UNION; RH_PROBES_SINGLE_BAND_BATCH] THEN
    ASM_SMT_TAC[RH_PROBES_GOOD_UNION; RH_PROBES_GOOD_SINGLE_BAND;
      RH_PROBES_IS_PROBE_SMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PROBES_COST_LE_CONVEX THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `J:plane_price_int`; `Tv:(real^2)view`;
    `(X:((idx->int)#pl)->bool) UNION
     rh_probes_single_band (rh_view_carrier (Tv:(real^2)view)) (Is:I->bool)
       (x:idx->I->int) (rh_pl_smul a f)`;
    `(X:((idx->int)#pl)->bool) UNION
     rh_probes_single_band (rh_view_carrier (Tv:(real^2)view)) (Is:I->bool)
       (x:idx->I->int) (rh_pl_smul b f)`;
    `(X:((idx->int)#pl)->bool) UNION
     rh_probes_single_band (rh_view_carrier (Tv:(real^2)view)) (Is:I->bool)
       (x:idx->I->int) (rh_pl_smul c f)`] THEN
  USE_THEN "good" (fun th ->
    STRIP_ASSUME_TAC(MP (SPEC `a:real` th) (ASSUME `&0 < a`)) THEN
    STRIP_ASSUME_TAC(MP (SPEC `b:real` th) (ASSUME `&0 < b`)) THEN
    STRIP_ASSUME_TAC(MP (SPEC `c:real` th) (ASSUME `&0 < c`))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `z:(idx->int)#pl` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `&1`] THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID; RH_PROBES_CONVEX_SMUL_ONE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b / a`; `c / a`] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[real_div; REAL_MUL_ASSOC; GSYM REAL_ADD_RDISTRIB; REAL_MUL_RINV;
      REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_probes_single_band; IN_IMAGE; RH_PROBES_CONVEX_SMUL_SMUL;
    REAL_DIV_RMUL]);;
