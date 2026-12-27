(* ========================================================================= *)
(* Residue extraction costs. Specialization (a reduction of the pricing)     *)
(* decreases the mask price; when the mask profiles at a label signal cover  *)
(* all large horizontal momenta up to contraction by powers of q             *)
(* (rh_activation_extraction_reach), a copy of the reduced signal at the     *)
(* matching site costs at most a constant divided by the scale (Frobenius    *)
(* read extraction).                                                         *)
(*                                                                           *)
(*   RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE                        *)
(*                                 a reduction decreases the mask price      *)
(*   rh_activation_extraction_reach q v As M x z   the covering condition    *)
(*   RH_ACTIVATION_EXTRACTION_REACH_COPY       the cost of the copy          *)
(*                                                                           *)
(* Encoding (RH/rh_activation_mask_price_basic.ml,                           *)
(* RH/rh_activation_extraction_reduction.ml,                                 *)
(* RH/rh_price_geometry_axis.ml). Pricings, labels, masks and signals as     *)
(* in RH/rh_activation_mask_price_basic.ml. The residue field is kk:C ring   *)
(* with field kk, the reduction map is rho:A->C with                         *)
(* ring_homomorphism (r,kk) rho, the cold price is Jc with                   *)
(* rh_cold_price kk Jc, its pricing composed with rho is                     *)
(* rh_pricing_comp (rh_cold_price_pricing kk Jc) rho, and the reduction      *)
(* condition is rh_activation_extraction_is_reduction r pr rho Jc. In        *)
(* RH_ACTIVATION_EXTRACTION_REACH_COPY the residue field is                  *)
(* integer_mod_ring q with prime q.                                          *)
(* rh_activation_extraction_reach: for all large s is: for all s at least    *)
(* some s0; the mask index is i IN As; x i = z is the equality of the        *)
(* signals as functions on idx (as for rh_activation_sensors_has in          *)
(* RH/rh_activation_sensor_tent.ml, whose users produce it); the             *)
(* horizontal momentum is p$1, its contraction s / &q pow n.                 *)
(* RH_ACTIVATION_EXTRACTION_REACH_COPY: the site is v % rh_axis, the view    *)
(* with the copy is rh_view_sup V (rh_view_copy (rh_view_carrier V)          *)
(* (v % rh_axis) (\l. rho (z l))); the label signal z has values in the      *)
(* carrier of r on the labels.                                               *)
(* In the proof of RH_ACTIVATION_EXTRACTION_REACH_COPY the read is the       *)
(* finite sup (rh_pl_finset_sup) of the profiles of the masks reading the    *)
(* signal (RH_BOSE_READ_SUP_PRIME of RH/rh_pressure_bose_tap_pl.ml), and     *)
(* its Frobenius cover has bound max (v * s0) 1.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_extraction_reduction.ml";;
needs "RH/rh_activation_mask_price_basic.ml";;
needs "RH/rh_price_geometry_axis.ml";;
needs "RH/rh_activation_mask_price_change.ml";;
needs "RH/rh_activation_mask_price_read.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_pressure_bose_dominance.ml";;
needs "RH/rh_reflection_frob_read_mask_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_EXTRACTION_IS_REDUCTION_MASK_PRICE = prove
 (`!(r:A ring) (a:B ring)
    (pr:pricing)
    (kk:C ring) (rho:A->C) (Jc:(real^2)layout->(idx->C)->real option)
    (t:real) (V:(real^2)view) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A).
        rh_pricing r a pr /\ field kk /\ ring_homomorphism (r,kk) rho /\
        rh_cold_price kk Jc /\
        rh_activation_extraction_is_reduction r pr rho Jc /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r)
        ==> rh_pricing_mask_price r kk
              (rh_pricing_comp (rh_cold_price_pricing kk Jc) rho) t V As M x <=
            rh_pricing_mask_price r a pr t V As M x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_pricing (r:A ring) (kk:C ring)
                  (rh_pricing_comp (rh_cold_price_pricing kk Jc) rho)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICING_COMP; RH_COLD_PRICE_PRICING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `kk:C ring`; `a:B ring`;
                 `rh_view_mask_bose (r:A ring) V As M x`;
                 `rh_pricing_comp (rh_cold_price_pricing (kk:C ring) Jc) (rho:A->C)`;
                 `pr:pricing`; `t:real`] RH_BOSE_PRESS_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[RH_PRICING_COMP_APPLY; RH_COLD_PRICE_PRICING_APPLY] THEN
    ASM_SMT_TAC[rh_activation_extraction_is_reduction; RH_ACTIVATION_MASK_PRICE_CHANGE_BOSE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICING_PRESS_MASK_BOSE; lib_ereal_le] THEN REAL_ARITH_TAC);;

let rh_activation_extraction_reach = new_definition
 `rh_activation_extraction_reach (q:num) (v:real) (As:idx->bool)
     (M:idx->rh_mask) (x:idx->idx->A) (z:idx->A) <=>
    ?s0. !s. s0 <= s
             ==> ?(n:num) i.
                   i IN As /\ x i = z /\
                   !p:real^2. p$1 = s / &q pow n
                              ==> v * p$1 <= rh_pl_fun (rh_mask_profile (M i)) p`;;

let RH_ACTIVATION_EXTRACTION_REACH_COPY = prove
 (`!(r:A ring) (q:num) (v:real) (As:idx->bool) (M:idx->rh_mask)
    (x:idx->idx->A) (z:idx->A) (rho:A->int)
    (Jq:plane_price_int) (V:(real^2)view).
        prime q /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE As /\ (!i. i IN As ==> rh_mask_valid (M i)) /\
        (!i. i IN As ==> rh_pl_fun (rh_mask_profile (M i)) (vec 0) < &0) /\
        (!i l. i IN As /\ l IN rh_view_carrier V ==> x i l IN ring_carrier r) /\
        (!l. l IN rh_view_carrier V ==> z l IN ring_carrier r) /\
        rh_activation_extraction_reach q v As M x z /\ &0 < v /\
        ring_homomorphism (r,integer_mod_ring q) rho /\
        rh_cold_price (integer_mod_ring q) Jq
        ==> ?c. !t. &0 < t
                    ==> rh_pricing_mask_price r (integer_mod_ring q)
                          (rh_pricing_comp
                             (rh_cold_price_pricing (integer_mod_ring q) Jq) rho)
                          t (rh_view_sup V
                               (rh_view_copy (rh_view_carrier V) (v % rh_axis)
                                  (\l. rho (z l))))
                          As M x <=
                        rh_pricing_mask_price r (integer_mod_ring q)
                          (rh_pricing_comp
                             (rh_cold_price_pricing (integer_mod_ring q) Jq) rho)
                          t V As M x + c / t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s0:real` o GEN_REWRITE_RULE I
    [rh_activation_extraction_reach]) THEN
  ABBREV_TAC `Is = {i | i IN As /\ (x:idx->idx->A) i = z}` THEN
  SUBGOAL_THEN `FINITE (Is:idx->bool) /\ ~(Is = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Is" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `As:idx->bool` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[SUBSET; IN_ELIM_THM]];
      FIRST_X_ASSUM(MP_TAC o SPEC `s0:real`) THEN REWRITE_TAC[REAL_LE_REFL; GSYM MEMBER_NOT_EMPTY;
        IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier (r:A ring)
                    ==> (rho:A->int) y IN ring_carrier (integer_mod_ring q)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r:A ring,integer_mod_ring q) (rho:A->int)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `g = rh_pl_finset_sup (Is:idx->bool) (\i. rh_mask_profile ((M:idx->rh_mask) i))` THEN
  ABBREV_TAC `Am = max (v * s0) (&1)` THEN
  SUBGOAL_THEN `&0 < Am` ASSUME_TAC THENL [EXPAND_TAC "Am" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `Am * &q` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `integer_mod_ring q`; `rh_cold_price_pricing (integer_mod_ring q) Jq`;
    `t:real`; `V:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
    `\i l. (rho:A->int) ((x:idx->idx->A) i l)`; `\l. (rho:A->int) ((z:idx->A) l)`;
    `g:pl`; `Am:real`; `v % rh_axis`] RH_PRICING_MASK_PRICE_FROB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RH_COLD_PRICE_PRICING] THEN CONJ_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC RH_BOSE_READ_SUP_PRIME THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN EXPAND_TAC "Is" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(\l. (rho:A->int) ((z:idx->A) l)) = (\l. rho ((x:idx->idx->A) i l))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RH_VIEW_READ_MASK_BOSE];
      REWRITE_TAC[rh_frob_cover] THEN X_GEN_TAC `P:real^2` THEN
    REWRITE_TAC[DOT_LMUL; rh_axis; DOT_2; VECTOR_2; REAL_MUL_LID; REAL_MUL_LZERO;
                REAL_ADD_RID; VECTOR_MUL_COMPONENT] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `s0 <= (P:real^2)$1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `v:real` THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(P:real^2)$1`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv(&q pow n) % (P:real^2)`) THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; real_div; REAL_MUL_SYM] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; REAL_LE_SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
      EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `i:idx` THEN EXPAND_TAC "Is" THEN ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL]];
    DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_ring q`; `integer_mod_ring q`;
                 `rh_cold_price_pricing (integer_mod_ring q) Jq`; `t:real`;
                 `V:(real^2)view`; `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->A`; `rho:A->int`] RH_PRICING_MASK_PRICE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `integer_mod_ring q`; `integer_mod_ring q`;
                 `rh_cold_price_pricing (integer_mod_ring q) Jq`; `t:real`;
                 `rh_view_sup V (rh_view_copy (rh_view_carrier V) (v % rh_axis)
                    (\l. (rho:A->int) ((z:idx->A) l)))`;
                 `As:idx->bool`; `M:idx->rh_mask`;
                 `x:idx->idx->A`; `rho:A->int`] RH_PRICING_MASK_PRICE_MAP) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_PRICING; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; INTER_IDEMPOT] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[]]);;
