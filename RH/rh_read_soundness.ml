(* ========================================================================= *)
(* Soundness of free knowledge. By the read-knowledge rules, a signal known  *)
(* on a profile by the certificate rules is either zero or valid on a        *)
(* genuine profile majorizing the claimed one; hence it is valid (read at    *)
(* zero cost) on every certified genuine profile, for any cold price of      *)
(* characteristic q.                                                         *)
(*                                                                           *)
(*   RH_VIEW_KNOWS_VALID_MAJORANT     zero, or valid on a majorizing profile *)
(*   RH_VIEW_KNOWS_VALID              valid on a certified genuine profile   *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_certificates.ml and                   *)
(* RH/rh_read_finite_read.ml).                                               *)
(* - That x is known on f is rh_view_knows V q G x f at the carrier type idx *)
(*   (G:idx group; the predicate is polymorphic in the carrier type; reads   *)
(*   need idx-coded signals). It implies abelian_group G and that x maps the *)
(*   carrier into G (RH_VIEW_KNOWS_IN_CARRIER), so these are not separate    *)
(*   hypotheses; that G is finite is FINITE (group_carrier G). The profiles  *)
(*   of rh_view_knows are functions real^2->real; the genuine profile g is   *)
(*   used as rh_profile_fun g.                                               *)
(* - The read-knowledge rules are no hypothesis: the proofs cite them        *)
(*   (theorems RH_COLD_PRICE_VALID_... of RH/rh_read_free_cost.ml) at the    *)
(*   type A of the field k; the cold price is rh_cold_price k P; that q is   *)
(*   a prime and the characteristic of k is prime q and ring_char k = q.     *)
(* - That x is zero is x e = group_id G on the carrier.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_read_certificates.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_read_free_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_VIEW_KNOWS_VALID_MAJORANT = prove
 (`!(k:A ring) P q (G:idx group) (V:(real^2)view) (x:idx->idx)
    (f:real^2->real).
        rh_cold_price k P /\
        prime q /\ ring_char k = q /\ FINITE (group_carrier G) /\
        rh_view_knows V q G x f
        ==> (!e. e IN rh_view_carrier V ==> x e = group_id G) \/
            ?g. rh_cold_price_valid k P G V x g /\
                !z. f z <= rh_profile_fun g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (group_carrier (G:idx group))` THEN
  UNDISCH_TAC `ring_char (k:A ring) = q` THEN UNDISCH_TAC `prime q` THEN
  UNDISCH_TAC `rh_view_knows (V:(real^2)view) q (G:idx group) (x:idx->idx)
                 (f:real^2->real)` THEN
  MAP_EVERY SPEC_TAC
   [(`f:real^2->real`,`f:real^2->real`); (`x:idx->idx`,`x:idx->idx`);
    (`G:idx group`,`G:idx group`); (`q:num`,`q:num`);
    (`V:(real^2)view`,`V:(real^2)view`)] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:A`]
    (derive_strong_induction(RH_VIEW_KNOWS_RULES,RH_VIEW_KNOWS_INDUCT))) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP RH_VIEW_KNOWS_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THENL
   [(* of_holds *)
    DISJ2_TAC THEN EXISTS_TAC `rh_profile_span s` THEN CONJ_TAC THENL
     [REWRITE_TAC[rh_profile_span] THEN
      MATCH_MP_TAC RH_READ_FREE_COST_HOLDS THEN
      ASM_SIMP_TAC[RH_CELL_HULL] THEN
      SUBGOAL_THEN
       `rh_cell_hull s SUBSET
        {a | rh_view_holds (rh_view_center (V:(real^2)view)) a (x:idx->idx)}`
      MP_TAC THENL
       [REWRITE_TAC[rh_cell_hull] THEN ASM_SIMP_TAC[HULL_MINIMAL; RH_VIEW_CONVEX_HOLDS;
          INSERT_SUBSET; SUBSET; IN_ELIM_THM; RH_VIEW_HOLDS_ZERO];
        REWRITE_TAC[SUBSET; IN_ELIM_THM]];
      ASM_SMT_TAC[RH_PROFILE_APPLY_NONNEG; rh_profile_span;
        RH_CELL_PROFILE_APPLY; RH_CELL_HULL; RH_CELL_INNER_LE_SUPPORT; RH_CELL_MEM_HULL]];
    (* weaken_homogeneous *)
    ASM_SMT_TAC[RH_PROFILE_APPLY_NONNEG; RH_PROFILE_APPLY_SMUL;
      REAL_LE_LMUL_EQ];
    (* add *)
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `gx:rh_profile` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `gy:rh_profile` STRIP_ASSUME_TAC)) THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      ASM_SMT_TAC[RH_READ_COST_COMPARISON_VALID_CONGR; GROUP_MUL_LID];
      ASM_SMT_TAC[RH_READ_COST_COMPARISON_VALID_CONGR; GROUP_MUL_RID];
      DISJ2_TAC THEN EXISTS_TAC `rh_profile_inf gx gy` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RH_READ_FREE_COST_ADD THEN ASM_SMT_TAC[RH_COLD_PRICE_VALID_MONO;
          rh_profile_le; RH_PROFILE_INF_APPLY];
        ASM_REWRITE_TAC[RH_PROFILE_INF_APPLY; REAL_LE_MIN]]];
    (* neg *)
    ASM_SMT_TAC[GROUP_INV_ID; RH_COLD_PRICE_VALID_NEG];
    (* map *)
    ASM_SMT_TAC[group_homomorphism; RH_READ_FREE_COST_MAP];
    (* bilinear *)
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `gx:rh_profile` STRIP_ASSUME_TAC)) THENL
     [ASM_SMT_TAC[group_homomorphism];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `gy:rh_profile` STRIP_ASSUME_TAC)) THENL
     [ASM_SMT_TAC[group_homomorphism];
      ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                   `G:idx group`; `H:idx group`; `M:idx group`;
                   `V:(real^2)view`; `x:idx->idx`; `y:idx->idx`;
                   `gx:rh_profile`; `gy:rh_profile`; `u:idx->idx->idx`]
      RH_READ_FREE_COST_BIADD) THEN
    ASM_SMT_TAC[];
    (* sup *)
    ASM_SMT_TAC[RH_READ_FREE_COST_SUP; RH_PROFILE_SUP_APPLY];
    (* congr *)
    ASM_SMT_TAC[RH_READ_COST_COMPARISON_VALID_CONGR]]);;

let RH_VIEW_KNOWS_VALID = prove
 (`!(k:A ring) P q (G:idx group) (V:(real^2)view) (x:idx->idx)
    (g:rh_profile).
        rh_cold_price k P /\
        prime q /\ ring_char k = q /\ FINITE (group_carrier G) /\
        rh_view_knows V q G x (rh_profile_fun g)
        ==> rh_cold_price_valid k P G V x g`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_IN_CARRIER; RH_VIEW_KNOWS_VALID_MAJORANT;
    RH_READ_COST_COMPARISON_VALID_CONGR; RH_READ_FREE_COST_CONST; GROUP_ID;
    RH_COLD_PRICE_VALID_MONO; rh_profile_le]);;
