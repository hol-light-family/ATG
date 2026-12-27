(* ========================================================================= *)
(* A finite menu lattice rule for profiles, the demands (a height and a      *)
(* score), the values that are ready at a radius, and the additive           *)
(* localization: an additive property of the values of a raster holds as     *)
(* soon as it holds for the scaled values that are ready at one radius.      *)
(*                                                                           *)
(*   :beal_lm_h_demand                the demands: the pairs (height,score)  *)
(*   beal_lm_h_demand_height d, _score d                                     *)
(*                                    the two components of a demand         *)
(*   beal_lm_h_demand_eligible d f r  the demand d is eligible at the        *)
(*                                    radius r                               *)
(*   beal_lm_h_ready Lm D W si S f d b r k x                                 *)
(*                                    the value x is ready at the radius r   *)
(*   BEAL_LM_H_COMMON                 a finite family in a directed set has  *)
(*                                    a common bound                         *)
(*   BEAL_LM_H_LATTICE_RULE           the finite menu lattice rule           *)
(*   BEAL_LM_H_LOCALIZE               the additive localization              *)
(*                                                                           *)
(* Encoding (as in Beal/beal_profile_raster_basic.ml and                     *)
(* Beal/beal_profile_raster_laws.ml).                                        *)
(* - The finite index set of the demands is a set D:C->bool of any type C    *)
(*   with FINITE D (Beal/beal_profile_product_binary.ml takes a finite set   *)
(*   of pairs); a family of demands is d:C->beal_lm_h_demand, used on D      *)
(*   only. D may be empty.                                                   *)
(* - A demand is a pair (height,score) of two real numbers without           *)
(*   invariant, with the two accessors.                                      *)
(* - A value x of a screen is a function (B)beal_lm_iota->samples->idx       *)
(*   typed by beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x (it   *)
(*   is the carrier of the family of groups of a screen by                   *)
(*   BEAL_PROF_SHAPE_XGROUP). The sum of x and y is beal_pc_val_add          *)
(*   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) x y; the value x        *)
(*   scaled by c is (\i w. beal_lm_g_sc Lm S c i (x i w)).                   *)
(* - beal_lm_h_ready is a definition by a quantifier over the demands        *)
(*   j IN D; it has no typing conjunct (it is vacuous when no demand is      *)
(*   eligible).                                                              *)
(* - The order g i <= j of profiles (the pointwise order of functions on     *)
(*   ALL reals) is !x. g i x <= j x; the meet of u and v is                  *)
(*   (\r. min (u r) (v r)).                                                  *)
(* - Eventually in b, towards minus infinity, is                             *)
(*   eventually (\b. ..) at_neginfinity.                                     *)
(* - The Bose laws (Beal/beal_bose_existence.ml): the statement of           *)
(*   BEAL_LM_H_LOCALIZE has the typing only, and the needs line of that      *)
(*   file is a comment (it is loaded through                                 *)
(*   Beal/beal_profile_product_transfer.ml).                                 *)
(* - BEAL_LM_H_LOCALIZE: the property pr (p is the prime) is a predicate on  *)
(*   all functions, and the two hypotheses on it are asked for TYPED values  *)
(*   only (x, y with beal_pc_val). The conclusion needs no typing: a value   *)
(*   that W has on a raster is typed (a screen is normalized). No            *)
(*   hypothesis on the world W: if W is not a world of the series the        *)
(*   conclusion is vacuous.                                                  *)
(* - BEAL_LM_H_COMMON: the relation R on a type Y has transitivity as a      *)
(*   hypothesis; the family x is used on D only.                             *)
(* Lemmas: BEAL_LM_H_DEMAND_HEIGHT, _SCORE (the accessors at a pair);        *)
(* BEAL_LM_H_DEMAND_ELIGIBLE_PAIR (eligible at a pair; the form in which     *)
(* Beal/beal_profile_product_separation.ml uses it); for                     *)
(* BEAL_LM_H_LOCALIZE: BEAL_LM_H_LOCALIZE_BOUND (a finite family of reals    *)
(* is bounded), _SC_ONE (the scaling by one is the identity on the           *)
(* carrier), _GROUP (three identities in an abelian group with an            *)
(* endomorphism), _VAL (the same for values of a screen).                    *)
(* Proofs. BEAL_LM_H_COMMON: induction on the finite set.                    *)
(* BEAL_LM_H_LATTICE_RULE: two uses of BEAL_LM_H_COMMON (the join over the   *)
(* demands realized at a radius, then the meet over the realized             *)
(* signatures; the signatures are the finitely many subsets of D).           *)
(* BEAL_LM_H_LOCALIZE: BEAL_LM_EVENTUAL_TRANSFER_LE,                         *)
(* BEAL_PC_WORLD_HAS_TRANSFER, BEAL_LM_RASTER_LINE, BEAL_LM_G_Q_MONO,        *)
(* BEAL_LM_G_SCORE_ONE, BEAL_LM_G_EXISTS_SCORE, BEAL_LM_H_LATTICE_RULE with  *)
(* BEAL_LM_RASTER_INF and BEAL_PC_WORLD_HAS_INF, BEAL_LM_RASTER_MONO,        *)
(* BEAL_LM_G_RADIAL_BEND_POS; BEAL_LM_RED_ONE and                            *)
(* BEAL_PROF_SHAPE_SCALE_ONE_APPLY for the scaling by one, which is the      *)
(* identity ON the carrier.                                                  *)
(* Inputs: Beal/beal_profile_product_transfer.ml. Uses the Bose laws.        *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_transfer.ml";;
(* needs "Beal/beal_bose_existence.ml";; the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A finite menu lattice rule.                                               *)
(* ------------------------------------------------------------------------- *)

(* A finite family in a directed set has a common bound                      *)
let BEAL_LM_H_COMMON = prove
 (`!(D:C->bool) (R:Y->Y->bool) pr x.
           FINITE D /\
           (!x y z. R x y /\ R y z ==> R x z) /\
           (?x. pr x) /\
           (!x y. pr x /\ pr y ==> ?z. pr z /\ R x z /\ R y z) /\
           (!i. i IN D ==> pr (x i))
           ==> ?z. pr z /\ !i. i IN D ==> R (x i) z`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`D:C->bool`,`D:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
 [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  ASM_MESON_TAC[]);;

(* A finite menu lattice rule. If at each radius satisfying all demands      *)
(* under the target at that radius forces good, the target itself is good    *)
let BEAL_LM_H_LATTICE_RULE = prove
 (`!(D:C->bool) a f good g.
           FINITE D /\
           beal_prof_radial a f /\
           (!g'. beal_prof_radial a g' /\ good g' /\ (!r. &0 < r ==> g' r <= f r) ==> good f) /\
           (!u v. beal_prof_radial a u /\ beal_prof_radial a v /\ good u /\ good v ==> good
            (\r. min (u r) (v r))) /\
           (!i. i IN D ==> beal_prof_radial a (g i)) /\
           (!r j. &0 < r /\ beal_prof_radial a j /\
            (!i. i IN D /\ g i r <= f r ==> !x. g i x <= j x) ==> good j)
           ==> good f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mono") (CONJUNCTS_THEN2 (LABEL_TAC "inf")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))) THEN
  ABBREV_TAC `sg = \r:real. {i:C | i IN D /\ (g:C->real->real) i r <= f r}` THEN
  SUBGOAL_THEN
   `!r i. i IN (sg:real->C->bool) r <=>
          i IN D /\ (g:C->real->real) i r <= f r`
  ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `!r0. &0 < r0
         ==> ?j. beal_prof_radial a j /\ (good:(real->real)->bool) j /\
                 (!r. &0 < r /\ (sg:real->C->bool) r = sg r0 ==> j r <= f r)`
  MP_TAC THENL
   [X_GEN_TAC `r0:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(sg:real->C->bool) r0`;
      `\(u:real->real) (v:real->real). !x. u x <= v x`;
      `\j:real->real. beal_prof_radial a j /\
                      (!r. &0 < r /\ (sg:real->C->bool) r = sg r0
                           ==> j r <= f r)`;
      `g:C->real->real`] BEAL_LM_H_COMMON) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_SUBSET];
        MESON_TAC[REAL_LE_TRANS];
        EXISTS_TAC `\r:real. a:real` THEN ASM_SMT_TAC[BEAL_PROF_RADIAL_CONST; BEAL_PROF_RADIAL_LE];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        EXISTS_TAC `\r:real. max ((x:real->real) r) (y r)` THEN
        ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP; REAL_MAX_LE] THEN REAL_ARITH_TAC;
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `jj:real->real->real`) THEN
  MP_TAC(ISPECL
   [`IMAGE (sg:real->C->bool) {r | &0 < r}`;
    `\(u:real->real) (v:real->real). !x. v x <= u x`;
    `\v:real->real. beal_prof_radial a v /\ (good:(real->real)->bool) v`;
    `\d:C->bool. (jj:real->real->real) (@r. &0 < r /\ (sg:real->C->bool) r = d)`]
   BEAL_LM_H_COMMON) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:C->bool | d SUBSET D}` THEN
      ASM_SIMP_TAC[FINITE_POWERSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      MESON_TAC[REAL_LE_TRANS];
      EXISTS_TAC `(jj:real->real->real) (&1)` THEN
      ASM_SIMP_TAC[REAL_LT_01];
      ASM_SMT_TAC[BEAL_PROF_RADIAL_INF];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Demands and ready values.                                                 *)
(* ------------------------------------------------------------------------- *)

(* Demands: the type of the pairs (height,score)                             *)
new_type_abbrev("beal_lm_h_demand",`:real#real`);;

let beal_lm_h_demand_height = new_definition
 `beal_lm_h_demand_height (d:beal_lm_h_demand) = FST d`;;

let beal_lm_h_demand_score = new_definition
 `beal_lm_h_demand_score (d:beal_lm_h_demand) = SND d`;;

(* the height of a pair                                                      *)
let BEAL_LM_H_DEMAND_HEIGHT = prove
 (`!a b.
           beal_lm_h_demand_height (a,b) = a`,
  REWRITE_TAC[beal_lm_h_demand_height]);;

(* the score of a pair                                                       *)
let BEAL_LM_H_DEMAND_SCORE = prove
 (`!a b.
           beal_lm_h_demand_score (a,b) = b`,
  REWRITE_TAC[beal_lm_h_demand_score]);;

(* A demand is eligible at a radius if the target energy strictly exceeds    *)
(* the affine energy (this includes the test at zero)                        *)
let beal_lm_h_demand_eligible = new_definition
 `beal_lm_h_demand_eligible (d:beal_lm_h_demand) (f:real->real) (r:real) <=>
    r * (beal_lm_h_demand_height d - f r) < beal_lm_h_demand_score d`;;

(* eligible at a pair                                                        *)
let BEAL_LM_H_DEMAND_ELIGIBLE_PAIR = prove
 (`!a b f r.
           beal_lm_h_demand_eligible (a,b) f r <=> r * (a - f r) < b`,
  REWRITE_TAC[beal_lm_h_demand_eligible; beal_lm_h_demand_height;
            beal_lm_h_demand_score]);;

(* x is ready at the radius r if it has all eligible queries, with scores    *)
(* shifted by k to account for a scalar                                      *)
let beal_lm_h_ready = new_definition
 `beal_lm_h_ready (Lm:beal_lm) (D:C->bool) W (si:beal_sector) (S:beal_shape)
                 (f:real->real) (d:C->beal_lm_h_demand) (b:real) (r:real)
                 (k:real) x <=>
    !j. j IN D /\ beal_lm_h_demand_eligible (d j) f r
        ==> &0 < beal_lm_h_demand_score (d j) + k /\
            beal_pc_world_has W
              (beal_lm_g_q Lm si S b (beal_lm_h_demand_height (d j))
                           (beal_lm_h_demand_score (d j) + k)) x`;;

(* ------------------------------------------------------------------------- *)
(* Additive localization.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_LOCALIZE_BOUND = prove
 (`!(D:C->bool) (t:C->real).
        FINITE D ==> ?h. &0 < h /\ !j. j IN D ==> abs(t j) < h`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `h + abs((t:C->real) x) + &1` THEN
  ASM_SMT_TAC[]);;

let BEAL_LM_H_LOCALIZE_SC_ONE = prove
 (`!p (Lm:beal_lm) S i x.
        beal_lm_local_model p Lm /\
        x IN beal_prof_shape_x S (beal_lm_r Lm i)
        ==> beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) i x =
            x`,
  ASM_SMT_TAC[beal_lm_g_sc; beal_prof_shape_xscale; BEAL_LM_RED_ONE; BEAL_PROF_SHAPE_CODE_VEC;
    BEAL_PROF_SHAPE_SCALE_ONE_APPLY]);;

let BEAL_LM_H_LOCALIZE_GROUP = prove
 (`!(G:A group) f x y.
        abelian_group G /\ group_homomorphism (G,G) f /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_inv G y) y = group_id G /\
            group_mul G (group_mul G x (group_inv G y)) y = x /\
            group_mul G (f (group_mul G x (group_inv G y))) (f y) = f x /\
            f x IN group_carrier G /\
            group_mul G x (group_inv G y) IN group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_MUL]);;

let BEAL_LM_H_LOCALIZE_VAL = prove
 (`!p (Lm:beal_lm) S c (z:(B)beal_lm_iota->Z->idx) (y:(B)beal_lm_iota->Z->idx).
        beal_lm_local_model p Lm /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) z /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) y
        ==> beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i))
              (beal_pc_val_sub (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) z y) /\
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i))
              (\i w. beal_lm_g_sc Lm S c i (z i w)) /\
            beal_pc_val_add (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_pc_val_sub (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) z y) y = z /\
            beal_pc_val_add (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i w. beal_lm_g_sc Lm S c i
                 (beal_pc_val_sub (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) z y i w))
              (\i w. beal_lm_g_sc Lm S c i (y i w)) =
            (\i w. beal_lm_g_sc Lm S c i (z i w)) /\
            (\i w. beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) i (z i w)) = z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_val; beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[AND_FORALL_THM] THEN
  ASM_SMT_TAC[BEAL_LM_H_LOCALIZE_GROUP; BEAL_PROF_SHAPE_XGROUP; BEAL_LM_G_SC;
    BEAL_LM_H_LOCALIZE_SC_ONE]);;

(* To prove an additive property of a value satisfying the profile f, it     *)
(* suffices to check on scaled values that are ready (before scaling) at a   *)
(* single radius                                                             *)
let BEAL_LM_H_LOCALIZE = prove
 (`!p (Lm:beal_lm) (D:C->bool) a f d W si S.
           beal_lm_local_model p Lm /\
           FINITE D /\
           beal_prof_radial a f
           ==> eventually
                 (\b. !pr.
                  (!x y. beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\ beal_pc_val
                   (\i. beal_prof_shape_x S (beal_lm_r Lm i)) y /\ pr x /\ pr y ==> pr
                   (beal_pc_val_add (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) x y))
                  /\
                  (!r c k x. &0 <= r /\ beal_lm_g_score Lm c k /\ beal_pc_val
                   (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\ beal_lm_h_ready Lm D W si S f d b
                   r k x ==> pr (\i w. beal_lm_g_sc Lm S c i (x i w)))
                  ==> !x. beal_pc_world_has W (beal_lm_raster Lm si S a f) x ==> pr x)
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`D:C->bool`;
                 `\j:C. beal_lm_h_demand_score ((d:C->beal_lm_h_demand) j)`]
        BEAL_LM_H_LOCALIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`D:C->bool`;
                 `\j:C. beal_lm_h_demand_height ((d:C->beal_lm_h_demand) j)`]
        BEAL_LM_H_LOCALIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`D:C->bool`;
                 `\j:C. inv(beal_lm_h_demand_score ((d:C->beal_lm_h_demand) j))`]
        BEAL_LM_H_LOCALIZE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!j:C. j IN D ==> &0 < beal_lm_h_demand_score (d j) + k) /\
    (!j:C. j IN D ==> beal_lm_h_demand_height (d j) <= h) /\
    &0 < inv B /\
    (!j:C. j IN D /\ &0 < beal_lm_h_demand_score (d j)
           ==> inv B <= beal_lm_h_demand_score (d j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_LT_LINV];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_G_EXISTS_SCORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:B`) THEN
  SUBGOAL_THEN `beal_pc_series (beal_lm_series (Lm:beal_lm))` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_SERIES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' g'. beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_raster Lm si S a' g')`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_RASTER_SCREEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c' i. group_homomorphism
            (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i),
             beal_prof_shape_xgroup S (beal_lm_r Lm i))
            (beal_lm_g_sc Lm S c' i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_G_SC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a' g' z. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
                (beal_lm_raster Lm si S a' g') z
              ==> beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) z`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_LM_RASTER_NORMAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `h:real`; `inv B:real`; `c:B`; `k:real`;
                 `f:real->real`] BEAL_LM_EVENTUAL_TRANSFER_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "test")) THEN
  X_GEN_TAC `x:beal_lm_value` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S b (beal_lm_g_bend b k f)`;
    `beal_lm_raster (Lm:beal_lm) si S b (beal_lm_g_line b h (inv B))`;
    `beal_lm_g_sc (Lm:beal_lm) S c`; `x:beal_lm_value`]
   BEAL_PC_WORLD_HAS_TRANSFER) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun eq ->
    FIRST_X_ASSUM(fun th2 ->
      if can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "beal_pc_probe_transfer")) (concl th2)
      then FIRST_ASSUM(fun th1 ->
             MP_TAC(MATCH_MP BEAL_PC_WORLD_HAS_MONO (CONJ th1 th2)))
      else failwith "no") THEN
    REWRITE_TAC[eq]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_lm_value` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
      (x:beal_lm_value) /\
    beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
      (y:beal_lm_value)` STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `sy:beal_lm_value = \i w. beal_lm_g_sc (Lm:beal_lm) S c i (y i w)` THEN
  SUBGOAL_THEN
   `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
      (sy:beal_lm_value)` ASSUME_TAC THENL
   [EXPAND_TAC "sy" THEN
    ASM_SIMP_TAC[BEAL_LM_H_LOCALIZE_VAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `xs:beal_lm_value =
    beal_pc_val_sub (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)) x sy` THEN
  MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `c:B`; `x:beal_lm_value`;
      `sy:beal_lm_value`] BEAL_LM_H_LOCALIZE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
     is_eq(concl th) && is_var(rand(concl th)) &&
     fst(dest_var(rand(concl th))) = "x")) THEN
  USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "test" (MP_TAC o SPECL
     [`&0`; `ring_1 (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`; `&0`;
      `xs:beal_lm_value`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC;
        ASM_SMT_TAC[BEAL_LM_G_SCORE_ONE];
        ASM_SIMP_TAC[];
        REWRITE_TAC[beal_lm_h_ready; beal_lm_h_demand_eligible;
                    REAL_MUL_LZERO; REAL_ADD_RID] THEN
        X_GEN_TAC `j:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
        EXISTS_TAC `beal_lm_g_q (Lm:beal_lm) si S b h (inv B)` THEN
        ASM_SMT_TAC[BEAL_LM_RASTER_LINE; BEAL_LM_G_Q_MONO]];
      ASM_SIMP_TAC[BEAL_LM_H_LOCALIZE_VAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_prof_radial b (beal_lm_g_bend b k f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_RADIAL_BEND_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
          (beal_lm_raster (Lm:beal_lm) si S b (beal_lm_g_bend b k f)) z
        ==> (pr:beal_lm_value->bool)
              (\i w. beal_lm_g_sc Lm S c i (z i w))`
   (fun th -> EXPAND_TAC "sy" THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
  MP_TAC(ISPECL
   [`D:C->bool`; `b:real`; `beal_lm_g_bend b k f`;
    `\g:real->real.
        !z. beal_pc_world_has (W:(B,(B)beal_lm_iota)beal_pc_world)
              (beal_lm_raster (Lm:beal_lm) si S b g) z
            ==> (pr:beal_lm_value->bool)
                  (\i w. beal_lm_g_sc Lm S c i (z i w))`;
    `\j:C. beal_lm_g_line b
             (beal_lm_h_demand_height ((d:C->beal_lm_h_demand) j))
             (beal_lm_h_demand_score (d j) + k)`]
   BEAL_LM_H_LATTICE_RULE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g':real->real` THEN STRIP_TAC THEN
    X_GEN_TAC `z:beal_lm_value` THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_LM_RASTER_MONO];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "gu") (LABEL_TAC "gv")))) THEN
    X_GEN_TAC `z:beal_lm_value` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
        (z:beal_lm_value)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_comb(concl th) && is_var(rand(concl th)) &&
       fst(dest_var(rand(concl th))) = "z" &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "beal_pc_world_has")) (concl th))) THEN
    ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_INF; BEAL_PC_WORLD_HAS_INF; BEAL_PROF_SHAPE_XGROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:beal_lm_value` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r (Lm:beal_lm) i))
        (w0:beal_lm_value)` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
       [`p:num`; `Lm:beal_lm`; `S:beal_shape`; `c:B`; `z:beal_lm_value`;
        `w0:beal_lm_value`] BEAL_LM_H_LOCALIZE_VAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
        (K ALL_TAC))))) THEN
    ASM_SIMP_TAC[BEAL_LM_H_LOCALIZE_VAL; ETA_AX];
    ASM_SMT_TAC[BEAL_LM_G_RADIAL_LINE];
    MAP_EVERY X_GEN_TAC [`r:real`; `j':real->real`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:beal_lm_value` THEN
    DISCH_TAC THEN USE_THEN "test" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`r:real`; `k:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[beal_lm_h_ready; beal_lm_h_demand_eligible] THEN
    X_GEN_TAC `i:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_LINE] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
    EXISTS_TAC `beal_lm_raster (Lm:beal_lm) si S b j'` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_LM_RASTER_MONO THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE] THEN
    X_GEN_TAC `x':real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:C` o check (fun th ->
       is_forall(concl th) &&
       type_of(fst(dest_forall(concl th))) = `:C` &&
       can (find_term (fun t -> is_var t && fst(dest_var t) = "j'"))
           (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[BEAL_LM_G_LINE; BEAL_LM_G_BEND] THEN
      SUBGOAL_THEN
       `beal_lm_h_demand_height ((d:C->beal_lm_h_demand) i) - f r <=
        beal_lm_h_demand_score (d i) / r`
      MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

type_invention_error := false;;
