(* ========================================================================= *)
(* A probe between two taps that is free on the kernel of a family of        *)
(* additive maps descends along it, and the pullback along eventually        *)
(* surjective maps preserves the defect and reflects the order and the       *)
(* equality of probes above the floor tap.                                   *)
(*                                                                           *)
(* Theorems: BEAL_PC_PROBE_EXISTS_DESCEND, _DEFECT_PULL_OF_SURJECTIVE,       *)
(* _PULL_LE_IFF_OF_SURJECTIVE, _PULL_EQ_IFF_OF_SURJECTIVE (laws of probes:   *)
(* the prefix is that of the probe calculus). No definition.                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - L:beal_series; the sector is si; X, Y:I->(idx)group are the two         *)
(*   families of finite abelian groups; P, F', G are normalized predicates   *)
(*   (P:beal_probe with beal_pc_probe L si X P); the family of additive      *)
(*   maps is f:I->idx->idx with !i. group_homomorphism (X i,Y i) (f i);      *)
(*   a, b:real^2.                                                            *)
(* - That P is above the tap at a is                                         *)
(*   beal_pc_probe_le (beal_pc_probe_tap L si X a) P; the pullback is        *)
(*   beal_pc_probe_pull L si X Y F' a f (F' on Y, the result on X); that a   *)
(*   world has a probe at a value is beal_pc_world_has W P x; the zero of    *)
(*   Y i is group_id (Y i); the points of the sector are                     *)
(*   r IN beal_cone_sector_set si.                                           *)
(* - Typing hypotheses: beal_pc_series L; beal_pc_probe for every probe      *)
(*   variable (it gives beal_pc_groups of its family); beal_pc_groups for    *)
(*   the family that no probe variable carries (Y in                         *)
(*   BEAL_PC_PROBE_EXISTS_DESCEND, X in the other three).                    *)
(* - In BEAL_PC_PROBE_EXISTS_DESCEND the hypothesis on the kernel            *)
(*   quantifies over all worlds W and values x: its premise                  *)
(*   beal_pc_world_has W (beal_pc_probe_tap L si X a) x is a normalized      *)
(*   probe, so it holds only at worlds of the series and typed values. The   *)
(*   probe that exists carries beal_pc_probe.                                *)
(* - Eventually surjective is relative to the carriers, in the form of       *)
(*   BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE.                                   *)
(* - The equation of defects is beal_asym_eq (FST L); the equations of       *)
(*   probes are equalities (both sides are normalized: a pull by its         *)
(*   definition, F' and G by beal_pc_probe).                                 *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (the constants),          *)
(* Beal/beal_probe_calculus_reading_laws.ml (the laws). Only the public      *)
(* constants beal_pc_ occur.                                                 *)
(* The proofs use these laws of the probe calculus                           *)
(* (Beal/beal_probe_calculus_reading_laws_a.ml, _b.ml):                      *)
(* BEAL_PC_PROBE_EXISTS_PULL_INTERVAL, BEAL_PC_PROBE_TAP,                    *)
(* BEAL_PC_PROBE_TAP_MONO, BEAL_PC_PROBE_PULL_TAP, BEAL_PC_PROBE_PULL,       *)
(* BEAL_PC_PROBE_PULL_SUP, BEAL_PC_PROBE_SUP, BEAL_PC_PROBE_LE_SUP_RIGHT,    *)
(* BEAL_PC_PROBE_LE_TRANS, BEAL_PC_PROBE_LE_REFL, BEAL_PC_PROBE_LE_ANTISYM,  *)
(* BEAL_PC_PROBE_NORMAL, BEAL_PC_PROBE_GROUPS,                               *)
(* BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE, BEAL_PC_PROBE_DEFECT_EQ_ZERO;       *)
(* BEAL_PC_WORLD_HAS_PULL, BEAL_PC_WORLD_HAS_TAP, BEAL_PC_WORLD_HAS_SUB,     *)
(* BEAL_PC_WORLD_HAS_ADD, BEAL_PC_WORLD_TYPED_MAP, BEAL_PC_WORLD_AT_MAP;     *)
(* BEAL_ASYM_LINARITH_TAC.                                                   *)
(* Arithmetic priority: real (as the probe interface; the file has no        *)
(* natural number variable).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* If P is between the floor tap and the ceiling tap, and reading it is      *)
(* free on assignments in the kernel of f, it descends along f               *)
let BEAL_PC_PROBE_EXISTS_DESCEND = prove
 (`!(L:beal_series) si X Y P f a b.
        beal_pc_series L /\ beal_pc_groups Y /\
        beal_pc_probe L si X P /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si X a) P /\
        beal_pc_probe_le P (beal_pc_probe_tap L si X b) /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b) /\
        (!W x. beal_pc_world_has W (beal_pc_probe_tap L si X a) x /\
               (!i w. f i (x i w) = group_id (Y i))
               ==> beal_pc_world_has W P x)
        ==> ?F'. beal_pc_probe L si Y F' /\
                 beal_pc_probe_le (beal_pc_probe_tap L si Y a) F' /\
                 beal_pc_probe_le F' (beal_pc_probe_tap L si Y b) /\
                 beal_pc_probe_pull L si X Y F' a f = P`,
  let has_pull = REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_PULL
  and has_tap = REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_TAP
  and has_sub = REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_SUB
  and has_add = REWRITE_RULE[beal_pc_world_has] BEAL_PC_WORLD_HAS_ADD in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PC_PROBE_GROUPS) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `beal_pc_probe_tap (L:beal_series) si Y a`;
    `beal_pc_probe_tap (L:beal_series) si Y b`; `P:beal_probe`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PC_PROBE_EXISTS_PULL_INTERVAL) THEN
  ANTS_TAC THENL
   [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_TAP_MONO;
               BEAL_PC_PROBE_PULL_TAP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_world_has]) THEN
  REWRITE_TAC[beal_pc_probe_le] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  ASM_SIMP_TAC[has_pull; BEAL_PC_PROBE_TAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world (L:beal_series) W /\
    beal_pc_val (\i. group_carrier ((X:I->(idx)group) i)) (x:beal_val)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; BEAL_PC_PROBE_TAP];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = \(i:I) (y:idx). @x':idx. x' IN group_carrier (X i) /\ f i x' = y` THEN
  ABBREV_TAC
   `z:beal_val = \i w. (g:I->idx->idx) i (f i ((x:beal_val) i w))` THEN
  SUBGOAL_THEN
   `(!i w. (z:beal_val) i w IN group_carrier ((X:I->(idx)group) i)) /\
    (!i w. (f:I->idx->idx) i (z i w) = f i ((x:beal_val) i w))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `w:beal_pc_samples`] THEN
    MAP_EVERY EXPAND_TAC ["z"; "g"] THEN
    CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `(x:beal_val) i w` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_probe_tap (L:beal_series) si X b W (z:beal_val)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `Y:I->(idx)group`; `b:real^2`;
      `(\i w. (f:I->idx->idx) i ((x:beal_val) i w)):beal_val`] has_tap) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val; group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[beal_pc_val];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `X:I->(idx)group`; `b:real^2`; `z:beal_val`] has_tap) THEN
    ASM_SMT_TAC[beal_pc_val; BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_probe_tap (L:beal_series) si X a W (z:beal_val)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_probe_le];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i w. (x:beal_val) i w IN group_carrier ((X:I->(idx)group) i)) /\
    (!i x y. x IN group_carrier (X i) /\ y IN group_carrier (X i)
             ==> (f:I->idx->idx) i (group_div (X i) x y) =
                 group_div ((Y:I->(idx)group) i) (f i x) (f i y)) /\
    (!i x. x IN group_carrier (X i) ==> f i x IN group_carrier (Y i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV];
      RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:beal_probe) W (beal_pc_val_sub X (x:beal_val) z)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
        `X:I->(idx)group`; `beal_pc_probe_tap (L:beal_series) si X a`;
        `x:beal_val`; `z:beal_val`] has_sub) THEN
      ASM_SIMP_TAC[BEAL_PC_PROBE_TAP];
      ASM_SIMP_TAC[beal_pc_val_sub; GSYM group_div; GROUP_DIV_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:beal_probe) W (z:beal_val)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_probe_le];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `X:I->(idx)group`; `P:beal_probe`;
    `beal_pc_val_sub X (x:beal_val) z`; `z:beal_val`] has_add) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM] THEN
  ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID]);;

(* A surjective pull preserves the defect against a probe above the floor    *)
let BEAL_PC_PROBE_DEFECT_PULL_OF_SURJECTIVE = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) G /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_defect L si X
                 (beal_pc_probe_pull L si X Y F' a f)
                 (beal_pc_probe_pull L si X Y G a f))
              (beal_pc_probe_defect L si Y F' G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_probe_le (beal_pc_probe_tap (L:beal_series) si Y a)
                     (beal_pc_probe_sup F' G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC `G:beal_probe` THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_LE_SUP_RIGHT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `beal_pc_probe_sup (F':beal_probe) G`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `Y:I->(idx)group`; `G:beal_probe`;
    `f:I->idx->idx`; `a:real^2`] BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_PULL_SUP; beal_pc_probe_defect;
    beal_pc_probe_cap] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_LINARITH_TAC[th1; th2])));;

let BEAL_PC_PROBE_PULL_LE_IFF_OF_SURJECTIVE = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) G /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> (beal_pc_probe_le (beal_pc_probe_pull L si X Y F' a f)
                              (beal_pc_probe_pull L si X Y G a f) <=>
             beal_pc_probe_le F' G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pc_probe_pull (L:beal_series) si X Y F' a f`;
    `beal_pc_probe_pull (L:beal_series) si X Y G a f`]
   BEAL_PC_PROBE_DEFECT_EQ_ZERO) THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_DEFECT_EQ_ZERO; BEAL_PC_PROBE_PULL;
    BEAL_ASYM_EQ_CONG; BEAL_ASYM_EQ_REFL;
    BEAL_PC_PROBE_DEFECT_PULL_OF_SURJECTIVE]);;

let BEAL_PC_PROBE_PULL_EQ_IFF_OF_SURJECTIVE = prove
 (`!(L:beal_series) si X Y F' G f a.
        beal_pc_series L /\ beal_pc_groups X /\
        beal_pc_probe L si Y F' /\ beal_pc_probe L si Y G /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) F' /\
        beal_pc_probe_le (beal_pc_probe_tap L si Y a) G /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L)
        ==> (beal_pc_probe_pull L si X Y F' a f =
             beal_pc_probe_pull L si X Y G a f <=>
             F' = G)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM;
    BEAL_PC_PROBE_PULL_LE_IFF_OF_SURJECTIVE; BEAL_PC_PROBE_LE_REFL]);;

type_invention_error := false;;
