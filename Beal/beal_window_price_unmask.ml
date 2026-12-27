(* ========================================================================= *)
(* Growing a mask while adding independent noise. The cost of reading a      *)
(* mask on the larger sector sj' at the signal plus a fresh noise            *)
(* coordinate living on the new part st of the sector is the cost of         *)
(* reading the mask on sj at the signal, plus the price                      *)
(* mass(st) * t * log(card G) of the noise.                                  *)
(*                                                                           *)
(*   BEAL_WP_FRESH                 adding the independent noise coordinate   *)
(*   BEAL_WP_GROW_MASK             growing the mask from sj to sj'           *)
(* The file has no definition.                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - L:beal_series is any series (not a scaled model), with beal_pc_series   *)
(*   L. The environment is A:beal_env with FINITE nonempty carrier, the      *)
(*   group is G:(idx)group with FINITE (group_carrier G) /\ abelian_group G; *)
(*   all families are constant: a reading is beal_pc_read L (\i. A) R, a     *)
(*   probe is beal_pc_probe L si (\i. G) P.                                  *)
(* - Sectors are si, sj, sj', st.                                            *)
(* - The environment of the noise is                                         *)
(*   beal_cone_env_atom st (group_carrier G); the product environment is     *)
(*   beal_cone_env_prod A B on ixprod of the carriers; the left of a         *)
(*   reading R is beal_pc_read_left L (\i. A) (\i. B) R; the noisy signal is *)
(*   \i z. group_mul G (f (ixfst z)) (ixsnd z); the signal f:idx->idx maps   *)
(*   the carrier of A into the carrier of G, with                            *)
(*   beal_cone_env_typed A si f.                                             *)
(* - Costs, defects and their sums are sequences; the equations between      *)
(*   them are beal_asym_eq (FST L); a constant is added pointwise.           *)
(*   log(card G) is lib_rlog (&(CARD (group_carrier G))), the term of the    *)
(*   length laws of the probe calculus (the carrier is finite and nonempty,  *)
(*   so it is the logarithm of a positive integer).                          *)
(* - The mask on sj is beal_pc_probe_mask L si (\i. G) sj (vec 0)            *)
(*   (beal_cone_up t); that sj' is bisected into sj and st is                *)
(*   beal_cone_sector_bisect sj' sj st                                       *)
(*   (Beal/beal_probe_calculus_partition.ml).                                *)
(* - In BEAL_WP_FRESH the hypothesis that P is trivial on st is an equation  *)
(*   between probes (both sides are normalized probes); the hypothesis on    *)
(*   the defect of Q over P is beal_asym_eq.                                 *)
(* Inputs: Beal/beal_probe_calculus_partition.ml (bisect and its laws),      *)
(* Beal/beal_probe_calculus_reading_laws.ml (the public laws; through it the *)
(* definitions, beal_cone_env_atom, beal_cone_env_prod).                     *)
(* Proofs (from the public laws of the probe calculus only). BEAL_WP_FRESH:  *)
(* the equation BEAL_WP_UNMASK_FRESH_EQ by BEAL_PC_READ_EXT with             *)
(* BEAL_PC_WORLD_SEES_COMAP, _SEES_READ, _HAS_RES, _HAS_ADD, _HAS_SUB (and   *)
(* _HAS_TAP, _ASSIGNS_ATOM, _ASSIGNS_PROD in BEAL_WP_UNMASK_ASSIGNS); then   *)
(* BEAL_PC_READ_COST_LEFT, _LEFT_SUP, BEAL_PC_PROBE_READ_UB with             *)
(* BEAL_PC_READ_UB_SUP_LEFT, _UB_COST for one inequality and                 *)
(* BEAL_PC_PROBE_COST_READ_ID, BEAL_PC_READ_COST_DECOUPLE_P,                 *)
(* BEAL_PC_PROBE_READ_MONO, BEAL_PC_READ_LE_IFF for the other.               *)
(* BEAL_WP_GROW_MASK: BEAL_PC_PROBE_RES_RES, _RES_MASK, _RES_TAP,            *)
(* _FOCUS_LE_IFF, _TAP_LE_MASK, _CAP_FOCUS, _LEN_TAP, _DEFECT_OF_GE,         *)
(* _RES_MASK_APART, _TAP_MONO, the mass of a bisected sector                 *)
(* (BEAL_CONE_SECTOR_SPLIT_MASS), then BEAL_WP_FRESH.                        *)
(* Lemmas: BEAL_WP_UNMASK_SETUP, _VALS, _ASSIGNS (typing of the product      *)
(* environment and of the noisy signal), _HAS_MUL (a probe that has one of   *)
(* two values has their product iff it has the other),                       *)
(* BEAL_WP_UNMASK_FRESH_EQ (the reading of the old probe is invariant under  *)
(* the noise), _UB_COST (the cost of a reading joined with the reading of a  *)
(* probe grows at most by the defect of the probes), _LEN_MASK (the length   *)
(* of a mask over the zero tap), and the tactic BEAL_WP_UNMASK_ASYM_TAC.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of this file (names BEAL_WP_UNMASK_...): the typing facts of the   *)
(* product environment A x atom st G and of the noisy signal, and the        *)
(* linear arithmetic of asymptotic values from the asymptotic relations      *)
(* among the assumptions.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_UNMASK_ASYM_TAC : tactic =
  ASSUM_LIST(fun asl ->
    BEAL_ASYM_LINARITH_TAC
     (filter (fun th ->
        let h = fst(strip_comb(concl th)) in
        is_const h &&
        (let n = fst(dest_const h) in
         n = "beal_asym_le" || n = "beal_asym_eq")) asl));;

let BEAL_WP_UNMASK_SETUP = prove
 (`!(A:beal_env) (G:(idx)group) si st f.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (group_carrier G) /\ abelian_group G /\
        (!x. x IN beal_cone_env_carrier A ==> f x IN group_carrier G) /\
        beal_cone_env_typed A si f /\
        beal_cone_sector_le st si
        ==> beal_pc_envs (\i:I. A) /\
            beal_pc_envs (\i:I. beal_cone_env_atom st (group_carrier G)) /\
            beal_pc_envs
              (\i:I. beal_cone_env_prod A
                       (beal_cone_env_atom st (group_carrier G))) /\
            beal_pc_groups (\i:I. G) /\
            (!z. z IN beal_cone_env_carrier
                        (beal_cone_env_prod A
                           (beal_cone_env_atom st (group_carrier G)))
                 ==> ixfst z IN beal_cone_env_carrier A /\
                     ixsnd z IN group_carrier G /\
                     f (ixfst z) IN group_carrier G /\
                     group_mul G (f (ixfst z)) (ixsnd z) IN group_carrier G) /\
            beal_cone_env_typed
              (beal_cone_env_prod A (beal_cone_env_atom st (group_carrier G)))
              si (\z. group_mul G (f (ixfst z)) (ixsnd z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. A) /\
    beal_pc_envs (\i:I. beal_cone_env_atom st (group_carrier (G:(idx)group)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs; BEAL_CONE_ENV_ATOM;
                    GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD];
    ASM_REWRITE_TAC[beal_pc_groups];
    ASM_SMT_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_FST_SND;
      GROUP_MUL];
    ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
      BEAL_CONE_ENV_ATOM]]);;

let BEAL_WP_UNMASK_VALS = prove
 (`!(A:beal_env) (G:(idx)group) st f (z:I->S->idx).
        (!x. x IN beal_cone_env_carrier A ==> f x IN group_carrier G) /\
        beal_pc_val
          (\i. beal_cone_env_carrier
                 (beal_cone_env_prod A
                    (beal_cone_env_atom st (group_carrier G)))) z
        ==> beal_pc_val
              (\i. ixprod (beal_cone_env_carrier A)
                     (beal_cone_env_carrier
                        (beal_cone_env_atom st (group_carrier G)))) z /\
            beal_pc_val (\i. beal_cone_env_carrier A) (\i w. ixfst (z i w)) /\
            beal_pc_val (\i. group_carrier G) (\i w. ixsnd (z i w)) /\
            beal_pc_val (\i. group_carrier G) (\i w. f (ixfst (z i w))) /\
            beal_pc_val (\i. group_carrier G)
              (\i w. group_mul G (f (ixfst (z i w))) (ixsnd (z i w)))`,
  ASM_SMT_TAC[beal_pc_val; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
    TR_BASIC_IXPROD_FST_SND; GROUP_MUL]);;

let BEAL_WP_UNMASK_ASSIGNS = prove
 (`!(L:beal_series) W A (G:(idx)group) st z.
        beal_pc_series L /\ beal_pc_world L W /\
        FINITE (group_carrier G) /\ abelian_group G /\
        beal_pc_val
          (\i. beal_cone_env_carrier
                 (beal_cone_env_prod A
                    (beal_cone_env_atom st (group_carrier G)))) z /\
        beal_pc_world_assigns L W
          (\i. beal_cone_env_prod A
                 (beal_cone_env_atom st (group_carrier G))) z
        ==> beal_pc_world_assigns L W (\i. A) (\i w. ixfst (z i w)) /\
            beal_pc_world_assigns L W
              (\i. beal_cone_env_atom st (group_carrier G))
              (\i w. ixsnd (z i w)) /\
            beal_pc_world_typed L W st (\i w. ixsnd (z i w)) /\
            beal_pc_world_has W (beal_pc_probe_tap L st (\i. G) (vec 0))
              (\i w. ixsnd (z i w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_val (\i:I. ixprod (beal_cone_env_carrier A)
                     (beal_cone_env_carrier
                        (beal_cone_env_atom st (group_carrier (G:(idx)group)))))
                (z:beal_val) /\
    beal_pc_val (\i:I. group_carrier (G:(idx)group))
                (\i w. ixsnd ((z:beal_val) i w))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val; BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_ASSIGNS_PROD; BEAL_PC_WORLD_ASSIGNS_ATOM;
    BEAL_PC_WORLD_HAS_TAP; beal_pc_groups]);;

(* A probe that has one of two values has their product iff it has the other *)
let BEAL_WP_UNMASK_HAS_MUL = prove
 (`!(L:beal_series) W (G:(idx)group) si P x y.
        beal_pc_series L /\ abelian_group G /\
        beal_pc_probe L si (\i. G) P /\
        beal_pc_val (\i. group_carrier G) x /\
        beal_pc_val (\i. group_carrier G) y
        ==> (beal_pc_world_has W P x
             ==> (beal_pc_world_has W P (\i w. group_mul G (x i w) (y i w)) <=>
                  beal_pc_world_has W P y)) /\
            (beal_pc_world_has W P y
             ==> (beal_pc_world_has W P (\i w. group_mul G (x i w) (y i w)) <=>
                  beal_pc_world_has W P x))`,
  REWRITE_TAC[beal_pc_val; abelian_group] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. (G:(idx)group)`; `P:beal_probe`;
    `\(i:I) (w:beal_pc_samples). group_mul (G:(idx)group) (x i w) (y i w)`;
    t] BEAL_PC_WORLD_HAS_SUB)) [`y:beal_val`; `x:beal_val`] THEN
  MP_TAC(ISPECL [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
    `\i:I. (G:(idx)group)`; `P:beal_probe`; `x:beal_val`; `y:beal_val`]
    BEAL_PC_WORLD_HAS_ADD) THEN
  ASM_REWRITE_TAC[beal_pc_val_add; beal_pc_val_sub] THEN
  SUBGOAL_THEN
   `!(i:I) (w:beal_pc_samples).
        group_mul G (group_mul (G:(idx)group) (x i w) (y i w))
                    (group_inv G (y i w)) = (x:beal_val) i w /\
        group_mul G (group_mul G (x i w) (y i w)) (group_inv G (x i w)) =
        (y:beal_val) i w`
   (fun th -> REWRITE_TAC[th; ETA_AX]) THENL
   [ASM_MESON_TAC[GROUP_RULE
     `!G (a:idx) b. a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G (group_mul G a b) (group_inv G b) = a`];
    CONV_TAC TAUT]);;

(* The reading of the old probe is invariant under the noise *)
let BEAL_WP_UNMASK_FRESH_EQ = prove
 (`!(L:beal_series) A (G:(idx)group) si st f P.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (group_carrier G) /\ abelian_group G /\
        (!x. x IN beal_cone_env_carrier A ==> f x IN group_carrier G) /\
        beal_cone_env_typed A si f /\
        beal_cone_sector_le st si /\
        beal_pc_probe L si (\i. G) P /\
        beal_pc_probe_res L si (\i. G) P st =
        beal_pc_probe_tap L st (\i. G) (vec 0)
        ==> beal_pc_read_left L (\i. A)
              (\i. beal_cone_env_atom st (group_carrier G))
              (beal_pc_probe_read L si (\i. G) (\i. A) P (\i. f)) =
            beal_pc_probe_read L si (\i. G)
              (\i. beal_cone_env_prod A
                     (beal_cone_env_atom st (group_carrier G)))
              P (\i z. group_mul G (f (ixfst z)) (ixsnd z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_UNMASK_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN MAP_EVERY EXISTS_TAC [`L:beal_series`;
    `\i:I. beal_cone_env_prod A (beal_cone_env_atom st (group_carrier
    (G:(idx)group)))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT; BEAL_PC_PROBE_READ] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A:beal_env`; `G:(idx)group`; `st:beal_sector`;
                 `f:idx->idx`; `z:beal_val`] BEAL_WP_UNMASK_VALS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has W (P:beal_probe)
      (\(i:I) (w:beal_pc_samples). ixsnd ((z:beal_val) i w))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_RES; BEAL_WP_UNMASK_ASSIGNS];
    ASM_SIMP_TAC[beal_pc_read_left; BEAL_PC_WORLD_SEES_COMAP;
      BEAL_PC_WORLD_SEES_READ; BEAL_PC_PROBE_READ; BEAL_CONE_ENV_LOCAL_FST;
      EVENTUALLY_TRUE; BEAL_WP_UNMASK_HAS_MUL; BEAL_WP_UNMASK_ASSIGNS]]);;

(* The cost of a reading joined with the reading of a probe grows at most by *)
(* the defect when the probe P is replaced by Q                              *)
let BEAL_WP_UNMASK_UB_COST = prove
 (`!P (L:beal_series) si Y A Q f tt.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_probe L si Y P /\ beal_pc_probe L si Y Q /\
        (!i c. c IN beal_cone_env_carrier (A i)
               ==> f i c IN group_carrier (Y i)) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) (FST L) /\
        beal_pc_read L A tt
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L A
                 (beal_pc_read_sup tt (beal_pc_probe_read L si Y A Q f)))
              (\i. beal_pc_read_cost L A
                     (beal_pc_read_sup tt (beal_pc_probe_read L si Y A P f)) i +
                   beal_pc_probe_defect L si Y Q P i)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_READ_UB_COST THEN
  ASM_SIMP_TAC[ETA_AX; BEAL_PC_READ_SUP; BEAL_PC_PROBE_READ;
               BEAL_PC_READ_UB_SUP_LEFT; BEAL_PC_PROBE_READ_UB]);;

(* Adding the independent noise coordinate. The reading of the larger probe  *)
(* Q at the noisy signal costs the reading of P at the signal plus the       *)
(* defect of Q over P, when P is trivial on the sector st of the noise and   *)
(* the whole defect of Q over P sits on st.                                  *)
let BEAL_WP_FRESH = prove
 (`!(L:beal_series) A (G:(idx)group) si st R f P Q.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (group_carrier G) /\ abelian_group G /\
        beal_pc_read L (\i. A) R /\
        (!x. x IN beal_cone_env_carrier A ==> f x IN group_carrier G) /\
        beal_cone_env_typed A si f /\
        beal_cone_sector_le st si /\
        beal_pc_probe L si (\i. G) P /\
        beal_pc_probe L si (\i. G) Q /\
        beal_pc_probe_le P Q /\
        beal_pc_probe_res L si (\i. G) P st =
        beal_pc_probe_tap L st (\i. G) (vec 0) /\
        beal_asym_eq (FST L)
          (beal_pc_probe_defect L si (\i. G) Q P)
          (beal_pc_probe_defect L st (\i. G)
             (beal_pc_probe_res L si (\i. G) Q st)
             (beal_pc_probe_tap L st (\i. G) (vec 0)))
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_cone_env_prod A
                        (beal_cone_env_atom st (group_carrier G)))
                 (beal_pc_read_sup
                    (beal_pc_read_left L (\i. A)
                       (\i. beal_cone_env_atom st (group_carrier G)) R)
                    (beal_pc_probe_read L si (\i. G)
                       (\i. beal_cone_env_prod A
                              (beal_cone_env_atom st (group_carrier G)))
                       Q (\i z. group_mul G (f (ixfst z)) (ixsnd z)))))
              (\i. beal_pc_read_cost L (\i. A)
                     (beal_pc_read_sup R
                        (beal_pc_probe_read L si (\i. G) (\i. A) P
                                            (\i. f))) i +
                   beal_pc_probe_defect L si (\i. G) Q P i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_UNMASK_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_UNMASK_FRESH_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the cost of the left of the old reading *)
  MP_TAC(ISPECL [`L:beal_series`; `\i:I. (A:beal_env)`;
     `\i:I. beal_cone_env_atom st (group_carrier (G:(idx)group))`;
     `beal_pc_read_sup R
         (beal_pc_probe_read (L:beal_series) si (\i:I. (G:(idx)group))
            (\i:I. (A:beal_env)) P (\i:I. (f:idx->idx)))`]
     BEAL_PC_READ_COST_LEFT) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT_SUP; BEAL_PC_READ_SUP; BEAL_PC_PROBE_READ] THEN
  DISCH_TAC THEN
  (* the defect bound *)
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPEC `P:beal_probe` BEAL_WP_UNMASK_UB_COST) o lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LEFT; EVENTUALLY_TRUE] THEN DISCH_TAC THEN
  (* the restricted probe and its identity reading *)
  MP_TAC(ISPECL [`L:beal_series`; `st:beal_sector`; `\i:I. (G:(idx)group)`;
     `beal_pc_probe_res (L:beal_series) si (\i:I. (G:(idx)group)) Q st`]
     BEAL_PC_PROBE_COST_READ_ID) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_RES] THEN DISCH_TAC THEN
  (* the decoupling *)
  MP_TAC(ISPECL [`L:beal_series`; `\i:I. (A:beal_env)`;
     `\i:I. beal_cone_env_atom st (group_carrier (G:(idx)group))`;
     `beal_pc_read_sup R
         (beal_pc_probe_read (L:beal_series) si (\i:I. (G:(idx)group))
            (\i:I. (A:beal_env)) P (\i:I. (f:idx->idx)))`;
     `beal_pc_probe_read (L:beal_series) st (\i:I. (G:(idx)group))
          (\i:I. beal_cone_env_atom st (group_carrier G))
          (beal_pc_probe_res L si (\i:I. G) Q st) (\(i:I) (x:idx). x)`;
     `beal_pc_read_sup
        (beal_pc_read_left (L:beal_series) (\i:I. A)
          (\i:I. beal_cone_env_atom st (group_carrier (G:(idx)group))) R)
        (beal_pc_probe_read (L:beal_series) si (\i:I. (G:(idx)group))
          (\i:I. beal_cone_env_prod A
            (beal_cone_env_atom st (group_carrier (G:(idx)group))))
          Q (\i z. group_mul G (f (ixfst z)) (ixsnd z)))`;
     `beal_pc_probe_read (L:beal_series) si (\i:I. (G:(idx)group))
            (\i:I. (A:beal_env)) Q (\i:I. (f:idx->idx))`]
     BEAL_PC_READ_COST_DECOUPLE_P) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_LEFT; BEAL_PC_PROBE_READ;
    BEAL_PC_PROBE_RES; BEAL_CONE_ENV_ATOM; BEAL_PC_READ_LEFT_SUP;
    BEAL_PC_READ_SUP_MONO; BEAL_PC_READ_LE_REFL; BEAL_PC_PROBE_READ_MONO;
    EVENTUALLY_TRUE] THEN
  ANTS_TAC THENL
   [(* the new probe, if available also on x, recovers its restriction *)
    REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
    MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) MP_TAC) THEN
    MP_TAC(ISPECL [`L:beal_series`;
       `\i:I. beal_cone_env_prod A
              (beal_cone_env_atom st (group_carrier (G:(idx)group)))`;
       `beal_pc_read_left (L:beal_series) (\i:I. A)
            (\i:I. beal_cone_env_atom st (group_carrier (G:(idx)group))) R`;
       `W:beal_pc_world`; `z:beal_val`] BEAL_PC_READ_NORMAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_PC_READ_LEFT; GSYM beal_pc_world_sees];
      REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`A:beal_env`; `G:(idx)group`; `st:beal_sector`;
                   `f:idx->idx`; `z:beal_val`] BEAL_WP_UNMASK_VALS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[beal_pc_read_left; beal_pc_read_right;
      BEAL_PC_WORLD_SEES_COMAP; BEAL_PC_WORLD_SEES_READ; BEAL_PC_PROBE_READ;
      BEAL_PC_PROBE_RES; BEAL_PC_WORLD_HAS_RES; BEAL_CONE_ENV_LOCAL_FST;
      BEAL_CONE_ENV_LOCAL_SND; BEAL_CONE_ENV_ATOM; BEAL_CONE_ENV_TYPED_ATOM;
      EVENTUALLY_TRUE; BEAL_WP_UNMASK_HAS_MUL; BEAL_WP_UNMASK_ASSIGNS];
    DISCH_TAC THEN BEAL_WP_UNMASK_ASYM_TAC]);;

(* The length of a mask over the zero tap *)
let BEAL_WP_UNMASK_LEN_MASK = prove
 (`!(L:beal_series) si sj X b.
        beal_pc_series L /\ beal_pc_groups X /\ beal_cone_sector_le sj si
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_len L si X
                 (beal_pc_probe_mask L si X sj (vec 0) b))
              (\i. beal_cone_sector_dot sj b *
                   lib_rlog(&(CARD(group_carrier (X i)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `sj:beal_sector`;
    `X:I->(idx)group`; `beal_pc_probe_tap (L:beal_series) sj X b`;
    `(vec 0):real^2`] BEAL_PC_PROBE_CAP_FOCUS) THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`;
    `beal_pc_probe_mask (L:beal_series) si X sj (vec 0) b`]
    BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(ISPECL [`L:beal_series`; `sj:beal_sector`; `X:I->(idx)group`;
    `beal_pc_probe_tap (L:beal_series) sj X b`] BEAL_PC_PROBE_CAP_ZERO) THEN
  MP_TAC(ISPECL [`L:beal_series`; `sj:beal_sector`; `X:I->(idx)group`;
    `b:real^2`] BEAL_PC_PROBE_LEN_TAP) THEN
  ASM_SIMP_TAC[GSYM beal_pc_probe_mask; BEAL_PC_PROBE_TAP] THEN
  REPEAT DISCH_TAC THEN BEAL_WP_UNMASK_ASYM_TAC);;

(* Growing the mask from sj to sj' while adding independent noise *)
let BEAL_WP_GROW_MASK = prove
 (`!(L:beal_series) A (G:(idx)group) si sj sj' st R f t.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (group_carrier G) /\ abelian_group G /\
        beal_pc_read L (\i. A) R /\
        (!x. x IN beal_cone_env_carrier A ==> f x IN group_carrier G) /\
        beal_cone_env_typed A si f /\
        beal_cone_sector_bisect sj' sj st /\
        beal_cone_sector_le sj' si /\
        &0 <= t
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_cone_env_prod A
                        (beal_cone_env_atom st (group_carrier G)))
                 (beal_pc_read_sup
                    (beal_pc_read_left L (\i. A)
                       (\i. beal_cone_env_atom st (group_carrier G)) R)
                    (beal_pc_probe_read L si (\i. G)
                       (\i. beal_cone_env_prod A
                              (beal_cone_env_atom st (group_carrier G)))
                       (beal_pc_probe_mask L si (\i. G) sj' (vec 0)
                                           (beal_cone_up t))
                       (\i z. group_mul G (f (ixfst z)) (ixsnd z)))))
              (\i. beal_pc_read_cost L (\i. A)
                     (beal_pc_read_sup R
                        (beal_pc_probe_read L si (\i. G) (\i. A)
                           (beal_pc_probe_mask L si (\i. G) sj (vec 0)
                                               (beal_cone_up t))
                           (\i. f))) i +
                   beal_cone_sector_mass st * t *
                   lib_rlog (&(CARD (group_carrier G))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (\i:I. (G:(idx)group))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_groups]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_sector_le sj sj' /\ beal_cone_sector_le st sj' /\
    beal_cone_sector_apart sj st /\
    beal_cone_sector_mass sj' =
    beal_cone_sector_mass sj + beal_cone_sector_mass st`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_BISECT_RIGHT_LE; BEAL_CONE_SECTOR_BISECT_APART;
     beal_cone_sector_bisect; BEAL_CONE_SECTOR_SPLIT_MASS];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_cone_sector_le sj si /\ beal_cone_sector_le st si`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_LE_TRANS]; ALL_TAC] THEN
  (* the large mask is the tap at up t on the subsectors of sj' *)
  SUBGOAL_THEN
   `!su. beal_cone_sector_le su sj'
         ==> beal_pc_probe_res (L:beal_series) si (\i:I. (G:(idx)group))
               (beal_pc_probe_mask L si (\i:I. G) sj' (vec 0) (beal_cone_up t))
               su =
             beal_pc_probe_tap L su (\i:I. G) (beal_cone_up t)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM BEAL_PC_PROBE_RES_RES; BEAL_PC_PROBE_MASK] THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_RES_MASK; BEAL_PC_PROBE_RES_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_le
      (beal_pc_probe_mask (L:beal_series) si (\i:I. (G:(idx)group)) sj
          (vec 0) (beal_cone_up t))
      (beal_pc_probe_mask L si (\i:I. G) sj' (vec 0) (beal_cone_up t))`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_FOCUS_LE_IFF; beal_pc_probe_mask;
     BEAL_PC_PROBE_LE_REFL; BEAL_PC_PROBE_TAP_LE_MASK; BEAL_CONE_TEMP_ZERO;
     BEAL_CONE_TEMP_UP; BEAL_PC_PROBE_MASK; BEAL_PC_PROBE_TAP];
    ALL_TAC] THEN
  (* the lengths of the masks and of the taps, the two defects *)
  MAP_EVERY (fun s -> MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; s;
      `\i:I. (G:(idx)group)`; `beal_cone_up t`] BEAL_WP_UNMASK_LEN_MASK))
    [`sj:beal_sector`; `sj':beal_sector`] THEN
  MAP_EVERY (fun a -> MP_TAC(ISPECL [`L:beal_series`; `st:beal_sector`;
      `\i:I. (G:(idx)group)`; a] BEAL_PC_PROBE_LEN_TAP))
    [`beal_cone_up t`; `(vec 0):real^2`] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`L:beal_series`; `si:beal_sector`;
    `\i:I. (G:(idx)group)`] o MATCH_MP BEAL_PC_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL [`L:beal_series`; `st:beal_sector`; `\i:I. (G:(idx)group)`;
      `beal_pc_probe_tap (L:beal_series) st (\i:I. (G:(idx)group))
          (beal_cone_up t)`;
      `beal_pc_probe_tap (L:beal_series) st (\i:I. (G:(idx)group))
          (vec 0)`] BEAL_PC_PROBE_DEFECT_OF_GE) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_ZERO; BEAL_CONE_TEMP_UP;
    BEAL_CONE_SECTOR_DOT_UP; BEAL_CONE_SECTOR_DOT_ZERO] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(INST
    [`beal_pc_probe_mask (L:beal_series) si (\i:I. (G:(idx)group)) sj
        (vec 0) (beal_cone_up t)`,`P:beal_probe`;
     `beal_pc_probe_mask (L:beal_series) si (\i:I. (G:(idx)group)) sj'
        (vec 0) (beal_cone_up t)`,`Q:beal_probe`] (SPEC_ALL BEAL_WP_FRESH)) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_MASK; BEAL_PC_PROBE_RES_MASK_APART] THEN
  ANTS_TAC THENL
   [BEAL_WP_UNMASK_ASYM_TAC; DISCH_TAC THEN BEAL_WP_UNMASK_ASYM_TAC]);;

type_invention_error := false;;
