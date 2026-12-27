(* ========================================================================= *)
(* The cost of raising the height of a residue tap. If an auxiliary          *)
(* quotient of the signal is already read by a probe Q on the testing        *)
(* sector, the cost of raising a masked tap from a to b is reduced by the    *)
(* capacity of Q (BEAL_PC_PROBE_MASK_UPGRADE); for sector taps modulo M      *)
(* this gives the price of raising the depth from a to b with a coarser      *)
(* precision m | M supplied (BEAL_PC_READ_TAP_MOD_UPGRADE) and with nothing  *)
(* supplied (BEAL_PC_READ_TAP_MOD_GROW). The file lives in the directory of  *)
(* the probe calculus but is ABOVE its interface: only public constants      *)
(* beal_pc_...                                                               *)
(*                                                                           *)
(* Theorems: BEAL_PC_WORLD_HAS_FOCUS_PULL_OF, BEAL_PC_PROBE_MASK_UPGRADE,    *)
(* BEAL_PC_PROBE_CAP_MOD_O, BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE,              *)
(* BEAL_PC_READ_TAP_MOD_UPGRADE, BEAL_PC_READ_TAP_MOD_GROW.                  *)
(*                                                                           *)
(* Encoding (as the probe laws, Beal/beal_probe_calculus_reading_laws.ml,    *)
(* and Beal/beal_sector_tap_basic.ml).                                       *)
(* - The families of finite groups are X, Y:I->(idx)group with               *)
(*   beal_pc_groups (a probe on Y gives beal_pc_groups Y); a family of       *)
(*   homomorphisms is f with group_homomorphism (X i,Y i) (f i) at every i;  *)
(*   that f i is surjective is surjectivity onto the carrier of Y i from the *)
(*   carrier of X i (the form of BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE).      *)
(*   Sectors: si, sj; that sj is below si is beal_cone_sector_le sj si; r in *)
(*   sj is r IN beal_cone_sector_set sj. The sites p, a, b are real^2.       *)
(* - The mask is beal_pc_probe_mask L si X sj p a; the focus to si at p of a *)
(*   probe Q on sj is beal_pc_probe_focus L sj Y Q si p; the pull of a probe *)
(*   Q for Y along f is beal_pc_probe_pull L sj X Y Q a f; the reading of a  *)
(*   probe P for X over the sector si is beal_pc_probe_read L si X A P g.    *)
(* - BEAL_PC_PROBE_MASK_UPGRADE: the environments are A:I->beal_env with     *)
(*   beal_pc_envs A; g:I->idx->idx is typed at every i (the maps of a        *)
(*   reading).                                                               *)
(* - Asymptotic values: the capacity of P over a is the sequence             *)
(*   beal_pc_probe_cap L si X P a : I->real, a constant is \i. e, the        *)
(*   difference of two asymptotic values is pointwise; an equation between   *)
(*   asymptotic values (BEAL_PC_PROBE_CAP_MOD_O) is beal_asym_eq (FST L).    *)
(*   beal_pc_read_ub respects beal_asym_eq in its last argument              *)
(*   (BEAL_PC_READ_UB_CONGR).                                                *)
(* - The last three theorems: K is k:K ring with number_field k; the value   *)
(*   group of a residue probe modulo M is                                    *)
(*   \i. ring_additive_group (beal_stap_mod_ring k M), the residue modulo m  *)
(*   of g z is beal_stap_mod_map k m (g z); M is not zero: ~(M = 0); the     *)
(*   moduli M, m are natural numbers (typed :num explicitly: the file has    *)
(*   real priority); m | M is m divides M. There is ONE environment          *)
(*   A:beal_env with finite nonempty carrier, the readings are on \i. A;     *)
(*   g:idx->K is an integer of k on the carrier; its typing is               *)
(*   beal_cone_env_typed A (beal_cut_i c) g; the depths a, b are reals.      *)
(* - The degree of K over the rationals is                                   *)
(*   extension_degree (subfield_generated k {},k) I (the degree of k over    *)
(*   its prime field, as in BEAL_RESIDUE_MOD_O_CARD; it is                   *)
(*   CARD (complex_embeddings k) by COMPLEX_EMBEDDINGS_HAS_SIZE); the        *)
(*   logarithm of the natural number M is lib_rlog (&M) (as in the probe     *)
(*   laws; M is nonzero here, so it is log (&M)).                            *)
(* - BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE has the hypothesis ~(m = 0) (it also *)
(*   follows from ~(M = 0) and m divides M).                                 *)
(* - Typing hypotheses are written out.                                      *)
(* Inputs: Beal/beal_sector_tap_basic.ml and Beal/beal_cone_geometry.ml      *)
(* (BEAL_CONE_SECTOR_DOT_UP in the proof of BEAL_PC_PROBE_CAP_MOD_O).        *)
(* Proofs. BEAL_PC_WORLD_HAS_FOCUS_PULL_OF from BEAL_PC_WORLD_HAS_SUP,       *)
(* _HAS_PULL, BEAL_PC_PROBE_FOCUS_LE_IFF, _TAP_LE_PULL, _RES_SUP, _RES_MASK, *)
(* _RES_PULL, _RES_FOCUS; BEAL_PC_PROBE_CAP_MOD_O from                       *)
(* BEAL_PC_PROBE_LEN_TAP, the cardinal of the residue ring                   *)
(* (BEAL_STAP_MOD_RING_CARD, BEAL_RESIDUE_MOD_O_CARD) and                    *)
(* BEAL_CONE_SECTOR_DOT_UP; BEAL_PC_READ_TAP_MOD_UPGRADE and _TAP_MOD_GROW   *)
(* from BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE, BEAL_PC_PROBE_CAP_MOD_O,         *)
(* BEAL_PC_PROBE_TAP_MONO and BEAL_PC_READ_UB_CONGR;                         *)
(* BEAL_PC_PROBE_MASK_UPGRADE from BEAL_PC_PROBE_PULL_MONO, _PULL_RAISE,     *)
(* _PULL_TAP, _READ_UB, _DEFECT_FOCUS, _DEFECT_OF_GE,                        *)
(* _CAP_PULL_OF_SURJECTIVE, BEAL_PC_READ_UB_MONO, BEAL_PC_WORLD_SEES_READ    *)
(* and BEAL_PC_WORLD_HAS_FOCUS_PULL_OF; BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE   *)
(* from BEAL_PC_PROBE_MASK_UPGRADE and BEAL_PC_PROBE_CAP_MOD_O.              *)
(* Lemmas: BEAL_PC_RESIDUE_BOUND_DIVIDES,                                    *)
(* BEAL_PC_RESIDUE_BOUND_LIFT (for m | M, on the codes of the residue        *)
(* rings: an additive surjection lf with                                     *)
(* lf (beal_stap_mod_map k M z) = beal_stap_mod_map k m z; it is chosen by   *)
(* @ on the integers of k, so no basis is needed).                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pulling with a sector-local floor.                                        *)
(* ------------------------------------------------------------------------- *)

(* Pulling with a sector-local floor, sufficiency (when the corresponding    *)
(* exterior floor is supplied everywhere). Q is a probe on sj for Y; the     *)
(* value x is typed by the first supply.                                     *)
let BEAL_PC_WORLD_HAS_FOCUS_PULL_OF = prove
 (`!(L:beal_series) W si sj X Y Q f p a x.
        beal_pc_series L /\ beal_pc_groups X /\ beal_pc_probe L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        beal_cone_sector_le sj si /\
        beal_pc_world_has W (beal_pc_probe_tap L si X p) x /\
        beal_pc_world_has W (beal_pc_probe_mask L si X sj p a) x /\
        beal_pc_world_has W (beal_pc_probe_focus L sj Y Q si p)
                          (\i w. f i (x i w))
        ==> beal_pc_world_has W
              (beal_pc_probe_focus L sj X
                 (beal_pc_probe_pull L sj X Y Q a f) si p) x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `QF = beal_pc_probe_focus (L:beal_series) sj Y Q si p` THEN
  ABBREV_TAC
   `R1 = beal_pc_probe_sup
           (beal_pc_probe_mask (L:beal_series) si X sj p a)
           (beal_pc_probe_pull L si X Y QF p f)` THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN EXISTS_TAC `R1:beal_probe` THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_PULL;
    BEAL_PC_PROBE_FOCUS_LE_IFF; BEAL_PC_PROBE_RES_SUP; BEAL_PC_PROBE_RES_MASK;
      BEAL_PC_PROBE_RES_PULL;
    BEAL_PC_PROBE_RES_FOCUS; BEAL_PC_PROBE_LE_IFF; BEAL_PC_PROBE_MASK;
      BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_FOCUS]);;

(* ------------------------------------------------------------------------- *)
(* Upgrade of an ambient-sector floor to a ceiling.                          *)
(* ------------------------------------------------------------------------- *)

(* If an auxiliary quotient of the signal is already read by a probe Q in    *)
(* the interval, then the cost is reduced by the capacity of Q. Q is a       *)
(* probe on sj for Y; g i maps the carrier of A i to X i.                    *)
let BEAL_PC_PROBE_MASK_UPGRADE = prove
 (`!(L:beal_series) (A:I->beal_env) si sj X Y Q f g a b.
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_groups X /\
        beal_pc_probe L sj Y Q /\
        (!i. group_homomorphism (X i,Y i) (f i)) /\
        (!i z. z IN beal_cone_env_carrier (A i)
               ==> g i z IN group_carrier (X i)) /\
        beal_cone_sector_le sj si /\
        eventually (\i. beal_cone_env_typed (A i) si (g i)) (FST L) /\
        (!r. r IN beal_cone_sector_set sj
             ==> beal_cone_temp r a <= beal_cone_temp r b) /\
        eventually
         (\i. !y. y IN group_carrier (Y i)
                  ==> ?x. x IN group_carrier (X i) /\ f i x = y) (FST L) /\
        beal_pc_probe_le (beal_pc_probe_tap L sj Y a) Q /\
        beal_pc_probe_le Q (beal_pc_probe_tap L sj Y b)
        ==> beal_pc_read_ub L A
              (beal_pc_probe_read L si X A
                 (beal_pc_probe_mask L si X sj (vec 0) b) g)
              (beal_pc_read_sup
                 (beal_pc_probe_read L si X A
                    (beal_pc_probe_mask L si X sj (vec 0) a) g)
                 (beal_pc_probe_read L si Y A
                    (beal_pc_probe_focus L sj Y Q si (vec 0))
                    (\i z. f i (g i z))))
              (\i. beal_pc_probe_cap L sj X
                     (beal_pc_probe_tap L sj X b) a i -
                   beal_pc_probe_cap L sj Y Q a i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_groups (Y:I->(idx)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_GROUPS]; ALL_TAC] THEN
  ABBREV_TAC `QP = beal_pc_probe_pull (L:beal_series) sj X Y Q a f` THEN
  SUBGOAL_THEN `beal_pc_probe (L:beal_series) sj X QP` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_PULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_le QP (beal_pc_probe_tap (L:beal_series) sj X b)`
  ASSUME_TAC THENL
   [EXPAND_TAC "QP" THEN TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_pull
      (L:beal_series) sj X Y (beal_pc_probe_tap L sj Y b) a f` THEN
    ASM_SMT_TAC[BEAL_PC_PROBE_PULL_MONO; BEAL_PC_PROBE_TAP;
      BEAL_PC_PROBE_PULL_RAISE; BEAL_PC_PROBE_PULL_TAP;
      BEAL_PC_PROBE_SUP_EQ_RIGHT];
    ALL_TAC] THEN
  ABBREV_TAC
   `FP = beal_pc_probe_focus (L:beal_series) sj X QP si (vec 0)` THEN
  ABBREV_TAC
   `FQ = beal_pc_probe_focus (L:beal_series) sj Y Q si (vec 0)` THEN
  SUBGOAL_THEN
   `beal_pc_probe (L:beal_series) si X FP /\ beal_pc_probe L si Y FQ /\
    beal_pc_probe L si X (beal_pc_probe_mask L si X sj (vec 0) a) /\
    beal_pc_probe L si X (beal_pc_probe_mask L si X sj (vec 0) b)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FP"; "FQ"] THEN
    ASM_SIMP_TAC[BEAL_PC_PROBE_FOCUS; BEAL_PC_PROBE_MASK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i c. c IN beal_cone_env_carrier ((A:I->beal_env) i)
           ==> (f:I->idx->idx) i (g i c) IN group_carrier (Y i)) /\
    eventually (\i. beal_cone_env_typed ((A:I->beal_env) i) si
                      (\z. (f:I->idx->idx) i (g i z))) (FST (L:beal_series))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      UNDISCH_TAC
       `eventually (\i. beal_cone_env_typed ((A:I->beal_env) i) si
                          ((g:I->idx->idx) i)) (FST (L:beal_series))` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_POST]];
    ALL_TAC] THEN
  BEAL_PC_CONTEXT_TAC[] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO_RIGHT THEN
  EXISTS_TAC `beal_pc_probe_read (L:beal_series) si X A FP g` THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_READ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
    EXISTS_TAC
     `beal_pc_probe_defect (L:beal_series) si X
        (beal_pc_probe_mask L si X sj (vec 0) b) FP` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_PROBE_READ_UB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `sj:beal_sector`; `X:I->(idx)group`;
      `beal_pc_probe_tap (L:beal_series) sj X b`; `QP:beal_probe`;
      `vec 0:real^2`] BEAL_PC_PROBE_DEFECT_FOCUS) THEN
    ASM_SIMP_TAC[GSYM beal_pc_probe_mask] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `sj:beal_sector`; `X:I->(idx)group`;
      `beal_pc_probe_tap (L:beal_series) sj X b`; `QP:beal_probe`]
     BEAL_PC_PROBE_DEFECT_OF_GE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `sj:beal_sector`; `X:I->(idx)group`;
      `Y:I->(idx)group`; `Q:beal_probe`; `f:I->idx->idx`; `a:real^2`]
     BEAL_PC_PROBE_CAP_PULL_OF_SURJECTIVE) THEN
    ASM_REWRITE_TAC[beal_pc_probe_cap] THEN
    DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN STRIP_TAC THEN
  BEAL_PC_SEES_TAC[] THEN BEAL_PC_NORMAL_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["FP"; "QP"] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_FOCUS_PULL_OF; BEAL_PC_WORLD_HAS_TAP;
    BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Residue taps.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The capacity of the tap at depth b over the tap at depth a, with values   *)
(* in the residue ring modulo M                                              *)
let BEAL_PC_PROBE_CAP_MOD_O = prove
 (`!(L:beal_series) (k:K ring) si (M:num) (a:real) (b:real).
        beal_pc_series L /\ number_field k /\ ~(M = 0)
        ==> beal_asym_eq (FST L)
              (beal_pc_probe_cap L si
                 (\i. ring_additive_group (beal_stap_mod_ring k M))
                 (beal_pc_probe_tap L si
                    (\i. ring_additive_group (beal_stap_mod_ring k M))
                    (beal_cone_up b))
                 (beal_cone_up a))
              (\i. beal_cone_sector_mass si * (b - a) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    lib_rlog (&M)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_probe_cap] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) M)`;
    `beal_cone_up b`] BEAL_PC_PROBE_LEN_TAP) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) M)`;
    `beal_cone_up a`] BEAL_PC_PROBE_LEN_TAP) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; BEAL_CONE_SECTOR_DOT_UP;
    BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_MOD_RING_CARD;
    BEAL_RESIDUE_MOD_O_CARD; GSYM REAL_OF_NUM_POW; LIB_RLOG_POW] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    BEAL_ASYM_ARITH_TAC[th1; th2])));;

let BEAL_PC_RESIDUE_BOUND_DIVIDES = prove
 (`!(k:K ring) (M:num) (m:num) z.
        m divides M /\
        ring_divides (ring_of_integers k) (ring_of_num k M) z
        ==> ring_divides (ring_of_integers k) (ring_of_num k m) z`,
  ASM_SMT_TAC[divides; RING_OF_NUM_MUL; RING_DIVIDES_RMUL_REV; RING_OF_NUM;
    RING_OF_INTEGERS]);;

(* For m | M: the map from residues modulo M to residues modulo m, on codes  *)
let BEAL_PC_RESIDUE_BOUND_LIFT = prove
 (`!(k:K ring) (M:num) (m:num).
        number_field k /\ ~(M = 0) /\ ~(m = 0) /\ m divides M
        ==> ?lf. group_homomorphism
                   (ring_additive_group (beal_stap_mod_ring k M),
                    ring_additive_group (beal_stap_mod_ring k m)) lf /\
                 (!z. z IN ring_carrier (ring_of_integers k)
                      ==> lf (beal_stap_mod_map k M z) =
                          beal_stap_mod_map k m z) /\
                 (!y. y IN ring_carrier (beal_stap_mod_ring k m)
                      ==> ?x. x IN ring_carrier (beal_stap_mod_ring k M) /\
                              lf x = y)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\y:idx. beal_stap_mod_map (k:K ring) m
              (@z. z IN ring_carrier (ring_of_integers k) /\
                   beal_stap_mod_map k M z = y)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (ring_of_integers (k:K ring))`;
    `ring_additive_group (beal_stap_mod_ring (k:K ring) M)`;
    `ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `beal_stap_mod_map (k:K ring) M`; `beal_stap_mod_map (k:K ring) m`]
   BEAL_STAP_BASIC_KER_LIFT) THEN
  ASM_SIMP_TAC[BEAL_STAP_MOD_MAP_ADDITIVE; RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN
   `IMAGE (beal_stap_mod_map (k:K ring) M)
          (ring_carrier (ring_of_integers k)) =
    ring_carrier (beal_stap_mod_ring k M)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; BEAL_STAP_MOD_MAP_SURJECTIVE;
     BEAL_STAP_MOD_MAP_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_MAP_EQ_ZERO; BEAL_PC_RESIDUE_BOUND_DIVIDES;
    BEAL_STAP_MOD_MAP_SURJECTIVE; BEAL_STAP_MOD_MAP_IN]);;

(* Cost to upgrade residue height, given auxiliary quotient precision. Q is  *)
(* a residue probe modulo m on beal_cut_j c.                                 *)
let BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE = prove
 (`!(L:beal_series) (k:K ring) A c g (a:real) (b:real) (M:num) (m:num) Q.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!z. z IN beal_cone_env_carrier A
             ==> g z IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) g /\
        a <= b /\ ~(M = 0) /\ m divides M /\ ~(m = 0) /\
        beal_pc_probe L (beal_cut_j c)
          (\i. ring_additive_group (beal_stap_mod_ring k m)) Q /\
        beal_pc_probe_le
          (beal_pc_probe_tap L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k m))
             (beal_cone_up a)) Q /\
        beal_pc_probe_le Q
          (beal_pc_probe_tap L (beal_cut_j c)
             (\i. ring_additive_group (beal_stap_mod_ring k m))
             (beal_cone_up b))
        ==> beal_pc_read_ub L (\i. A)
              (beal_pc_read_tap_mod L k A c b M g)
              (beal_pc_read_sup
                 (beal_pc_read_tap_mod L k A c a M g)
                 (beal_pc_probe_read L (beal_cut_i c)
                    (\i. ring_additive_group (beal_stap_mod_ring k m))
                    (\i. A)
                    (beal_pc_probe_focus L (beal_cut_j c)
                       (\i. ring_additive_group (beal_stap_mod_ring k m))
                       Q (beal_cut_i c) (vec 0))
                    (\i z. beal_stap_mod_map k m (g z))))
              (\i. beal_cone_sector_mass (beal_cut_j c) * (b - a) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    lib_rlog (&M)) -
                   beal_pc_probe_cap L (beal_cut_j c)
                     (\i. ring_additive_group (beal_stap_mod_ring k m))
                     Q (beal_cone_up a) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PC_RESIDUE_BOUND_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lf:idx->idx` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_NE_ZERO] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. (A:beal_env)`; `beal_cut_i c`; `beal_cut_j c`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) M)`;
    `\i:I. ring_additive_group (beal_stap_mod_ring (k:K ring) m)`;
    `Q:beal_probe`; `\i:I. (lf:idx->idx)`;
    `\(i:I) (y:idx). beal_stap_mod_map (k:K ring) M (g y)`;
    `beal_cone_up a`; `beal_cone_up b`] BEAL_PC_PROBE_MASK_UPGRADE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[beal_pc_envs; BEAL_CUT_LE; RING_ADDITIVE_GROUP;
      BEAL_CONE_TEMP_UP; BEAL_STAP_MOD_RING_GROUPS; BEAL_STAP_MOD_MAP_IN;
      ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_POST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_read (L:beal_series) (beal_cut_i c)
      (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) m)) (\i. A)
      (beal_pc_probe_focus L (beal_cut_j c)
         (\i. ring_additive_group (beal_stap_mod_ring k m)) Q
         (beal_cut_i c) (vec 0))
      (\i z. lf (beal_stap_mod_map k M (g z))) =
    beal_pc_probe_read L (beal_cut_i c)
      (\i. ring_additive_group (beal_stap_mod_ring k m)) (\i. A)
      (beal_pc_probe_focus L (beal_cut_j c)
         (\i. ring_additive_group (beal_stap_mod_ring k m)) Q
         (beal_cut_i c) (vec 0))
      (\i z. beal_stap_mod_map k m (g z))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ_AGREE];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_PC_READ_UB_CONGR THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `beal_cut_j c`; `M:num`; `a:real`; `b:real`]
   BEAL_PC_PROBE_CAP_MOD_O) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* Cost of raising residue height when a coarser precision is supplied *)
let BEAL_PC_READ_TAP_MOD_UPGRADE = prove
 (`!(L:beal_series) (k:K ring) A c g (a:real) (b:real) (M:num) (m:num).
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!z. z IN beal_cone_env_carrier A
             ==> g z IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) g /\
        a <= b /\ ~(M = 0) /\ m divides M
        ==> beal_pc_read_ub L (\i. A)
              (beal_pc_read_tap_mod L k A c b M g)
              (beal_pc_read_sup
                 (beal_pc_read_tap_mod L k A c a M g)
                 (beal_pc_read_tap_mod L k A c b m g))
              (\i. beal_cone_sector_mass (beal_cut_j c) * (b - a) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    (lib_rlog (&M) - lib_rlog (&m))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:beal_env`; `c:beal_cut`; `g:idx->K`;
    `a:real`; `b:real`; `M:num`; `m:num`;
    `beal_pc_probe_tap (L:beal_series) (beal_cut_j c)
       (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) m))
       (beal_cone_up b)`] BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_LE_REFL;
    BEAL_STAP_MOD_RING_GROUPS] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_TAP_MONO THEN
    ASM_SIMP_TAC[BEAL_CONE_TEMP_UP; BEAL_STAP_MOD_RING_GROUPS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_NE_ZERO; beal_pc_probe_mask] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_PC_READ_UB_CONGR THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `beal_cut_j c`; `m:num`; `a:real`; `b:real`]
   BEAL_PC_PROBE_CAP_MOD_O) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

(* Cost of raising residue height *)
let BEAL_PC_READ_TAP_MOD_GROW = prove
 (`!(L:beal_series) (k:K ring) A c g (a:real) (b:real) (M:num).
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!z. z IN beal_cone_env_carrier A
             ==> g z IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) g /\
        a <= b /\ ~(M = 0)
        ==> beal_pc_read_ub L (\i. A)
              (beal_pc_read_tap_mod L k A c b M g)
              (beal_pc_read_tap_mod L k A c a M g)
              (\i. beal_cone_sector_mass (beal_cut_j c) * (b - a) *
                   (&(extension_degree (subfield_generated k {},k) I) *
                    lib_rlog (&M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:beal_env`; `c:beal_cut`; `g:idx->K`;
    `a:real`; `b:real`; `M:num`; `M:num`;
    `beal_pc_probe_tap (L:beal_series) (beal_cut_j c)
       (\i. ring_additive_group (beal_stap_mod_ring (k:K ring) M))
       (beal_cone_up a)`] BEAL_PC_READ_TAP_MOD_UPGRADE_PROBE) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_LE_REFL; DIVIDES_REFL;
    BEAL_STAP_MOD_RING_GROUPS] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_TAP_MONO THEN
    ASM_SIMP_TAC[BEAL_CONE_TEMP_UP; BEAL_STAP_MOD_RING_GROUPS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD_NE_ZERO; beal_pc_probe_mask;
               BEAL_PC_READ_SUP_IDEM] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_PC_READ_UB_CONGR THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `beal_cut_j c`; `M:num`; `a:real`; `a:real`]
   BEAL_PC_PROBE_CAP_MOD_O) THEN
  ASM_SIMP_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_ARITH_TAC[th]));;

type_invention_error := false;;
