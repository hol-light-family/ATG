(* ========================================================================= *)
(* Reading a flat strip on a fundamental period taps a literal digit; by     *)
(* induction on the precision a reading of the base probe at a literal       *)
(* residue modulo p^n taps the residue (BEAL_JETS_BUILD_BASE_AT); and the    *)
(* ghost reading costs at least the normalized area                          *)
(* (BEAL_JETS_BUILD_LE_CAP_HIGH).                                            *)
(*                                                                           *)
(* Encoding (Beal/beal_jets_base.ml and the files below it).                 *)
(* - Z, kappa, b, p as in Beal/beal_jets_base.ml; a precision is m:num; the  *)
(*   world is W; a band is D:beal_band, a fundamental period by              *)
(*   beal_jets_period p D; a strip g that is flat on D at the height t has   *)
(*   beal_jets_strip_flat g D t.                                             *)
(* - World values in the integers modulo m and in the natural numbers.       *)
(*   beal_pc_world_typed and beal_pc_world_at take values of any type. A     *)
(*   value with residues modulo m that occurs only under these two and under *)
(*   casts is an integer-valued x with the hypothesis                        *)
(*   !z w. x z w IN ring_carrier (integer_mod_ring m) (the residues 0 .. m - *)
(*   1, as in Beal/beal_jets_over.ml); its natural number is num_of_int (x z *)
(*   w); a value in the natural numbers is num-valued. A ring homomorphism   *)
(*   from the integers modulo m to A is f:int->A with ring_homomorphism      *)
(*   (integer_mod_ring m,A) f.                                               *)
(* - Casts of natural numbers into the rings on codes are ring_of_num of the *)
(*   ring (into a stage ring: ring_of_num (beal_jets_build_t k v Z m z) (x z *)
(*   w)); that an integer z is zero modulo p is ring_of_int                  *)
(*   (integer_mod_ring p) z = ring_0 (integer_mod_ring p);                   *)
(*   beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) is taken at an integer z *)
(*   as ring_of_int (beal_sm_ring Z) z.                                      *)
(* - The heights of the main stage at the precision m and of the ghost stage *)
(*   at the shift s are written out (beal_jets_build_project_heights of the  *)
(*   data of BEAL_JETS_BUILD_DEEP, BEAL_JETS_BUILD_HIGH).                    *)
(* - The unary code Beal_shape_unary_final p m is taken at ring_of_num       *)
(*   (beal_sm_r Z z) x.                                                      *)
(* - BEAL_JETS_BUILD_CAP_LE_OF_INPUT: X, Y are families of groups and P, F'  *)
(*   bounded probes on them; f is any family of maps, typed on the carriers; *)
(*   the hypothesis on W and x quantifies over the values typed in the       *)
(*   carriers of X.                                                          *)
(* Inputs: Beal/beal_jets_base.ml (and through it                            *)
(* Beal/beal_jets_stage_rings.ml, Beal/beal_jets_project.ml,                 *)
(* Beal/beal_jets_witt_view.ml, Beal/beal_profile_laws.ml);                  *)
(* Beal/beal_jet_bounds_tile.ml for the reading of a bounded probe at an     *)
(* atomic alphabet and its cost (BEAL_PC_B_PROBE_SEES_READ, _READ,           *)
(* _COST_READ_ID of Beal/beal_jet_bounds_curved.ml, _COST_READ_LE), with     *)
(* which BEAL_JETS_BUILD_CAP_LE_OF_INPUT is proved.                          *)
(* Lemmas: BEAL_JETS_TAP_FERMAT (p divides n^p - n), _TRUNC_T (the           *)
(* truncation of Witt vectors as a ring homomorphism of the stage rings on   *)
(* codes, commuting with beal_jets_build_wmap), _DEEP_HAS, _DEEP_HEIGHTS,    *)
(* _DEEP_PULL, _DEEP_CEIL, _HIGH_HEIGHTS, _HIGH_PULL (the laws of            *)
(* beal_jets_build_project at the main stage and at the ghost stage),        *)
(* _MOD_SUC (the digit expansion of x MOD p^(m+1)), _HAS_TAP (the values of  *)
(* a tap, as an equivalence), _MAP (a value under a map keeps its sector and *)
(* its frequency).                                                           *)
(* How the integer-valued values are used: the alphabet of                   *)
(* BEAL_SM_WINDOW_LAWS_AT_OF_WIN in BEAL_JETS_BUILD_DIGIT is the set         *)
(* IMAGE Ixn {n | n < p} of codes, and the tap on the integers modulo p in   *)
(* BEAL_JETS_BUILD_LE_CAP_HIGH is on the additive group of                   *)
(* beal_ix_ring (integer_mod_ring p); both return by BEAL_PC_WORLD_AT_MAP.   *)
(* Arithmetic priority: real. Every natural-number and integer binder is     *)
(* annotated or fixed by a constant.                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_base.ml";;
needs "Beal/beal_jet_bounds_tile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Fermat's little theorem as a divisibility of integers.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_TAP_FERMAT = prove
 (`!p n. prime p ==> (&p:int) divides (&n pow p - &n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `(n EXP p == n) (mod p)` MP_TAC THENL
   [ASM_CASES_TAC `coprime(n:num,p)` THENL
     [MP_TAC(SPECL [`n:num`; `p:num`] FERMAT_LITTLE_PRIME) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `n EXP p = n * n EXP (p - 1)` SUBST1_TAC THENL
       [ASM_SMT_TAC[EXP];
        SPEC_TAC(`n EXP (p - 1)`,`x:num`) THEN CONV_TAC NUMBER_RULE];
      MATCH_MP_TAC(NUMBER_RULE
       `p divides a /\ p divides b ==> (a == b) (mod p)`) THEN
      ASM_SMT_TAC[DIVIDES_REXP; PRIME_COPRIME_EQ; COPRIME_SYM]];
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW;
      INTEGER_RULE `(x:int == y) (mod q) <=> q divides (x - y)`]]);;

(* ------------------------------------------------------------------------- *)
(* Small integers, the digit read on a period, casts.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_BUILD_SMALL_INT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i (m:int).
        beal_sm_scaled_model k v kappa Z
        ==> (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                             (ring_of_int (beal_sm_ring Z) m) < &1 <=>
             ring_of_int
               (integer_mod_ring (tr_arith_fin_place_res_prime k v)) m =
             ring_0 (integer_mod_ring (tr_arith_fin_place_res_prime k v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_FIN_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_EMB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_T_POS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `i:I`;
                 `ring_of_int (k:K ring) m`] BEAL_SM_AV_EMB) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_INT_CAST_MEM; TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF;
    RING_OF_INT_IN_RING_OF_INTEGERS; TR_ARITH_FIN_PLACE_ABV_POS; RING_OF_INT;
    RPOW_ONE; RPOW_LT2]);;

(* Reading a period taps a literal digit *)
let BEAL_JETS_BUILD_DIGIT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si W D t g a x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip b g /\ beal_jets_strip_flat g D t /\
        &0 < a /\
        (!z w. x z w IN
               ring_carrier
                 (integer_mod_ring (tr_arith_fin_place_res_prime k v))) /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id (&0) (\r. g (r / a)))
          (\z w. ring_of_num (beal_sm_r Z z) (num_of_int (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  SUBGOAL_THEN
   `!z w. &0 <= (x:beal_sm_iota->beal_sm_samples->int) z w /\ x z w < &p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = \z w. (\z y. &(@n. y = Ixn n):int) (z:beal_sm_iota)
              ((\z (w:beal_sm_samples).
                    Ixn(num_of_int(x z w))) z w)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm))
                   (W:beal_sm_world)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL; beal_pc_world_has; BEAL_SM_WIN_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_AT_MAP THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SM_WINDOW_LAWS_AT_OF_WIN) THEN
  DISCH_THEN(MP_TAC o ISPECL [`W:beal_sm_world`;
    `IMAGE Ixn {n:num | n < p}`; `si:beal_sector`;
    `{r | inv a * r IN beal_band_set D}`; `p:num`;
    `\(i:I) y. ring_of_num (beal_sm_ring (Z:beal_sm)) (@n. y = Ixn n)`;
    `\z (w:beal_sm_samples).
        Ixn (num_of_int ((x:beal_sm_iota->beal_sm_samples->int)
                         z w))`;
    `t:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[TR_BASIC_IDX_INJ; MESON[] `(@n:num. a = n) = a`] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY];
    ASM_SIMP_TAC[BEAL_PROF_IS_BAND_DILATE; BEAL_BAND_IS_BAND; REAL_LT_INV_EQ];
    EXISTS_TAC `1` THEN REWRITE_TAC[EXP_1] THEN ARITH_TAC;
    ASM_SMT_TAC[BEAL_PROF_COVERS_DILATE; REAL_LT_INV_EQ; BEAL_BAND_COVERS;
      beal_jets_period];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                IN_ELIM_THM; TR_BASIC_IDX_INJ;
                MESON[] `(@n:num. a = n) = a`] THEN
    SUBGOAL_THEN
     `beal_lm_o (beal_sm_lab (Z:beal_sm) i) subring_of beal_sm_ring Z`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_LM_O_SUBRING; BEAL_SM_LAB; BEAL_SM_LAB_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `i:I`]
      BEAL_JETS_BUILD_SMALL_INT) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_NUM];
      ASM_SMT_TAC[RING_OF_INT_SUB; RING_OF_INT_POW; RING_OF_INT_OF_NUM;
        BEAL_JETS_TAP_FERMAT];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `n':num` THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub (beal_sm_ring (Z:beal_sm))
          (ring_of_num (beal_sm_ring Z) n) (ring_of_num (beal_sm_ring Z) n') =
        ring_of_int (beal_sm_ring Z) (&n - &n')`
      ASSUME_TAC THENL
       [REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_OF_NUM]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ ~(x < &1) ==> x = &1`) THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[BEAL_LM_AV_LE_ONE; BEAL_SM_LAB; IN_SUBRING_SUB; IN_SUBRING_NUM];
        ASM_REWRITE_TAC[INTEGER_RULE `(q:int) divides (x - y) <=> (x == y) (mod q)`]
          THEN
        ASM_SMT_TAC[num_congruent; CONG_IMP_EQ]]];
    ASM_SMT_TAC[beal_pc_val; IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sm_red] THEN
  SUBGOAL_THEN
   `!z n. beal_lm_red (beal_sm_lab (Z:beal_sm) (FST z)) (SND z)
            (ring_of_num (beal_sm_ring Z) n) =
          ring_of_num (beal_sm_r Z z) n`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[BEAL_LM_RED_NAT_CAST; beal_sm_r; BEAL_SM_LAB; BEAL_SM_LAB_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0)
      (beal_prof_rise (&0) t {r | inv a * r IN beal_band_set D}) =
    beal_sm_win Z si Beal_shape_id (&0) (\r. g (r / a))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC BEAL_SM_WIN_CONGR THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC
  THENL
   [ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_IS_BAND_WINDOW_RISE;
     BEAL_PROF_IS_BAND_DILATE; BEAL_BAND_IS_BAND; REAL_LT_INV_EQ];
    ASM_SMT_TAC[BEAL_JETS_BUILD_RADIAL_STRIP];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    UNDISCH_TAC `beal_jets_strip_flat g D t` THEN
    REWRITE_TAC[beal_jets_strip_flat] THEN
    DISCH_THEN(MP_TAC o SPEC `r / a:real` o CONJUNCT2) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[beal_band_up; beal_prof_rise; IN_ELIM_THM; real_div; REAL_MUL_SYM]]);;

let BEAL_JETS_BUILD_CAST_MOD = prove
 (`!(r:A ring) (n:num) (x:num).
        ring_of_num r n = ring_0 r
        ==> ring_of_num r (x MOD n) = ring_of_num r x`,
  ASM_SMT_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_MUL_RZERO;
    RING_ADD_LZERO; RING_OF_NUM]);;

(* The values of a tap: the world, the typing of the value, its sector and   *)
(* its frequency                                                             *)
let BEAL_JETS_TAP_HAS_TAP = prove
 (`!(L:beal_series) si X a W x.
        beal_pc_series L /\ beal_pc_groups X
        ==> (beal_pc_world_has W (beal_pc_probe_tap L si X a) x <=>
             beal_pc_world L W /\ beal_pc_val (\i. group_carrier (X i)) x /\
             beal_pc_world_typed L W si x /\ beal_pc_world_at L W a x)`,
  MESON_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_JETS_BASE_HAS_TAP]);;

(* A value under a map keeps its sector and its frequency *)
let BEAL_JETS_TAP_MAP = prove
 (`!(L:beal_series) W si a (x:I->(A,I)beal_pc_samples->C) (f:I->C->D).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_typed L W si x /\ beal_pc_world_at L W a x
        ==> beal_pc_world_typed L W si (\i w. f i (x i w)) /\
            beal_pc_world_at L W a (\i w. f i (x i w))`,
  SIMP_TAC[BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP]);;

let BEAL_JETS_BUILD_FINAL_EQ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (m:num) z (x:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_jets_build_wmap k v Z (m + 1) z
              (beal_prof_shape_unary_xf Beal_shape_id
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
                 (Beal_shape_unary_final (tr_arith_fin_place_res_prime k v) m)
                 (beal_sm_r Z z) (ring_of_num (beal_sm_r Z z) x)) =
            ring_mul (beal_jets_build_t k v Z (m + 1) z)
              (ring_pow (beal_jets_build_t k v Z (m + 1) z)
                 (ring_of_num (beal_jets_build_t k v Z (m + 1) z)
                    (tr_arith_fin_place_res_prime k v)) m)
              (ring_of_num (beal_jets_build_t k v Z (m + 1) z) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `z:beal_sm_iota` o
    MATCH_MP BEAL_SM_R_FINITE) THEN
  REWRITE_TAC[beal_jets_build_wmap; beal_jets_build_t;
              beal_prof_shape_unary_xf; beal_prof_shape_unary_f;
              BEAL_PROF_SHAPE_ID_X] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `r = beal_sm_r (Z:beal_sm) z` THEN
  ABBREV_TAC `A = beal_jets_red p (r:(idx)ring)` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (A:(idx->bool)ring)) /\
                ring_of_num A p = ring_0 A /\
                ring_homomorphism (r,A) (beal_jets_red_mk p (r:(idx)ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_RED_FINITE; BEAL_JETS_RED_CAST_SELF; BEAL_JETS_RED_MK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_witt_final r m (ring_of_num r x) IN
    group_carrier (beal_prof_shape_group (Beal_shape_witt p (m + 1))
                                         (r:(idx)ring))`
  (fun th -> REWRITE_TAC[MATCH_MP BEAL_PROF_SHAPE_VEC_CODE th]) THENL
   [ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP;
                 BEAL_WITT_FINAL_IN_CARRIER; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_WITT_MAP_FINAL th;
     MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier (beal_witt p (m + 1) (A:(idx->bool)ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_WITT_FINITE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_IX_ISO) THEN
  REWRITE_TAC[ring_isomorphisms] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[BEAL_JETS_IX_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_OF_NUM]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_OF_NUM;
    BEAL_WITT_FINAL_OF_NUM_MUL; RING_1; RING_MUL_RID; BEAL_JETS_W_P_POW_FINAL;
    RING_MUL_SYM; BEAL_WITT_FINAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The truncation of Witt vectors on the codes of the stage rings, and the   *)
(* readings of the heights of the main stage.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_TAP_TRUNC_T = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (m:num) (n:num) z.
        beal_sm_scaled_model k v kappa Z /\ m <= n
        ==> ?tr. ring_homomorphism
                   (beal_jets_build_t k v Z n z,beal_jets_build_t k v Z m z)
                   tr /\
                 (!c. c IN beal_prof_shape_x
                             (Beal_shape_witt
                                (tr_arith_fin_place_res_prime k v) n)
                             (beal_sm_r Z z)
                      ==> tr (beal_jets_build_wmap k v Z n z c) =
                          beal_jets_build_wmap k v Z m z
                            (beal_prof_shape_unary_xf
                               (Beal_shape_witt
                                  (tr_arith_fin_place_res_prime k v) n)
                               (Beal_shape_witt
                                  (tr_arith_fin_place_res_prime k v) m)
                               (Beal_shape_unary_trunc
                                  (tr_arith_fin_place_res_prime k v) m n)
                               (beal_sm_r Z z) c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `z:beal_sm_iota` o
    MATCH_MP BEAL_SM_R_FINITE) THEN
  REWRITE_TAC[beal_jets_build_wmap; beal_jets_build_t;
              beal_prof_shape_unary_xf; beal_prof_shape_unary_f] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `r = beal_sm_r (Z:beal_sm) z` THEN
  ABBREV_TAC `A = beal_jets_red p (r:(idx)ring)` THEN
  SUBGOAL_THEN `FINITE (ring_carrier (A:(idx->bool)ring)) /\
                ring_homomorphism (r,A) (beal_jets_red_mk p (r:(idx)ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN ASM_SIMP_TAC[BEAL_JETS_RED_FINITE; BEAL_JETS_RED_MK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. FINITE (ring_carrier (beal_witt p l (A:(idx->bool)ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_WITT_FINITE]; ALL_TAC] THEN
  EXISTS_TAC
   `beal_ix_code (ring_carrier (beal_witt p m (A:(idx->bool)ring))) o
    beal_witt_trunc A m o
    beal_jets_ix_dec (beal_witt p n A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
   ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; BEAL_WITT_TRUNC; BEAL_JETS_IX_ISO;
     ring_isomorphisms];
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
   AP_TERM_TAC THEN
   FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
   ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
   DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   SUBGOAL_THEN
    `beal_witt_map (beal_jets_red_mk p r)
       (beal_prof_shape_vec (Beal_shape_witt p n) r c) IN
     ring_carrier (beal_witt p n (A:(idx->bool)ring))`
   ASSUME_TAC THENL
    [MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`; `A:(idx->bool)ring`;
                    `beal_jets_red_mk p (r:(idx)ring)`] BEAL_WITT_MAP) THEN
     ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
     ALL_TAC] THEN
   ASM_SIMP_TAC[BEAL_JETS_IX_DEC_CODE] THEN
   FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_WITT_TRUNC_MAP th]) THEN
   AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
   SUBGOAL_THEN
    `beal_witt_trunc r m (beal_prof_shape_vec (Beal_shape_witt p n) r c) IN
     group_carrier (beal_prof_shape_group (Beal_shape_witt p m)
                                          (r:(idx)ring))`
   (fun th -> REWRITE_TAC[MATCH_MP BEAL_PROF_SHAPE_VEC_CODE th]) THEN
   ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP] THEN
   MP_TAC(ISPECL [`p:num`; `n:num`; `m:num`; `r:(idx)ring`] BEAL_WITT_TRUNC) THEN
   ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]]);;

let BEAL_JETS_TAP_DEEP_HAS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m <= beal_jets_budget_n b /\
        beal_jets_strip b g
        ==> (beal_pc_world_has W
               (beal_jets_build_project_heights Z
                  (kappa / &(tr_arith_fin_place_res_prime k v) pow
                           (2 * beal_jets_budget_n b))
                  (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                  (beal_jets_build_t k v Z m)
                  (beal_jets_build_wmap k v Z m) si g) x <=>
             ?x'. beal_pc_world_has W
                    (beal_sm_win Z si
                       (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                       (&0)
                       (\r. g (r / (kappa /
                                    &(tr_arith_fin_place_res_prime k v) pow
                                    (2 * beal_jets_budget_n b))))) x' /\
                  (\z w. beal_jets_build_wmap k v Z m z (x' z w)) = x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HAS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;

let BEAL_JETS_BUILD_DEEP_TRUNC = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si g W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m + 1 <= beal_jets_budget_n b /\
        beal_jets_strip b g /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z
             (kappa / &(tr_arith_fin_place_res_prime k v) pow
                      (2 * beal_jets_budget_n b))
             (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
             (beal_jets_build_t k v Z (m + 1))
             (beal_jets_build_wmap k v Z (m + 1)) si g)
          (\z w. ring_of_num (beal_jets_build_t k v Z (m + 1) z) (x z w))
        ==> beal_pc_world_has W
              (beal_jets_build_project_heights Z
                 (kappa / &(tr_arith_fin_place_res_prime k v) pow
                          (2 * beal_jets_budget_n b))
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                 (beal_jets_build_t k v Z m)
                 (beal_jets_build_wmap k v Z m) si g)
              (\z w. ring_of_num (beal_jets_build_t k v Z m z) (x z w))`,
  INTRO_TAC "!k v kappa Z b m si g W x; sm laws kap bud le strip has" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `m <= beal_jets_budget_n b` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "has" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_TAP_DEEP_HAS; FUN_EQ_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:beal_sm_value` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\z w. beal_prof_shape_unary_xf
            (Beal_shape_witt (tr_arith_fin_place_res_prime (k:K ring) v)
                             (m + 1))
            (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
            (Beal_shape_unary_trunc (tr_arith_fin_place_res_prime k v)
                                    m (m + 1))
            (beal_sm_r (Z:beal_sm) z)
            ((y:beal_sm_value) z w)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `beal_prof_radial (&0)
        (\r. g (r / (kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                             (2 * beal_jets_budget_n b))))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_BUILD_RADIAL_STRIP; REAL_LT_DIV; REAL_POW_LT];
      ALL_TAC] THEN
    MP_TAC(SPECL [`tr_arith_fin_place_res_prime (k:K ring) v`; `m:num`;
                  `m + 1`] BEAL_PROF_SHAPE_TRUNC_OP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `m <= m + 1`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `beal_cut_full si`;
      `&0`;
      `\r. (g:real->real)
           (r / (kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                         (2 * beal_jets_budget_n b)))`;
      `tr_arith_fin_place_res_prime (k:K ring) v`; `m:num`; `m + 1`]
     BEAL_SM_VIEW_PULL_TRUNC_LE) THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= m + 1`; BEAL_PC_PROBE_LE_IFF;
      BEAL_SM_VIEW_FULL; BEAL_CUT_FULL_I; BEAL_PC_WORLD_HAS_PULL;
      BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN; BEAL_PROF_SHAPE_UNARY_XF] THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
    MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                   `m:num`; `m + 1`; `z:beal_sm_iota`] BEAL_JETS_TAP_TRUNC_T) THEN
    ASM_SMT_TAC[BEAL_JETS_PROJECT_WIN_VAL; RING_HOMOMORPHISM_RING_OF_NUM]]);;
let BEAL_JETS_TAP_DEEP_HEIGHTS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m <= beal_jets_budget_n b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_t k v Z m z))
              (beal_jets_build_project_heights Z
                 (kappa / &(tr_arith_fin_place_res_prime k v) pow
                          (2 * beal_jets_budget_n b))
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                 (beal_jets_build_t k v Z m)
                 (beal_jets_build_wmap k v Z m) si g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HEIGHTS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;
let BEAL_JETS_TAP_DEEP_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m <= beal_jets_budget_n b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup
                     (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                     (beal_sm_r Z z))
              (\z. ring_additive_group (beal_jets_build_t k v Z m z))
              (beal_jets_build_project_heights Z
                 (kappa / &(tr_arith_fin_place_res_prime k v) pow
                          (2 * beal_jets_budget_n b))
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                 (beal_jets_build_t k v Z m)
                 (beal_jets_build_wmap k v Z m) si g)
              (beal_jets_build_wmap k v Z m) =
            beal_sm_win Z si
              (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m) (&0)
              (\r. g (r / (kappa / &(tr_arith_fin_place_res_prime k v) pow
                                   (2 * beal_jets_budget_n b))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_PULL THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP]);;

let BEAL_JETS_BUILD_DEEP_DIGIT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si W D t g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m + 1 <= beal_jets_budget_n b /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip b g /\ beal_jets_strip_flat g D t /\
        (!z w. x z w IN
               ring_carrier
                 (integer_mod_ring (tr_arith_fin_place_res_prime k v))) /\
        beal_pc_world_typed (beal_sm_series Z) W si x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z
             (kappa / &(tr_arith_fin_place_res_prime k v) pow
                      (2 * beal_jets_budget_n b))
             (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
             (beal_jets_build_t k v Z (m + 1))
             (beal_jets_build_wmap k v Z (m + 1)) si g)
          (\z w. ring_mul (beal_jets_build_t k v Z (m + 1) z)
                   (ring_pow (beal_jets_build_t k v Z (m + 1) z)
                      (ring_of_num (beal_jets_build_t k v Z (m + 1) z)
                         (tr_arith_fin_place_res_prime k v)) m)
                   (ring_of_num (beal_jets_build_t k v Z (m + 1) z)
                      (num_of_int (x z w))))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `&0 < kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                 (2 * beal_jets_budget_n b) /\
    &0 < &(tr_arith_fin_place_res_prime (k:K ring) v) pow m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm))
                   (W:beal_sm_world)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_TAP_DEEP_HEIGHTS; BEAL_PC_B_PROBE_RAW;
     BEAL_PC_PROBE_NORMAL; beal_pc_world_has];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. group_homomorphism
           (ring_additive_group (beal_sm_r (Z:beal_sm) z),
            beal_prof_shape_xgroup
             (Beal_shape_witt (tr_arith_fin_place_res_prime (k:K ring) v)
                              (m + 1)) (beal_sm_r Z z))
           (beal_prof_shape_unary_xf Beal_shape_id
             (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
             (Beal_shape_unary_final (tr_arith_fin_place_res_prime k v) m)
             (beal_sm_r Z z))) /\
    (!z n. beal_prof_shape_unary_xf Beal_shape_id
             (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
             (Beal_shape_unary_final (tr_arith_fin_place_res_prime k v) m)
             (beal_sm_r Z z) (ring_of_num (beal_sm_r Z z) n) IN
           group_carrier
            (beal_prof_shape_xgroup
              (Beal_shape_witt (tr_arith_fin_place_res_prime k v) (m + 1))
              (beal_sm_r Z z)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PROF_SHAPE_UNARY_XF; BEAL_PROF_SHAPE_FINAL_OP;
      BEAL_PROF_SHAPE_ID_X; GROUP_HOMOMORPHISM_IN_CARRIER;
      RING_ADDITIVE_GROUP; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_DIGIT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`; `si:beal_sector`;
    `D:beal_band`;
    `g:real->real`;
    `&(tr_arith_fin_place_res_prime (k:K ring) v) pow m *
     kappa / &(tr_arith_fin_place_res_prime k v) pow
             (2 * beal_jets_budget_n b)`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  MP_TAC(ISPECL
    [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `beal_cut_full si`;
     `&0`;
     `\r. (g:real->real)
          (r / (kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
                        (2 * beal_jets_budget_n b)))`;
     `tr_arith_fin_place_res_prime (k:K ring) v`; `m:num`]
    BEAL_SM_VIEW_PULL_FINAL) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_FULL; BEAL_CUT_FULL_I; BEAL_CONE_UP_ZERO;
    BEAL_JETS_BUILD_RADIAL_STRIP] THEN
  SUBGOAL_THEN
    `(\r. (g:real->real)
          ((inv(&(tr_arith_fin_place_res_prime (k:K ring) v) pow m) * r) /
           (kappa / &(tr_arith_fin_place_res_prime k v) pow
                    (2 * beal_jets_budget_n b)))) =
     (\r. g (r / (&(tr_arith_fin_place_res_prime k v) pow m *
                  kappa / &(tr_arith_fin_place_res_prime k v) pow
                          (2 * beal_jets_budget_n b))))`
   SUBST1_TAC THENL
    [ASM_SMT_TAC[real_div; REAL_INV_MUL];
     DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_JETS_BASE_RING_GROUPS; BEAL_SM_R_FINITE;
    BEAL_SM_WIN; BEAL_JETS_TAP_HAS_TAP; beal_pc_val; RING_ADDITIVE_GROUP; RING_OF_NUM;
    BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP; GSYM BEAL_JETS_TAP_DEEP_PULL;
    BEAL_PC_B_PROBE_HAS_PULL; BEAL_SM_SHAPE_GROUPS; BEAL_JETS_TAP_DEEP_HEIGHTS;
    BEAL_JETS_BUILD_WMAP; BEAL_JETS_BUILD_FINAL_EQ]);;

let BEAL_JETS_TAP_DEEP_CEIL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si g t W x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        m <= beal_jets_budget_n b /\
        beal_jets_strip b g /\ beal_jets_strip_ceil g t /\
        beal_pc_world_has W
          (beal_pc_probe_tap (beal_sm_series Z) si
             (\z. ring_additive_group (beal_jets_build_t k v Z m z))
             (beal_cone_up t)) x
        ==> beal_pc_world_has W
              (beal_jets_build_project_heights Z
                 (kappa / &(tr_arith_fin_place_res_prime k v) pow
                          (2 * beal_jets_budget_n b))
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
                 (beal_jets_build_t k v Z m)
                 (beal_jets_build_wmap k v Z m) si g) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `kappa / &(tr_arith_fin_place_res_prime (k:K ring) v) pow
             (2 * beal_jets_budget_n b)`;
    `Beal_shape_witt (tr_arith_fin_place_res_prime (k:K ring) v) m`;
    `beal_jets_build_t (k:K ring) v (Z:beal_sm) m`;
    `beal_jets_build_wmap (k:K ring) v (Z:beal_sm) m`;
    `si:beal_sector`]
   BEAL_JETS_BUILD_PROJECT_TRACKS) THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_T; BEAL_JETS_BUILD_DEEP; BEAL_JETS_BUILD_TRACKS_CEIL;
    beal_pc_b_probe_ceil; BEAL_PC_PROBE_LE_IFF]);;
let BEAL_JETS_TAP_MOD_SUC = prove
 (`!p m x. x MOD (p EXP (m + 1)) =
           x MOD (p EXP m) + p EXP m * ((x DIV p EXP m) MOD p)`,
  ASM_SMT_TAC[EXP_ADD; MOD_MULT_MOD]);;

let BEAL_JETS_BUILD_DEEP_AT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (m:num) si W D t g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip b g /\ beal_jets_strip_flat g D t /\
        beal_pc_world_typed (beal_sm_series Z) W si x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        m <= beal_jets_budget_n b /\
        beal_pc_world_has W
          (beal_jets_build_project_heights Z
             (kappa / &(tr_arith_fin_place_res_prime k v) pow
                      (2 * beal_jets_budget_n b))
             (Beal_shape_witt (tr_arith_fin_place_res_prime k v) m)
             (beal_jets_build_t k v Z m)
             (beal_jets_build_wmap k v Z m) si g)
          (\z w. ring_of_num (beal_jets_build_t k v Z m z) (x z w))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t)
              (\z w. x z w MOD (tr_arith_fin_place_res_prime k v EXP m))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[EXP; MOD_1] THEN
    MATCH_MP_TAC BEAL_PC_WORLD_AT_CONST THEN
    ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_JETS_TAP_DEEP_HEIGHTS; BEAL_PC_B_PROBE_RAW;
      BEAL_PC_PROBE_NORMAL; beal_pc_world_has];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  REWRITE_TAC[ADD1] THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "top") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `m <= beal_jets_budget_n b` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `m + 1`; `si:beal_sector`; `g:real->real`] BEAL_JETS_TAP_DEEP_HEIGHTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_PC_B_PROBE_RAW) THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm))
                   (W:beal_sm_world)` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PC_PROBE_NORMAL; beal_pc_world_has]; ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_BUILD_DEEP_TRUNC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[BEAL_JETS_TAP_MOD_SUC] THEN
  MAP_EVERY (fun f -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `si:beal_sector`; `(vec 0):real^2`;
    `x:beal_sm_iota->beal_sm_samples->num`; f]
   BEAL_JETS_TAP_MAP))
   [`\(z:beal_sm_iota) (a:num). a MOD p EXP m`;
    `\(z:beal_sm_iota) (a:num). (&((a DIV p EXP m) MOD p)):int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has (W:beal_sm_world)
     (beal_jets_build_project_heights Z
        (kappa / &p pow (2 * beal_jets_budget_n b))
        (Beal_shape_witt p (m + 1))
        (beal_jets_build_t (k:K ring) v Z (m + 1))
        (beal_jets_build_wmap k v Z (m + 1)) si g)
     (\z w. ring_of_num (beal_jets_build_t k v (Z:beal_sm) (m + 1) z)
                        (x z w MOD p EXP m))`
  (LABEL_TAC "low") THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC BEAL_JETS_TAP_DEEP_CEIL THEN
    EXISTS_TAC `t:real` THEN
    ASM_SIMP_TAC[BEAL_JETS_TAP_HAS_TAP; BEAL_JETS_BASE_RING_GROUPS;
      BEAL_JETS_BUILD_T; beal_pc_val; RING_ADDITIVE_GROUP; RING_OF_NUM;
      BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP] THEN
    ASM_MESON_TAC[BEAL_JETS_STRIP_FLAT_CEIL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_world_at (beal_sm_series (Z:beal_sm))
      (W:beal_sm_world) (beal_cone_up t)
      (\z w. (&((x z w DIV p EXP m) MOD p)):int)`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
      `beal_cone_up t`;
      `\z (w:beal_sm_samples).
          (x:beal_sm_iota->beal_sm_samples->num) z w MOD
          p EXP m`;
      `\z (w:beal_sm_samples).
          (&(((x:beal_sm_iota->beal_sm_samples->num) z w DIV
              p EXP m) MOD p)):int`;
      `\(z:beal_sm_iota) (a:num) (c:int). a + p EXP m * num_of_int c`]
     BEAL_PC_WORLD_AT_MAP2) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_DEEP_DIGIT THEN MAP_EVERY EXISTS_TAC [`k:K ring`;
    `v:K->bool`; `kappa:real`; `b:beal_budget`; `m:num`; `si:beal_sector`;
    `D:beal_band`; `g:real->real`] THEN ASM_SIMP_TAC[NUM_OF_INT_OF_NUM;
      IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT; MOD_LT_EQ] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> b ==> a ==> c ==> d`]
   BEAL_PC_WORLD_HAS_SUB)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> USE_THEN "top" (fun hx -> USE_THEN "low" (fun hl ->
    MP_TAC(MATCH_MP th (CONJ hx hl))))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_pc_val_sub; FUN_EQ_THM; RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
  MP_TAC(ISPECL
   [`beal_jets_build_t (k:K ring) v (Z:beal_sm) (m + 1) z`;
    `p EXP (m + 1)`; `(x:beal_sm_iota->beal_sm_samples->num) z w`]
   BEAL_JETS_BUILD_CAST_MOD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_BUILD_T_CAST];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[BEAL_JETS_TAP_MOD_SUC; RING_OF_NUM_ADD; RING_OF_NUM_MUL;
              RING_OF_NUM_EXP] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add r (ring_add r a b) (ring_neg r a) = (b:A)`) THEN
  SIMP_TAC[RING_OF_NUM; RING_MUL; RING_POW]);;

let BEAL_JETS_BUILD_BASE_AT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b si W D t g f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip b g /\ beal_jets_strip_flat g D t /\
        (!z. ring_homomorphism
               (integer_mod_ring
                  (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b),
                beal_jets_build_t k v Z (beal_jets_budget_n b) z)
               (f z)) /\
        (!z w. x z w IN
               ring_carrier
                 (integer_mod_ring
                    (tr_arith_fin_place_res_prime k v EXP
                     beal_jets_budget_n b))) /\
        beal_pc_world_typed (beal_sm_series Z) W si x /\
        beal_pc_world_at (beal_sm_series Z) W (vec 0) x /\
        beal_pc_world_has W (beal_jets_build_base k v kappa Z b si g)
                            (\z w. f z (x z w))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_build_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  SUBGOAL_THEN
   `!z w. &0 <= (x:beal_sm_iota->beal_sm_samples->int) z w /\
          x z w < &(p EXP n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w. num_of_int ((x:beal_sm_iota->beal_sm_samples->int) z w) < p EXP n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_world (beal_sm_series (Z:beal_sm))
                   (W:beal_sm_world)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_TAP_DEEP_HEIGHTS; BEAL_PC_B_PROBE_RAW;
     BEAL_PC_PROBE_NORMAL; beal_pc_world_has];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = \z w. (\(z:beal_sm_iota) (a:num). (&a):int) z
              ((\z (w:beal_sm_samples).
                    num_of_int(x z w) MOD p EXP n) z w)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; MOD_LT; INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_AT_MAP THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["n"; "p"] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_DEEP_AT THEN
  MAP_EVERY EXISTS_TAC
   [`kappa:real`; `b:beal_budget`; `si:beal_sector`; `D:beal_band`;
    `g:real->real`] THEN
  ASM_SIMP_TAC[LE_REFL; BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP] THEN
   SUBGOAL_THEN
    `(\z (w:beal_sm_samples).
         ring_of_num (beal_jets_build_t (k:K ring) v (Z:beal_sm) n z)
                     (num_of_int (x z w))) =
     (\z w. (f:beal_sm_iota->int->idx) z (x z w))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
   ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; INTEGER_MOD_RING_OF_NUM;
     INT_REM_LT]);;

let BEAL_JETS_BUILD_CAP_LE_OF_INPUT = prove
 (`!(L:beal_series) si X Y P F' f.
        beal_pc_series L /\
        beal_pc_b_probe L si X P /\ beal_pc_b_probe L si Y F' /\
        (!i c. c IN group_carrier (X i) ==> f i c IN group_carrier (Y i)) /\
        (!W x. beal_pc_val (\i. group_carrier (X i)) x /\
               beal_pc_world_typed L W si x /\
               beal_pc_world_at L W (vec 0) x /\
               beal_pc_world_has W F' (\i w. f i (x i w))
               ==> beal_pc_world_has W P x)
        ==> beal_pc_b_probe_cap L si X P <= beal_pc_b_probe_cap L si Y F'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. FINITE (group_carrier (X i:(idx)group)) /\
                      ~(group_carrier (X i) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_GROUPS; beal_pc_groups; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
    `\i:I. group_carrier (X i:(idx)group)`; `f:I->idx->idx`;
    `F':beal_probe`] BEAL_PC_B_PROBE_COST_READ_LE)) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`;
    `\i:I. beal_cone_env_atom si (group_carrier (X i:(idx)group))`;
    `beal_pc_b_probe_read (L:beal_series) si X (\i. group_carrier (X i)) P
       (\i x. x)`;
    `beal_pc_b_probe_read (L:beal_series) si Y (\i. group_carrier (X i)) F' f`]
   BEAL_PC_READ_COST_MONO)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_B_PROBE_READ];
      ASM_SMT_TAC[BEAL_PC_B_PROBE_READ];
      ALL_TAC] THEN
    REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
    MAP_EVERY X_GEN_TAC [`W:(A,I)beal_pc_world`; `z:beal_val`] THEN
    DISCH_THEN(LABEL_TAC "sees") THEN
    MP_TAC(BETA_RULE(ISPECL
     [`L:beal_series`;
      `\i:I. beal_cone_env_atom si (group_carrier (X i:(idx)group))`;
      `beal_pc_b_probe_read (L:beal_series) si Y (\i. group_carrier (X i))
         F' f`; `W:(A,I)beal_pc_world`; `z:beal_val`]
     BEAL_PC_READ_NORMAL)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[beal_pc_world_sees; BEAL_PC_B_PROBE_READ];
      REWRITE_TAC[BEAL_CONE_ENV_ATOM] THEN STRIP_TAC] THEN
    REMOVE_THEN "sees" MP_TAC THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_SEES_READ; ETA_AX; BEAL_PC_WORLD_ASSIGNS_ATOM];
    DISCH_TAC] THEN
  ASM_SMT_TAC[beal_pc_series; BEAL_PC_B_PROBE_SCALE_LE; BEAL_ASYM_LE_TRANS;
    beal_asym_eq; BEAL_PC_B_PROBE_COST_READ_ID]);;

(* the heights of the ghost stage and their pull *)
let BEAL_JETS_TAP_HIGH_HEIGHTS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_q k v Z b z))
              (beal_jets_build_project_heights Z
                 (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                 Beal_shape_id
                 (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                 si g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_PROJECT_HEIGHTS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`] THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_Q; BEAL_JETS_BUILD_HIGH]);;
let BEAL_JETS_TAP_HIGH_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_pull (beal_sm_series Z) si
              (\z. ring_additive_group (beal_sm_r Z z))
              (\z. ring_additive_group (beal_jets_build_q k v Z b z))
              (beal_jets_build_project_heights Z
                 (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                 Beal_shape_id
                 (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                 si g)
              (beal_jets_build_mk k v Z b) =
            beal_sm_win Z si Beal_shape_id (&0)
              (\r. g (r / (kappa *
                           &(tr_arith_fin_place_res_prime k v) pow s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `b:beal_budget`;
    `kappa * &(tr_arith_fin_place_res_prime (k:K ring) v) pow s`;
    `Beal_shape_id`] BEAL_JETS_BUILD_PROJECT_PULL) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_Q; BEAL_JETS_BUILD_HIGH]);;

(* The ghost reading costs at least the normalized area *)
let BEAL_JETS_BUILD_LE_CAP_HIGH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) si D t g f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < kappa /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        s <= beal_jets_budget_shifts b /\
        beal_jets_period (tr_arith_fin_place_res_prime k v) D /\
        beal_jets_strip b g /\ beal_jets_strip_flat g D t /\
        (!z. ring_homomorphism
               (beal_jets_build_x k v Z b z,beal_jets_build_q k v Z b z)
               (f z))
        ==> beal_jets_strip_area g <=
            beal_pc_b_probe_cap (beal_sm_series Z) si
              (\z. ring_additive_group (beal_jets_build_x k v Z b z))
              (beal_pc_b_probe_pull (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_jets_build_x k v Z b z))
                 (\z. ring_additive_group (beal_jets_build_q k v Z b z))
                 (beal_jets_build_project_heights Z
                    (kappa * &(tr_arith_fin_place_res_prime k v) pow s)
                    Beal_shape_id
                    (beal_jets_build_q k v Z b) (beal_jets_build_mk k v Z b)
                    si g)
                 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_jets_strip_flat]) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `zp = beal_ix_ring (integer_mod_ring p)` THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier (integer_mod_ring p)) /\
    FINITE (ring_carrier (zp:(idx)ring)) /\
    CARD (ring_carrier (zp:(idx)ring)) = p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGER_MOD_RING; BEAL_IX_RING_FINITE; BEAL_IX_RING_CARRIER;
     CARD_INTEGER_MOD_RING; TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_area g =
    beal_pc_b_probe_cap (beal_sm_series (Z:beal_sm)) si
      (\z. ring_additive_group (zp:(idx)ring))
      (beal_pc_b_probe_tap (beal_sm_series Z) si (ring_additive_group zp) t)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_TAP; RING_ADDITIVE_GROUP;
     BEAL_JETS_STRIP_FLAT_AREA; BEAL_JETS_PERIOD_LEN; LIB_RLOG_POS; beal_pc_groups;
       ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_TAP_HIGH_HEIGHTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!z. group_homomorphism
           (ring_additive_group (beal_sm_r (Z:beal_sm) z),
            ring_additive_group (beal_jets_build_q (k:K ring) v Z b z))
           (beal_jets_build_mk k v Z b z)) /\
    (!z n. beal_jets_build_mk k v Z b z (ring_of_num (beal_sm_r Z z) n) =
           ring_of_num (beal_jets_build_q k v Z b z) n) /\
    (!z n. (f:beal_sm_iota->idx->idx) z
             (ring_of_num (beal_jets_build_x k v Z b z) n) =
           ring_of_num (beal_jets_build_q k v Z b z) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_MK; ring_epimorphism;
      GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_CAP_LE_OF_INPUT THEN
  EXISTS_TAC
   `\(z:beal_sm_iota) c.
       ring_of_num (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z)
         (num_of_int (beal_jets_ix_dec (integer_mod_ring p) c))` THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_TAP; BEAL_PC_B_PROBE_PULL;
    BEAL_PC_B_PROBE_HAS_PULL; BEAL_JETS_BASE_RING_GROUPS; BEAL_JETS_BUILD_X;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
    BEAL_PC_B_PROBE_RAW_TAP; BEAL_JETS_TAP_HAS_TAP; beal_pc_val;
    RING_ADDITIVE_GROUP; RING_OF_NUM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cone_up t`;
    `\z (w:beal_sm_samples).
        beal_jets_ix_dec (integer_mod_ring p)
          ((x:beal_sm_value) z w)`] BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_MESON_TAC[BEAL_JETS_IX_DEC]] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_DIGIT THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `b:beal_budget`; `si:beal_sector`;
    `D:beal_band`; `g:real->real`; `kappa * &p pow s`] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_TAP_HIGH_PULL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; REAL_LT_MUL; REAL_POW_LT;
    REAL_OF_NUM_LT; LT_NZ; BEAL_PC_B_PROBE_HAS_PULL;
    BEAL_JETS_BASE_RING_GROUPS; BEAL_SM_R_FINITE; BEAL_JETS_TAP_HAS_TAP;
    beal_pc_val; RING_ADDITIVE_GROUP; RING_OF_NUM; BEAL_PC_WORLD_TYPED_MAP;
    BEAL_PC_WORLD_AT_MAP; BEAL_JETS_IX_DEC]));;

type_invention_error := false;;
