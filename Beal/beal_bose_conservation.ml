(* ========================================================================= *)
(* The lower bound for the test price of additive labels whose range         *)
(* contains m residue-separated labels (by the Vandermonde rescue on the     *)
(* slices of words), hence the lower bound of the potential by the Bose cost *)
(* of the mass of the sector, the semicircle limit (conservation: along      *)
(* larger and larger sectors the potential tends to the Bose cost), positive *)
(* homogeneity, the curvature bound and the bound for the gap of a pullback. *)
(*                                                                           *)
(*   BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER  the lower bound for the test price  *)
(*   BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP    separated lab scalars have          *)
(*                                       separated chosen lifts of their     *)
(*                                       residues                            *)
(*   BEAL_LM_BOSE_IMPL_TENDS_TAIL        the Bose cost at the scores         *)
(*                                       beal_bose_seed_q p n * s tends to 0 *)
(*   BEAL_LM_BOSE_IMPL_POT_LOWER         the lower bound of the potential    *)
(*   BEAL_LM_BOSE_IMPL_TENDS_LOWER       the limit of that bound along the   *)
(*                                       sectors                             *)
(*   BEAL_LM_BOSE_IMPL_TENDS_POT         the semicircle limit                *)
(*   BEAL_LM_BOSE_IMPL_POT_SCALE_SMALL, _POT_SCALE                           *)
(*                                       positive homogeneity                *)
(*   BEAL_LM_BOSE_IMPL_POT_CURVATURE     the curvature bound                 *)
(*   BEAL_LM_BOSE_IMPL_TEST_PRICE_GAP    the gap of a pullback               *)
(* The file has no definition.                                               *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_radial_bounds.ml (the test price, the         *)
(* additive labels G, f with beal_pc_groups G and group_homomorphism (G i,   *)
(* ring_additive_group (beal_lm_r Lm i)) (f i), the letter \i. group_carrier *)
(* (G i)). Further:                                                          *)
(* - The m labels are x:(B)beal_lm_iota->idx->idx on ixnums m (the labels    *)
(*   of Beal/beal_bose_residue_labels.ml), with values in                    *)
(*   ring_carrier (beal_lm_r Lm i) at EVERY i (the requests on the slices of *)
(*   words read these labels, and the maps of readings are typed at all      *)
(*   indices); in BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP x is x:idx->B on          *)
(*   ixnums m. The range of f i is IMAGE (f i) (group_carrier (G i)); that   *)
(*   the labels are separated is !j k. j IN ixnums m /\ k IN ixnums m /\     *)
(*   ~(j = k) ==> ..; eventually is eventually .. beal_lm_u.                 *)
(* - Larger and larger sectors: the net                                      *)
(*   beal_nets_at_top (:beal_sector) beal_cone_sector_le, as in              *)
(*   Beal/beal_bose_angular.ml; the limit over the natural numbers is along  *)
(*   sequentially.                                                           *)
(* - BEAL_LM_BOSE_IMPL_TENDS_TAIL has the hypothesis prime p;                *)
(*   BEAL_LM_BOSE_IMPL_TENDS_LOWER does not mention a local model.           *)
(* Inputs: Beal/beal_bose_radial_bounds.ml, Beal/beal_bose_residue_labels.ml *)
(* (BEAL_LM_SEP_LIFT_RED, BEAL_LM_TEICH_MEM, BEAL_LM_TEICH_SEP),             *)
(* Beal/beal_bose_newton.ml (BEAL_BOSE_SLICE_RESCUE_SLICE),                  *)
(* Beal/beal_cone.ml (the cost laws).                                        *)
(* Two auxiliary lemmas: BEAL_BOSE_CONSERVATION_FSUP_BOT and                 *)
(* BEAL_BOSE_CONSERVATION_TAP_COST (the cost of a tap whose body is framed   *)
(* by the sum of bodies that realize bounded readings: the bound of the sup  *)
(* over the bottom reading by BEAL_PC_READ_UB_FINSET_SUP, of the tap over    *)
(* the sup by BEAL_PC_READ_REALIZES_UB). The proof of                        *)
(* BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER: BEAL_BOSE_SLICE_LOWER reduces the     *)
(* bound to the slices of words; on the slice of the words of length n and   *)
(* degree D as fresh letter the requests through the letters of the words    *)
(* are bounded over the bottom reading by the test price                     *)
(* (BEAL_LM_BOSE_IMPL_REQUEST_UB_OF_RANGE), their realizations frame the tap *)
(* of the words up to D * s (BEAL_BOSE_SLICE_RESCUE_SLICE), and              *)
(* BEAL_LM_BOSE_IMPL_COST_TAP evaluates the cost of the tap. The other nine  *)
(* theorems follow from it, the statements of                                *)
(* Beal/beal_bose_radial_bounds.ml and the files below                       *)
(* (Beal/beal_bose_angular.ml, Beal/beal_bose_residue_labels.ml,             *)
(* Beal/beal_bose_cost.ml, Beal/beal_bose_seed_basic.ml).                    *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_radial_bounds.ml";;
needs "Beal/beal_bose_residue_labels.ml";;
needs "Beal/beal_bose_newton.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The lower bound for the test price of additive labels whose range         *)
(* contains m residue-separated labels.                                      *)
(* ------------------------------------------------------------------------- *)

(* An auxiliary fact: the finite sup of bottom readings is the bottom        *)
(* reading.                                                                  *)
let BEAL_BOSE_CONSERVATION_FSUP_BOT = prove
 (`!(L:beal_series) A (d:K->bool).
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d
        ==> beal_pc_read_fsup L A d (\j. beal_pc_read_bot L A) =
            beal_pc_read_bot L A`,
  ASM_SMT_TAC[BEAL_PC_READ_LE_ANTISYM; BEAL_PC_READ_FSUP_LE; BEAL_PC_READ_BOT;
    BEAL_PC_READ_BOT_LE; BEAL_PC_READ_FSUP]);;

(* The cost of a tap is at most CARD d * t + e when the body of the tap is   *)
(* framed up to e by the sum of bodies that realize d readings, each bounded *)
(* by t over the bottom reading.                                             *)
let BEAL_BOSE_CONSERVATION_TAP_COST = prove
 (`!(L:beal_series) A (d:K->bool) R b a (f:I->idx->V) t e.
        beal_pc_series L /\ beal_pc_envs A /\ FINITE d /\
        (!j. j IN d
             ==> beal_pc_read L A (R j) /\
                 beal_pc_read_realizes L A (R j) (b j) /\
                 beal_pc_read_ub L A (R j) (beal_pc_read_bot L A) (\i. t)) /\
        (!j i. j IN d
               ==> beal_cone_body (SND L i) (beal_cone_env_carrier (A i))
                     (b j i)) /\
        eventually
         (\i. beal_cone_body_frame_le (SND L i) (beal_cone_env_carrier (A i))
                (beal_cone_body_tap (SND L i) (beal_cone_env_carrier (A i))
                   a (f i))
                (beal_cone_body_sum (SND L i) (beal_cone_env_carrier (A i))
                   d (\j. b j i))
                e)
         (FST L)
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L A (beal_pc_read_tap L A a f))
              (\i. &(CARD d) * t + e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. beal_cone_price_model (SND (L:beal_series) i)) /\
    (!i. FINITE (beal_cone_env_carrier ((A:I->beal_env) i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_pc_series; beal_pc_envs]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_ub (L:beal_series) A (beal_pc_read_tap L A a (f:I->idx->V))
      (beal_pc_read_bot L A) (\i. e + &(CARD(d:K->bool)) * t)`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_TRANS THEN
    EXISTS_TAC `beal_pc_read_fsup (L:beal_series) A (d:K->bool) R` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PC_READ_REALIZES_UB THEN
      MAP_EVERY EXISTS_TAC
       [`\i:I. beal_cone_body_tap (SND (L:beal_series) i)
                 (beal_cone_env_carrier (A i)) a ((f:I->idx->V) i)`;
        `\i:I. beal_cone_body_sum (SND (L:beal_series) i)
                 (beal_cone_env_carrier (A i)) (d:K->bool) (\j. b j i)`] THEN
      ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_PC_READ_FSUP; BEAL_CONE_BODY_TAP;
                   BEAL_CONE_BODY_SUM; BEAL_PC_READ_REALIZES_TAP;
                   BEAL_PC_READ_REALIZES_FINSET_SUP];
      MP_TAC(ISPECL
       [`L:beal_series`; `A:I->beal_env`; `d:K->bool`; `R:K->beal_probe`;
        `\j:K. beal_pc_read_bot (L:beal_series) A`; `\(j:K) (i:I). t:real`]
       BEAL_PC_READ_UB_FINSET_SUP) THEN
      ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_BOSE_CONSERVATION_FSUP_BOT;
                   SUM_CONST]];
    DISCH_THEN(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COST)) THEN
    ASM_SIMP_TAC[BEAL_PC_READ_TAP; BEAL_PC_READ_BOT] THEN
    MP_TAC(SPEC_ALL BEAL_PC_READ_COST_BOT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER = prove
 (`!p (Lm:beal_lm) si G f (m:num) x h s.
        beal_lm_local_model p Lm /\ beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i)) /\
        (!i j. j IN ixnums m ==> x i j IN ring_carrier (beal_lm_r Lm i)) /\
        eventually
         (\i. !j. j IN ixnums m
                  ==> x i j IN IMAGE (f i) (group_carrier (G i)))
         beal_lm_u /\
        eventually
         (\i. !j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k)
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (beal_lm_lift Lm i (x i j))
                             (beal_lm_lift Lm i (x i k))) = &1)
         beal_lm_u /\
        0 < m /\ &0 < h /\ &0 < s
        ==> beal_bose_cost (beal_cone_sector_mass si * h) s -
            beal_bose_cost (beal_cone_sector_mass si * h) (&m * s) <=
            beal_lm_bose_impl_test_price Lm si
              (\i. group_carrier (G i)) f h s`,
  REPEAT GEN_TAC THEN INTRO_TAC "lm grp hom xr img sep mpos hpos spos" THEN
  MATCH_MP_TAC BEAL_BOSE_SLICE_LOWER THEN
  ASM_SIMP_TAC[REAL_LT_MUL; BEAL_CONE_SECTOR_MASS_POS] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_SLICE_SLICE_BOUND) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  (* the fresh letter: the slice of the words of length n and degree D *)
  ABBREV_TAC `Sl = beal_bose_slice_slice m n D` THEN
  SUBGOAL_THEN `FINITE (Sl:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Sl" THEN REWRITE_TAC[BEAL_BOSE_SLICE_SLICE_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:idx) (j:num). z IN Sl /\ j < n
                      ==> ixapp {i | i < n} z j IN ixnums m`
  ASSUME_TAC THENL
   [EXPAND_TAC "Sl" THEN
    REWRITE_TAC[beal_bose_slice_slice; IN_ELIM_THM; TR_BASIC_IN_IXNUMS] THEN
    MESON_TAC[BEAL_BOSE_SLICE_WORD_COORD];
    ALL_TAC] THEN
  (* the tap of the words is bounded by the requests through the letters of  *)
  (* the words, which are realized by the power legs of the scaled lifts     *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (Sl:idx->bool)`;
    `{j:num | j < n}`;
    `\j:num. beal_lm_bose_impl_request (Lm:beal_lm) si (\i. Sl)
               (\i w. x i (ixapp {i:num | i < n} w j)) h s`;
    `\(j:num) (i:(B)beal_lm_iota).
        beal_cone_leg_at_site (beal_lm_pm (Lm:beal_lm)) (Sl:idx->bool)
          (beal_cone_leg_power (beal_lm_pm Lm) Sl
             (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm))
                    (beal_cone_pm_scl (beal_lm_pm Lm) s)
                    (beal_lm_lift Lm i
                       (x i (ixapp {i:num | i < n} z j)))))
          (beal_cone_up h)`;
    `beal_cone_up h`; `\(i:(B)beal_lm_iota) (x:idx). x`;
    `beal_lm_bose_impl_test_price (Lm:beal_lm) si
       (\i. group_carrier (G i)) f h s`;
    `&D * s`]
   BEAL_BOSE_CONSERVATION_TAP_COST) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; BEAL_PC_ENVS_ATOM;
               FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM;
               BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REQUEST];
        MP_TAC(ISPECL
         [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `beal_cone_up h`; `s:real`;
          `\i:(B)beal_lm_iota. beal_cone_env_atom si (Sl:idx->bool)`;
          `\(i:(B)beal_lm_iota) (w:idx).
              (x:(B)beal_lm_iota->idx->idx) i
                (ixapp {i:num | i < n} w (j:num))`]
         BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_CONE_ENV_ATOM; BEAL_PC_ENVS_ATOM;
                     BEAL_LM_BOSE_IMPL_ETYPE; beal_lm_bose_impl_request;
                     beal_lm_bose_impl_radial_ask];
        MATCH_MP_TAC BEAL_LM_BOSE_IMPL_REQUEST_UB_OF_RANGE THEN
        EXISTS_TAC `p:num` THEN ASM_SMT_TAC[EVENTUALLY_MONO]];
      (* the Vandermonde rescue on the slice *)
      REMOVE_THEN "sep" MP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`beal_lm_pm (Lm:beal_lm)`; `m:num`; `n:num`; `beal_cone_up h`;
        `s:real`; `beal_cone_pm_scl (beal_lm_pm (Lm:beal_lm)) s`;
        `\j:idx. beal_lm_lift (Lm:beal_lm) (i:(B)beal_lm_iota)
                   ((x:(B)beal_lm_iota->idx->idx) i j)`; `D:num`]
       BEAL_BOSE_SLICE_RESCUE_SLICE) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_CONE_PM_SCL; BEAL_CONE_PM_AV_SCL] THEN
      ASM_SMT_TAC[BEAL_BOSE_LAWS_SUPPORT_LIFT_INT]];
    DISCH_TAC] THEN
  (* the cost of the tap *)
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Sl:idx->bool`;
                 `h:real`] BEAL_LM_BOSE_IMPL_COST_TAP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `lib_rlog(&(CARD(Sl:idx->bool))) = log(&(CARD Sl))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIB_RLOG_POS; CARD_EQ_0];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* Separated lab scalars have separated chosen lifts of their residues *)
let BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP = prove
 (`!p (Lm:beal_lm) (m:num) x.
        beal_lm_local_model p Lm /\
        (!j. j IN ixnums m ==> x j IN beal_lm_o Lm) /\
        (!j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k)
               ==> beal_cone_pm_av (beal_lm_pm Lm)
                     (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) (x j) (x k)) = &1)
        ==> eventually
             (\i. !j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k)
                        ==> beal_cone_pm_av (beal_lm_pm Lm)
                              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                 (beal_lm_lift Lm i (beal_lm_red Lm i (x j)))
                                 (beal_lm_lift Lm i (beal_lm_red Lm i (x k)))) =
                            &1)
             beal_lm_u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_u:((B)beal_lm_iota)net`;
    `\(j:idx) (i:(B)beal_lm_iota). (x:idx->B) j IN beal_lm_s (Lm:beal_lm) i`;
    `ixnums m`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXNUMS; BEAL_LM_EVENTUALLY_MEM_S] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_SEP_LIFT_RED]);;

let BEAL_LM_BOSE_IMPL_TENDS_TAIL = prove
 (`!p d s.
        prime p /\ &0 < s
        ==> ((\n:num. beal_bose_cost d (&(beal_bose_seed_q p n) * s)) ---> &0)
            sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `d:real` BEAL_BOSE_COST_TENDSTO_AT_TOP) THEN
  REWRITE_TAC[tendsto_real; EVENTUALLY_AT_POSINFINITY;
              EVENTUALLY_SEQUENTIALLY; real_ge] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_BOSE_SEED_TENDS_Q) THEN
  REWRITE_TAC[lib_tendsto; EVENTUALLY_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `\k:num. b <= &k * s`) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `b / s:real` REAL_ARCH_SIMPLE) THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN ASM_MESON_TAC[]]);;

let BEAL_LM_BOSE_IMPL_POT_LOWER = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 < h /\ &0 < s
        ==> beal_bose_cost (beal_cone_sector_mass si * h) s <=
            beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_HAS_QBAR) THEN
  DISCH_THEN(X_CHOOSE_TAC `emb:complex->B`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_BOSE_IMPL_TEST_PRICE_ID; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND) THEN
  EXISTS_TAC
   `\n:num. beal_bose_cost (beal_cone_sector_mass si * h) s -
            beal_bose_cost (beal_cone_sector_mass si * h)
                           (&(beal_bose_seed_q p n) * s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_SUB_RZERO] THEN
    ASM_SIMP_TAC[REALLIM_SUB; REALLIM_CONST; BEAL_LM_BOSE_IMPL_TENDS_TAIL];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\(i:(B)beal_lm_iota) (x:idx). x`; `beal_bose_seed_q p n`;
    `\(i:(B)beal_lm_iota) (j:idx).
        beal_lm_red (Lm:beal_lm) i
          ((emb:complex->B) (beal_bose_seed_teich algebraic_numbers p n j))`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM_ID; IMAGE_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_RED];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_MESON_TAC[BEAL_LM_RED];
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_EVENTUALLY_SEP; BEAL_LM_TEICH_MEM;
      ALGEBRAICALLY_CLOSED_FIELD_ALGEBRAIC_NUMBERS; RING_CHAR_ALGEBRAIC_NUMBERS;
      BEAL_LM_TEICH_SEP];
    ASM_SMT_TAC[BEAL_BOSE_SEED_Q_NE_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The semicircle limit: conservation. Homogeneity and curvature.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_TENDS_LOWER = prove
 (`!h s. &0 < h /\ &0 < s
         ==> ((\si. beal_bose_cost (beal_cone_sector_mass si * h) s) --->
              beal_bose_cost h s)
             (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_TENDSTO_BOSE_COST THEN
  ASM_SMT_TAC[REALLIM_CONST; REALLIM_RMUL; BEAL_LM_BOSE_IMPL_TENDS_MASS]);;

(* Semicircle limit, conservation *)
let BEAL_LM_BOSE_IMPL_TENDS_POT = prove
 (`!p (Lm:beal_lm) h s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> ((\si. beal_lm_pot Lm si h s) ---> beal_bose_cost h s)
            (beal_nets_at_top (:beal_sector) beal_cone_sector_le)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `h <= &0` THENL
   [ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONPOS; BEAL_LM_BOSE_IMPL_POT_OF_NONPOS;
      REALLIM_CONST];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TENDS_LOWER; tendsto_real; EVENTUALLY_MONO;
    BEAL_LM_BOSE_IMPL_POT_LOWER; BEAL_LM_BOSE_IMPL_POT_LE]);;

let BEAL_LM_BOSE_IMPL_POT_SCALE_SMALL = prove
 (`!p (Lm:beal_lm) si h s t.
        beal_lm_local_model p Lm /\ &0 < s /\ &0 < t /\ t <= &1
        ==> beal_lm_pot Lm si (t * h) (t * s) = t * beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ b - a <= &0 ==> a = b`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_POT_SCALE_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\sj. t * beal_lm_pot (Lm:beal_lm) sj h s -
          beal_lm_pot Lm sj (t * h) (t * s)`;
    `\sj. t * beal_lm_pot (Lm:beal_lm) sj h s -
          beal_lm_pot Lm sj (t * h) (t * s)`;
    `&0`; `si:beal_sector`] BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `t * h:real`; `t * s:real`]
      BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    ASM_SMT_TAC[beal_lm_bose_impl_angular; REAL_LT_MUL];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_POT_SCALE_LE];
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_TENDS_POT) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `t * h:real`; `t * s:real`]
      BEAL_LM_BOSE_IMPL_TENDS_POT) THEN
    ASM_SIMP_TAC[BEAL_BOSE_COST_SCALE; REAL_LT_IMP_LE; REAL_LT_MUL] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      MP_TAC(MATCH_MP REALLIM_SUB
       (CONJ (SPEC `t:real` (MATCH_MP REALLIM_LMUL th2)) th1)))) THEN
    REWRITE_TAC[REAL_SUB_REFL]]);;

(* Positive homogeneity *)
let BEAL_LM_BOSE_IMPL_POT_SCALE = prove
 (`!p (Lm:beal_lm) si h s t.
        beal_lm_local_model p Lm /\ &0 < s /\ &0 < t
        ==> beal_lm_pot Lm si (t * h) (t * s) = t * beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t <= &1` THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_POT_SCALE_SMALL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `t * h:real`;
                 `t * s:real`; `inv t:real`]
    BEAL_LM_BOSE_IMPL_POT_SCALE_SMALL) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV_EQ] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv t * t * h = h /\ inv t * t * s = s`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

(* Curvature is dominated by total curvature *)
let BEAL_LM_BOSE_IMPL_POT_CURVATURE = prove
 (`!p (Lm:beal_lm) si h k s t.
        beal_lm_local_model p Lm /\ &0 < s /\ &0 <= t /\ t <= &1
        ==> (&1 - t) * beal_lm_pot Lm si h s + t * beal_lm_pot Lm si k s -
            beal_lm_pot Lm si ((&1 - t) * h + t * k) s <=
            (&1 - t) * beal_bose_cost h s + t * beal_bose_cost k s -
            beal_bose_cost ((&1 - t) * h + t * k) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\sj. (&1 - t) * beal_lm_pot (Lm:beal_lm) sj h s +
          t * beal_lm_pot Lm sj k s -
          beal_lm_pot Lm sj ((&1 - t) * h + t * k) s`;
    `\sj. (&1 - t) * beal_lm_pot (Lm:beal_lm) sj h s +
          t * beal_lm_pot Lm sj k s -
          beal_lm_pot Lm sj ((&1 - t) * h + t * k) s`;
    `(&1 - t) * beal_bose_cost h s + t * beal_bose_cost k s -
     beal_bose_cost ((&1 - t) * h + t * k) s`;
    `si:beal_sector`] BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `k:real`; `s:real`]
      BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `(&1 - t) * h + t * k:real`;
                   `s:real`] BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    ASM_SMT_TAC[beal_lm_bose_impl_angular];
    X_GEN_TAC `sj:beal_sector` THEN
    MATCH_MP_TAC(REAL_ARITH `c <= a + b ==> &0 <= a + b - c`) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_POT_CONVEX];
    REPEAT(MATCH_MP_TAC REALLIM_ADD ORELSE MATCH_MP_TAC REALLIM_SUB ORELSE
           CONJ_TAC ORELSE MATCH_MP_TAC REALLIM_LMUL) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TENDS_POT]]);;

(* Bound for the gap of a pullback containing distinct residue labels *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_GAP = prove
 (`!p (Lm:beal_lm) si G f (m:num) x h s.
        beal_lm_local_model p Lm /\ beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i)) /\
        (!i j. j IN ixnums m ==> x i j IN ring_carrier (beal_lm_r Lm i)) /\
        eventually
         (\i. !j. j IN ixnums m
                  ==> x i j IN IMAGE (f i) (group_carrier (G i)))
         beal_lm_u /\
        eventually
         (\i. !j k. j IN ixnums m /\ k IN ixnums m /\ ~(j = k)
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (beal_lm_lift Lm i (x i j))
                             (beal_lm_lift Lm i (x i k))) = &1)
         beal_lm_u /\
        0 < m /\ &0 < h /\ &0 < s
        ==> beal_lm_pot Lm si h s -
            beal_lm_bose_impl_test_price Lm si
              (\i. group_carrier (G i)) f h s <=
            beal_bose_cost h (&m * s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ADDITIVE_LABELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\sj. beal_lm_pot (Lm:beal_lm) sj h s -
          beal_lm_bose_impl_test_price Lm sj
            (\i. group_carrier (G i)) f h s`;
    `\sj. beal_lm_pot (Lm:beal_lm) sj h s -
          (beal_bose_cost (beal_cone_sector_mass sj * h) s -
           beal_bose_cost (beal_cone_sector_mass sj * h) (&m * s))`;
    `beal_bose_cost h (&m * s)`;
    `si:beal_sector`] BEAL_LM_BOSE_IMPL_ANGULAR_LE_OF_TENDSTO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ANGULAR_POT) THEN
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ANGULAR_TEST_PRICE) THEN
    ASM_SMT_TAC[beal_lm_bose_impl_angular];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_LE];
    X_GEN_TAC `sj:beal_sector` THEN
    MATCH_MP_TAC(REAL_ARITH `c <= b ==> a - b <= a - c`) THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_TEST_PRICE_LOWER THEN
    ASM_SMT_TAC[];
    SUBST1_TAC(REAL_ARITH
     `beal_bose_cost h (&m * s) =
      beal_bose_cost h s - (beal_bose_cost h s - beal_bose_cost h (&m * s))`) THEN
    REPEAT(MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TENDS_POT; BEAL_LM_BOSE_IMPL_TENDS_LOWER;
      REAL_LT_MUL; REAL_OF_NUM_LT]]);;

type_invention_error := false;;
