(* ========================================================================= *)
(* The radial query of a local model (the scalar query at floor 0 and site   *)
(* up h), its readings on a fresh letter (requests) and their cost (the test *)
(* price); the potential beal_lm_pot Lm si h s is the length of the radial   *)
(* query (BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK), it is bounded by the Bose cost  *)
(* (_POT_LE), nonnegative (_POT_NONNEG), antitone in the score (_POT_ANTI),  *)
(* convex in the height (_POT_CONVEX), subhomogeneous along rays             *)
(* (_POT_SCALE_LE) and additive in the sector (_ANGULAR_POT,                 *)
(* _PARTITION_POT).                                                          *)
(*                                                                           *)
(*   beal_lm_bose_impl_radial_ask Lm si h s                                  *)
(*       the radial query beal_lm_ask Lm si (vec 0) (beal_cone_up h) s (not  *)
(*       the predicate beal_lm_bose_impl_radial of                           *)
(*       Beal/beal_bose_regular.ml)                                          *)
(*   beal_lm_bose_impl_request Lm si X f h s                                 *)
(*       the request: the radial query read on a fresh letter of the family  *)
(*       X through the labels f                                              *)
(*   beal_lm_bose_impl_test_price Lm si X f h s                              *)
(*       the test price: the standard part of the cost of the request        *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_query.ml and Beal/beal_bose.ml (the series    *)
(* beal_lm_series Lm, the groups \i. ring_additive_group (beal_lm_r Lm i) of *)
(* the scalar query, beal_asym_eq, beal_asym_le beal_lm_u between            *)
(* representatives, a constant c is \i. c). Further:                         *)
(* - The fresh letter is a family X:(B)beal_lm_iota->idx->bool with          *)
(*   !i. FINITE (X i) /\ ~(X i = {}); a request is a reading on the atom     *)
(*   environments \i. beal_cone_env_atom si (X i) (their carriers are the    *)
(*   X i: BEAL_CONE_ENV_ATOM, BEAL_PC_ENVS_ATOM). The labels are             *)
(*   f:(B)beal_lm_iota->idx->idx with                                        *)
(*   f i z IN ring_carrier (beal_lm_r Lm i) for z IN X i at every i (the     *)
(*   maps of readings are typed at all indices, as in Beal/beal_bose.ml).    *)
(* - beal_lm_bose_impl_request and beal_lm_bose_impl_test_price take the     *)
(*   sector and then the family X after Lm, as beal_lm_bose_impl_test and    *)
(*   the constants of the probe calculus do, then f, h, s. The test price is *)
(*   beal_asym_st beal_lm_u of the representative of the cost (invariant     *)
(*   under beal_asym_eq: BEAL_ASYM_ST_CONG), as beal_lm_pot.                 *)
(* - beal_lm_bose_impl_radial_ask and beal_lm_bose_impl_request are          *)
(*   abbreviations: REWRITE_TAC with the two definitions gives the form      *)
(*   (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s) read through f, as in    *)
(*   the laws on the scalar query (BEAL_LM_BOSE_LAWS_CAP_ASK, _ASK_SEED).    *)
(* - BEAL_LM_BOSE_IMPL_TEST_PRICE_ID: the letter is                          *)
(*   X = \i. ring_carrier (beal_lm_r Lm i), and the labels are \i x. x.      *)
(* - The additive labels. A family of finite abelian groups is               *)
(*   G:(B)beal_lm_iota->(idx)group with beal_pc_groups G, and additive       *)
(*   labels are f with                                                       *)
(*   group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i) at  *)
(*   every i; the letter of their test price is \i. group_carrier (G i);     *)
(*   the range of f i is IMAGE (f i) (group_carrier (G i)).                  *)
(* - Sectors: the order is beal_cone_sector_le sj si; additivity under       *)
(*   splitting is beal_lm_bose_impl_angular of Beal/beal_bose_angular.ml; a  *)
(*   partition of si is ps with beal_cone_sector_partition si ps, and the    *)
(*   sum over it is sum ps.                                                  *)
(* - BEAL_LM_BOSE_IMPL_COST_TAP: the letter is a finite nonempty set         *)
(*   Y:idx->bool; the logarithm of its cardinality is lib_rlog(&(CARD Y))    *)
(*   (as BEAL_PC_READ_COST_TAP_ATOM).                                        *)
(* - The file needs Beal/beal_cone.ml (the cost laws).                       *)
(* - Typing is explicit, as described: the hypotheses on X, f, G stand in    *)
(*   every statement that mentions a request or a test price.                *)
(* Typing theorems: BEAL_LM_BOSE_IMPL_RADIAL_ASK (the radial query is a      *)
(* probe), BEAL_LM_BOSE_IMPL_REQUEST (a request is a reading on the atom     *)
(* environments), BEAL_LM_BOSE_IMPL_ADDITIVE_LABELS (additive labels on the  *)
(* letter \i. group_carrier (G i) satisfy the two typing hypotheses of the   *)
(* statements about requests and test prices).                               *)
(* Inputs: Beal/beal_bose_laws.ml, Beal/beal_bose_angular.ml,                *)
(* Beal/beal_cone.ml (the laws BEAL_CONE_COSTS_...).                         *)
(* Six auxiliary lemmas: BEAL_BOSE_RADIAL_BOUNDS_DIST_UP, _LIFT, _CONST_LE,  *)
(* _COST_LE (the cost of a reading that is realized by a body which the tap  *)
(* at the origin frames), _COST_INTERP (the cost of a request is convex      *)
(* along segments of heights and scores: the common argument of              *)
(* _TEST_PRICE_SCALE_LE and _POT_CONVEX) and _ANGULAR_LEN (the standard part *)
(* of the length of probes that restrict to one another is additive in the   *)
(* sector: the common argument of _ANGULAR_POT and _ANGULAR_TEST_PRICE). The *)
(* proofs use the public laws of the probe calculus and the statements of    *)
(* the files below.                                                          *)
(* BEAL_LM_BOSE_IMPL_LEN_LE: the test of the radial query is realized by the *)
(* tap at the origin plus the power leg of the scaled lifts at up h          *)
(* (BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT,                                     *)
(* BEAL_PC_READ_REALIZES_ADD_TAP_ZERO), and BEAL_CONE_BODY_WIRE_POWER bounds *)
(* it over the tap by the Bose cost.                                         *)
(* BEAL_LM_BOSE_IMPL_REQUEST_UB_OF_RANGE: the preimages of the labels under  *)
(* f are chosen by @ at every index (the neutral element where there is      *)
(* none, so that they are typed everywhere), then BEAL_PC_PROBE_READ_CONGR,  *)
(* BEAL_LM_BOSE_IMPL_READ_PULL, BEAL_LM_BOSE_IMPL_LEN_PULL.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_laws.ml";;
needs "Beal/beal_bose_angular.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The radial query: the scalar query at floor 0 and site up h               *)
let beal_lm_bose_impl_radial_ask = new_definition
 `beal_lm_bose_impl_radial_ask (Lm:beal_lm) (si:beal_sector) (h:real)
                               (s:real) =
    beal_lm_ask Lm si (vec 0) (beal_cone_up h) s`;;

(* A request: the radial query read on a fresh letter of the family X        *)
(* through the labels f                                                      *)
let beal_lm_bose_impl_request = new_definition
 `beal_lm_bose_impl_request (Lm:beal_lm) (si:beal_sector)
                            (X:(B)beal_lm_iota->idx->bool)
                            (f:(B)beal_lm_iota->idx->idx) (h:real) (s:real) =
    beal_pc_probe_read (beal_lm_series Lm) si
      (\i. ring_additive_group (beal_lm_r Lm i))
      (\i. beal_cone_env_atom si (X i))
      (beal_lm_bose_impl_radial_ask Lm si h s) f`;;

(* The test price: cost of querying on a particular fresh letter *)
let beal_lm_bose_impl_test_price = new_definition
 `beal_lm_bose_impl_test_price (Lm:beal_lm) (si:beal_sector)
                               (X:(B)beal_lm_iota->idx->bool)
                               (f:(B)beal_lm_iota->idx->idx) (h:real)
                               (s:real) =
    beal_asym_st (beal_lm_u:((B)beal_lm_iota)net)
      (beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
         (beal_lm_bose_impl_request Lm si X f h s))`;;

(* ------------------------------------------------------------------------- *)
(* Typing.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* the radial query is a probe *)
let BEAL_LM_BOSE_IMPL_RADIAL_ASK = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm
        ==> beal_pc_probe (beal_lm_series Lm) si
              (\i. ring_additive_group (beal_lm_r Lm i))
              (beal_lm_bose_impl_radial_ask Lm si h s)`,
  REWRITE_TAC[beal_lm_bose_impl_radial_ask; BEAL_LM_ASK]);;

(* a request is a reading on the atom environments *)
let BEAL_LM_BOSE_IMPL_REQUEST = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i))
        ==> beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
              (beal_lm_bose_impl_request Lm si X f h s)`,
  ASM_SMT_TAC[beal_lm_bose_impl_request; BEAL_PC_PROBE_READ; BEAL_PC_ENVS_ATOM;
    BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_LM_BOSE_IMPL_RADIAL_ASK]);;

(* additive labels on the letter of a family of finite abelian groups are    *)
(* labels: the two typing hypotheses of the statements about requests and    *)
(* test prices, at the letter \i. group_carrier (G i)                        *)
let BEAL_LM_BOSE_IMPL_ADDITIVE_LABELS = prove
 (`!(Lm:beal_lm) G f.
        beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i))
        ==> (!i. FINITE (group_carrier (G i)) /\
                 ~(group_carrier (G i) = {})) /\
            (!i z. z IN group_carrier (G i)
                   ==> f i z IN ring_carrier (beal_lm_r Lm i))`,
  ASM_SMT_TAC[beal_pc_groups; GROUP_CARRIER_NONEMPTY; GROUP_HOMOMORPHISM_IN_CARRIER;
    RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The radial query below the horizon; the bound by the Bose cost; the       *)
(* potential is its length.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RADIAL_ASK_OF_NONPOS = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ h <= &0 /\ &0 <= s
        ==> beal_lm_bose_impl_radial_ask Lm si h s =
            beal_pc_probe_tap (beal_lm_series Lm) si
              (\i. ring_additive_group (beal_lm_r Lm i)) (vec 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  REWRITE_TAC[beal_lm_bose_impl_radial_ask] THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_ASK_GROUPS; BEAL_PC_PROBE_LE_TRANS;
    BEAL_LM_BOSE_IMPL_QUERY_LE_TAPS; beal_lm_ask; BEAL_LM_ASK_GROUPS_EQ;
    BEAL_PC_PROBE_SUP_LE; BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO;
    BEAL_LM_BOSE_IMPL_TAP_LE_ASK]);;

let BEAL_LM_BOSE_IMPL_REQUEST_OF_NONPOS = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        h <= &0 /\ &0 <= s
        ==> beal_lm_bose_impl_request Lm si X f h s =
            beal_pc_read_bot (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))`,
  ASM_SIMP_TAC[beal_lm_bose_impl_request; BEAL_LM_BOSE_IMPL_RADIAL_ASK_OF_NONPOS;
    BEAL_LM_SERIES; BEAL_LM_ASK_GROUPS; BEAL_PC_ENVS_ATOM; BEAL_PC_PROBE_READ_TAP;
    BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_LM_BOSE_IMPL_ETYPE;
    BEAL_PC_READ_TAP_ZERO]);;

(* Three auxiliary facts: the distance from the origin to the site up h, the *)
(* chosen lifts are elements of the lab field, and a real inequality follows *)
(* from the asymptotic inequality of the two constants along beal_lm_u.      *)
let BEAL_BOSE_RADIAL_BOUNDS_DIST_UP = prove
 (`!h. &0 <= h ==> dist(vec 0:real^2,beal_cone_up h) = h`,
  ASM_SMT_TAC[DIST_0; beal_cone_up; vector_norm; DOT_2; VECTOR_2; REAL_MUL_LZERO;
    REAL_ADD_LID; REAL_POW_2; POW_2_SQRT_ABS]);;

let BEAL_BOSE_RADIAL_BOUNDS_LIFT = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> beal_lm_lift Lm i x IN
            ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm))`,
  ASM_SMT_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_S_SUBRING; subring_of]);;

let BEAL_BOSE_RADIAL_BOUNDS_CONST_LE = prove
 (`!a b. beal_asym_le (beal_lm_u:((B)beal_lm_iota)net) (\i. a) (\i. b)
         ==> a <= b`,
  SIMP_TAC[BEAL_ASYM_CONST_LE; BEAL_LM_U]);;

(* A reading costs at most e when it is realized by a body that, with the    *)
(* tap at the origin added, is framed by that tap up to e.                   *)
let BEAL_BOSE_RADIAL_BOUNDS_COST_LE = prove
 (`!(L:beal_series) A R b (f:I->idx->V) e.
        beal_pc_read_realizes L A R b /\
        beal_pc_series L /\ beal_pc_envs A /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        eventually
         (\i. beal_cone_body_frame_le (SND L i) (beal_cone_env_carrier (A i))
                (beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                   (beal_cone_body_tap (SND L i) (beal_cone_env_carrier (A i))
                      (vec 0) (f i))
                   (b i))
                (beal_cone_body_tap (SND L i) (beal_cone_env_carrier (A i))
                   (vec 0) (f i))
                e)
         (FST L)
        ==> beal_asym_le (FST L) (beal_pc_read_cost L A R) (\i. e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_read_ub (L:beal_series) A R (beal_pc_read_bot L A) (\i:I. e)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `f:I->idx->V`]
      BEAL_PC_READ_TAP_ZERO) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC BEAL_PC_READ_REALIZES_UB THEN
    ASM_SMT_TAC[BEAL_PC_READ_TAP; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_ADD;
      BEAL_PC_READ_REALIZES_TAP; BEAL_PC_READ_REALIZES_ADD_TAP_ZERO; beal_pc_series;
        beal_pc_envs];
    DISCH_THEN(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COST)) THEN
    ASM_SIMP_TAC[BEAL_PC_READ_BOT] THEN
    MP_TAC(SPEC_ALL BEAL_PC_READ_COST_BOT) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_LM_BOSE_IMPL_LEN_LE = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> beal_asym_le beal_lm_u
              (beal_pc_probe_len (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_bose_impl_radial_ask Lm si h s))
              (\i. beal_bose_cost h s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_PM) THEN
  ASM_CASES_TAC `h <= &0` THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ASK_OF_NONPOS; REAL_LT_IMP_LE;
     BEAL_BOSE_COST_OF_NONPOS] THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`]
     BEAL_PC_PROBE_LEN_TAP_ZERO) THEN
    ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC THEN
    BEAL_ASYM_ASM_ARITH_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota. FINITE (ring_carrier (beal_lm_r (Lm:beal_lm) i)) /\
                        ~(ring_carrier (beal_lm_r Lm i) = {})`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_FINITE; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  REWRITE_TAC[beal_lm_bose_impl_radial_ask] THEN
  (* the length is the cost of the test *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`]
   BEAL_LM_BOSE_IMPL_COST_TEST) THEN
  REWRITE_TAC[beal_lm_bose_impl_test; RING_ADDITIVE_GROUP;
              BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_ASK; BEAL_LM_BOSE_IMPL_TAP_LE_ASK];
    DISCH_TAC] THEN
  (* the test is realized by the power leg of the scaled lifts at up h *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `beal_cone_up h`; `s:real`;
    `\i:(B)beal_lm_iota.
        beal_cone_env_atom si (ring_carrier (beal_lm_r (Lm:beal_lm) i))`;
    `\(i:(B)beal_lm_iota) (x:idx). x`]
   BEAL_LM_BOSE_IMPL_REALIZES_ASK_LIFT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_CONE_ENV_ATOM; BEAL_PC_ENVS_ATOM;
               BEAL_LM_BOSE_IMPL_ETYPE] THEN
  (* with the tap at the origin added, that leg is framed by the tap up to   *)
  (* the Bose cost                                                           *)
  DISCH_THEN(MP_TAC o
    ISPECL [`\(i:(B)beal_lm_iota) (x:idx). x`; `beal_bose_cost h s`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] BEAL_BOSE_RADIAL_BOUNDS_COST_LE)) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_ENV_ATOM; BEAL_PC_ENVS_ATOM;
               BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_LM_ASK;
               BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_POWER] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:(B)beal_lm_iota` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`beal_lm_pm (Lm:beal_lm)`;
      `ring_carrier (beal_lm_r (Lm:beal_lm) (i:(B)beal_lm_iota))`;
      `\z. ring_mul (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
             (beal_cone_pm_scl (beal_lm_pm Lm) s)
             (beal_lm_lift Lm (i:(B)beal_lm_iota) z)`;
      `\x:idx. x`; `s:real`; `vec 0:real^2`; `beal_cone_up h`]
     BEAL_CONE_BODY_WIRE_POWER) THEN
    ASM_SMT_TAC[BEAL_BOSE_RADIAL_BOUNDS_DIST_UP; nonarchimedean_absolute_value;
      BEAL_CONE_PM_ULTRA; BEAL_BOSE_RADIAL_BOUNDS_LIFT; RING_MUL; BEAL_CONE_PM_SCL;
      ABSOLUTE_VALUE_MUL; BEAL_CONE_PM_AV_SCL; REAL_MUL_RID; REAL_LE_LMUL; REAL_EXP_POS_LE;
      BEAL_LM_LIFT_AV];
    DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

let BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_len (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_bose_impl_radial_ask Lm si h s))
              (\i. beal_lm_pot Lm si h s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_LE) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_radial_ask] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`; `vec 0:real^2`]
   BEAL_PC_PROBE_CAP_NONNEG) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_ASK; BEAL_LM_BOSE_IMPL_TAP_LE_ASK];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[beal_lm_pot; BEAL_ASYM_ST_CONG; BEAL_LM_U] THEN
  ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN
  MATCH_MP_TAC BEAL_ASYM_CONST_ST_OF_NONNEG THEN
  EXISTS_TAC `beal_bose_cost h s` THEN ASM_REWRITE_TAC[BEAL_LM_U] THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_POT_LE = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 < s ==> beal_lm_pot Lm si h s <= beal_bose_cost h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_LE) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_CAP_ASK_EQ = prove
 (`!p (Lm:beal_lm) si a h s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si a (a + beal_cone_up h) s) a)
              (\i. beal_lm_pot Lm si h s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `a:real^2`;
                 `a + beal_cone_up h:real^2`; `s:real`]
    BEAL_LM_BOSE_IMPL_CAP_EQ_LEN_ASK) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; beal_lm_bose_impl_radial_ask;
               VECTOR_ARITH `(a + b) - a:real^N = b`] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Requests on a fresh letter: the test price.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_REQUEST_UB = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s
        ==> beal_pc_read_ub (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
              (beal_lm_bose_impl_request Lm si X f h s)
              (beal_pc_read_bot (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i)))
              (\i. beal_lm_pot Lm si h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_request] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (X i))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`;
    `f:(B)beal_lm_iota->idx->idx`] BEAL_PC_PROBE_READ_UB_BOT) THEN
  ASM_SMT_TAC[BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_LM_BOSE_IMPL_ETYPE;
    BEAL_LM_BOSE_IMPL_RADIAL_ASK; BEAL_PC_READ_UB_CONGR; BEAL_LM_SERIES_CLAUSES;
    BEAL_PC_PROBE_DEFECT_TAP_RIGHT; beal_lm_bose_impl_radial_ask;
    BEAL_LM_BOSE_IMPL_TAP_LE_ASK; BEAL_PC_PROBE_CAP_ZERO;
    BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK]);;

let BEAL_LM_BOSE_IMPL_COST_REQUEST_LE = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s
        ==> beal_asym_le beal_lm_u
              (beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
                 (beal_lm_bose_impl_request Lm si X f h s))
              (\i. beal_lm_pot Lm si h s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_REQUEST_UB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_COST)) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_BOT; BEAL_LM_SERIES_CLAUSES; BEAL_PC_ENVS_ATOM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_REQUEST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_lm_series (Lm:beal_lm)`;
                 `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`]
    BEAL_PC_READ_COST_BOT) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_ENVS_ATOM] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_COST_REQUEST = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
                 (beal_lm_bose_impl_request Lm si X f h s))
              (\i. beal_lm_bose_impl_test_price Lm si X f h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test_price] THEN
  ONCE_REWRITE_TAC[BEAL_ASYM_EQ_SYM] THEN
  MATCH_MP_TAC BEAL_ASYM_CONST_ST_OF_NONNEG THEN
  ASM_SMT_TAC[BEAL_LM_U; BEAL_PC_READ_COST_NONNEG; BEAL_LM_SERIES_CLAUSES; BEAL_LM_SERIES;
    BEAL_LM_BOSE_IMPL_REQUEST; BEAL_LM_BOSE_IMPL_COST_REQUEST_LE]);;

let BEAL_LM_BOSE_IMPL_TEST_PRICE_LE = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s
        ==> beal_lm_bose_impl_test_price Lm si X f h s <=
            beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST_LE) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_TEST_PRICE_NONNEG = prove
 (`!p (Lm:beal_lm) si X f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s
        ==> &0 <= beal_lm_bose_impl_test_price Lm si X f h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  MP_TAC(ISPECL [`beal_lm_series (Lm:beal_lm)`;
                 `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
                 `beal_lm_bose_impl_request (Lm:beal_lm) si X f h s`]
    BEAL_PC_READ_COST_NONNEG) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_BOSE_IMPL_REQUEST];
    REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

(* The letter is \i. ring_carrier (beal_lm_r Lm i), the labels the identity *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_ID = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 <= s
        ==> beal_lm_bose_impl_test_price Lm si
              (\i. ring_carrier (beal_lm_r Lm i)) (\i x. x) h s =
            beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_lm_bose_impl_test_price; beal_lm_pot;
              beal_lm_bose_impl_request; beal_lm_bose_impl_radial_ask] THEN
  MATCH_MP_TAC BEAL_ASYM_ST_CONG THEN REWRITE_TAC[BEAL_LM_U] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`]
   BEAL_LM_BOSE_IMPL_COST_TEST) THEN
  REWRITE_TAC[beal_lm_bose_impl_test; RING_ADDITIVE_GROUP;
              BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_ASK; BEAL_LM_BOSE_IMPL_TAP_LE_ASK];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_ask (Lm:beal_lm) si (vec 0) (beal_cone_up h) s`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The potential: sign, monotonicity, movement along a ray, convexity.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_POT_NONNEG = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ &0 < s ==> &0 <= beal_lm_pot Lm si h s`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_ID; BEAL_LM_BOSE_IMPL_TEST_PRICE_NONNEG;
    BEAL_LM_FINITE; RING_CARRIER_NONEMPTY]);;

let BEAL_LM_BOSE_IMPL_POT_OF_NONPOS = prove
 (`!p (Lm:beal_lm) si h s.
        beal_lm_local_model p Lm /\ h <= &0 /\ &0 < s ==> beal_lm_pot Lm si h s = &0`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_POT_LE; BEAL_LM_BOSE_IMPL_POT_NONNEG;
    BEAL_BOSE_COST_OF_NONPOS]);;

let BEAL_LM_BOSE_IMPL_POT_ANTI = prove
 (`!p (Lm:beal_lm) si h s t.
        beal_lm_local_model p Lm /\ &0 < s /\ s <= t
        ==> beal_lm_pot Lm si h t <= beal_lm_pot Lm si h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `h:real`; `t:real`]
    BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h t`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`]
   BEAL_PC_PROBE_LEN_MONO) THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_BOSE_IMPL_RADIAL_ASK; beal_lm_bose_impl_radial_ask;
     beal_lm_ask; BEAL_LM_BOSE_IMPL_QUERY_MONO];
    REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]]);;

(* The cost of a request is convex along segments of heights and scores *)
let BEAL_BOSE_RADIAL_BOUNDS_COST_INTERP = prove
 (`!p (Lm:beal_lm) si X f h k s s' t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 <= s /\ &0 <= s' /\ &0 <= t /\ t <= &1
        ==> beal_asym_le beal_lm_u
              (beal_pc_read_cost (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si (X i))
                 (beal_lm_bose_impl_request Lm si X f
                    ((&1 - t) * h + t * k) ((&1 - t) * s + t * s')))
              (\i. (&1 - t) *
                   beal_pc_read_cost (beal_lm_series Lm)
                     (\i. beal_cone_env_atom si (X i))
                     (beal_lm_bose_impl_request Lm si X f h s) i +
                   t *
                   beal_pc_read_cost (beal_lm_series Lm)
                     (\i. beal_cone_env_atom si (X i))
                     (beal_lm_bose_impl_request Lm si X f k s') i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `beal_cone_up h`;
    `beal_cone_up k`; `s:real`; `s':real`; `t:real`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `f:(B)beal_lm_iota->idx->idx`] BEAL_LM_BOSE_IMPL_INTERP_ASK) THEN
  ASM_SIMP_TAC[BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_ETYPE;
    GSYM BEAL_CONE_UP_MUL; GSYM BEAL_CONE_UP_ADD; GSYM beal_lm_bose_impl_radial_ask;
    GSYM beal_lm_bose_impl_request] THEN
  ASM_SMT_TAC[BEAL_PC_READ_INTERP_COST; BEAL_LM_SERIES_CLAUSES;
    BEAL_LM_BOSE_IMPL_REQUEST]);;

(* Movement along a ray *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_SCALE_LE = prove
 (`!p (Lm:beal_lm) si X f h s t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s /\ &0 < t /\ t <= &1
        ==> beal_lm_bose_impl_test_price Lm si X f (t * h) (t * s) <=
            t * beal_lm_bose_impl_test_price Lm si X f h s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t * s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  (* the segment from the bottom reading at height 0 and score 0 *)
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`; `f:(B)beal_lm_iota->idx->idx`;
    `&0`; `h:real`; `&0`; `s:real`; `t:real`]
   BEAL_BOSE_RADIAL_BOUNDS_COST_INTERP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL; REAL_MUL_RZERO; REAL_ADD_LID;
               BEAL_LM_BOSE_IMPL_REQUEST_OF_NONPOS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_lm_series (Lm:beal_lm)`;
                 `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`]
    BEAL_PC_READ_COST_BOT) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_LM_SERIES; BEAL_PC_ENVS_ATOM] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `&1 - t` o MATCH_MP BEAL_ASYM_EQ_LMUL) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `t:real` o MATCH_MP BEAL_ASYM_EQ_LMUL) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`; `f:(B)beal_lm_iota->idx->idx`;
    `t * h:real`; `t * s:real`] BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_POT_SCALE_LE = prove
 (`!p (Lm:beal_lm) si h s t.
        beal_lm_local_model p Lm /\ &0 < s /\ &0 < t /\ t <= &1
        ==> beal_lm_pot Lm si (t * h) (t * s) <= t * beal_lm_pot Lm si h s`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_ID; REAL_LE_MUL;
    BEAL_LM_BOSE_IMPL_TEST_PRICE_SCALE_LE; BEAL_LM_FINITE; RING_CARRIER_NONEMPTY]);;

(* Convexity in height *)
let BEAL_LM_BOSE_IMPL_POT_CONVEX = prove
 (`!p (Lm:beal_lm) si h k s t.
        beal_lm_local_model p Lm /\ &0 < s /\ &0 <= t /\ t <= &1
        ==> beal_lm_pot Lm si ((&1 - t) * h + t * k) s <=
            (&1 - t) * beal_lm_pot Lm si h s + t * beal_lm_pot Lm si k s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:(B)beal_lm_iota. FINITE (ring_carrier (beal_lm_r (Lm:beal_lm) i)) /\
                        ~(ring_carrier (beal_lm_r Lm i) = {})`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_FINITE; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_carrier (beal_lm_r (Lm:beal_lm) i)`;
    `\(i:(B)beal_lm_iota) (x:idx). x`; `h:real`; `k:real`; `s:real`;
    `s:real`; `t:real`] BEAL_BOSE_RADIAL_BOUNDS_COST_INTERP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `(&1 - t) * s + t * s = s`] THEN
  DISCH_TAC THEN
  (* the cost of the request on the carrier is the potential *)
  SUBGOAL_THEN
   `!y. beal_asym_eq beal_lm_u
         (beal_pc_read_cost (beal_lm_series (Lm:beal_lm))
            (\i. beal_cone_env_atom si (ring_carrier (beal_lm_r Lm i)))
            (beal_lm_bose_impl_request Lm si
               (\i. ring_carrier (beal_lm_r Lm i)) (\i x. x) y s))
         (\i. beal_lm_pot Lm si y s)`
  (LABEL_TAC "cost") THENL
   [X_GEN_TAC `y:real` THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. ring_carrier (beal_lm_r (Lm:beal_lm) i)`;
      `\(i:(B)beal_lm_iota) (x:idx). x`; `y:real`; `s:real`]
     BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_ID; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  USE_THEN "cost" (MP_TAC o SPEC `&1 - t` o MATCH_MP BEAL_ASYM_EQ_LMUL o
    SPEC `h:real`) THEN
  USE_THEN "cost" (MP_TAC o SPEC `t:real` o MATCH_MP BEAL_ASYM_EQ_LMUL o
    SPEC `k:real`) THEN
  USE_THEN "cost" (MP_TAC o SPEC `(&1 - t) * h + t * k`) THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sectors: restriction, additivity.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RES_RADIAL_ASK = prove
 (`!p (Lm:beal_lm) si sj h s.
        beal_lm_local_model p Lm /\ &0 <= s /\ beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_lm_series Lm) si
              (\i. ring_additive_group (beal_lm_r Lm i))
              (beal_lm_bose_impl_radial_ask Lm si h s) sj =
            beal_lm_bose_impl_radial_ask Lm sj h s`,
  REWRITE_TAC[beal_lm_bose_impl_radial_ask; beal_lm_ask] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RES_QUERY; BEAL_LM_ASK_GROUPS_EQ]);;

(* The standard part of the length of a family of probes that restrict to    *)
(* one another is additive in the sector.                                    *)
let BEAL_BOSE_RADIAL_BOUNDS_ANGULAR_LEN = prove
 (`!(L:beal_series) X (P:beal_sector->beal_probe) c.
        beal_pc_series L /\
        (!si. beal_pc_probe L si X (P si)) /\
        (!si sj. beal_cone_sector_le sj si
                 ==> beal_pc_probe_res L si X (P si) sj = P sj) /\
        (!si. beal_asym_eq (FST L) (beal_pc_probe_len L si X (P si))
                (\i. c si))
        ==> beal_lm_bose_impl_angular c`,
  REPEAT GEN_TAC THEN INTRO_TAC "ser prb res len" THEN
  REWRITE_TAC[beal_lm_bose_impl_angular] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_LEFT_LE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_SECTOR_SPLIT_RIGHT_LE) THEN
  MP_TAC(ISPECL
   [`FST(L:beal_series)`; `(c:beal_sector->real) si`;
    `(c:beal_sector->real) sj + c sk`] BEAL_ASYM_CONST_INJ) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[beal_pc_series]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `sj:beal_sector`; `sk:beal_sector`;
    `X:I->(idx)group`; `(P:beal_sector->beal_probe) si`]
   BEAL_PC_PROBE_LEN_SPLIT) THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "len" (fun th -> MAP_EVERY (MP_TAC o C SPEC th)
   [`si:beal_sector`; `sj:beal_sector`; `sk:beal_sector`]) THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_ANGULAR_POT = prove
 (`!p (Lm:beal_lm) h s.
        beal_lm_local_model p Lm /\ &0 < s
        ==> beal_lm_bose_impl_angular (\si. beal_lm_pot Lm si h s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\si. beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`]
   BEAL_BOSE_RADIAL_BOUNDS_ANGULAR_LEN) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_LM_SERIES;
               BEAL_LM_BOSE_IMPL_RADIAL_ASK; BEAL_LM_BOSE_IMPL_RES_RADIAL_ASK;
               BEAL_LM_BOSE_IMPL_LEN_RADIAL_ASK; REAL_LT_IMP_LE]);;

let BEAL_LM_BOSE_IMPL_PARTITION_POT = prove
 (`!p (Lm:beal_lm) si ps h s.
        beal_lm_local_model p Lm /\ beal_cone_sector_partition si ps /\ &0 < s
        ==> beal_lm_pot Lm si h s = sum ps (\sj. beal_lm_pot Lm sj h s)`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_PARTITION_SUM; BEAL_LM_BOSE_IMPL_ANGULAR_POT;
    beal_lm_bose_impl_angular]);;

(* ------------------------------------------------------------------------- *)
(* Additive labels: the bill computes a capacity.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_LEN_PULL = prove
 (`!p (Lm:beal_lm) si G f h s.
        beal_lm_local_model p Lm /\ beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i)) /\
        &0 < s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_len (beal_lm_series Lm) si G
                 (beal_pc_probe_pull (beal_lm_series Lm) si G
                    (\i. ring_additive_group (beal_lm_r Lm i))
                    (beal_lm_bose_impl_radial_ask Lm si h s) (vec 0) f))
              (\i. beal_lm_bose_impl_test_price Lm si
                     (\i. group_carrier (G i)) f h s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_ADDITIVE_LABELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) BEAL_LM_BOSE_IMPL_COST_TEST o lhand o
    snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_TAP_LE_PULL;
      BEAL_LM_BOSE_IMPL_RADIAL_ASK];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_TEST_PULL; BEAL_LM_BOSE_IMPL_RADIAL_ASK;
    BEAL_LM_SERIES_CLAUSES] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. group_carrier (G i:(idx)group)`;
    `f:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`]
   BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_request] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_ANGULAR_TEST_PRICE = prove
 (`!p (Lm:beal_lm) G f h s.
        beal_lm_local_model p Lm /\ beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i)) /\
        &0 < s
        ==> beal_lm_bose_impl_angular
              (\si. beal_lm_bose_impl_test_price Lm si
                      (\i. group_carrier (G i)) f h s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  MATCH_MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `G:(B)beal_lm_iota->(idx)group`;
    `\si. beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) si G
            (\i. ring_additive_group (beal_lm_r Lm i))
            (beal_lm_bose_impl_radial_ask Lm si h s) (vec 0) f`]
   BEAL_BOSE_RADIAL_BOUNDS_ANGULAR_LEN) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_PC_PROBE_PULL;
               BEAL_LM_BOSE_IMPL_RADIAL_ASK; BEAL_PC_PROBE_RES_PULL;
               BEAL_LM_BOSE_IMPL_RES_RADIAL_ASK; BEAL_LM_BOSE_IMPL_LEN_PULL;
               REAL_LT_IMP_LE]);;

(* Costs on any alphabet contained in the range are bounded                  *)
let BEAL_LM_BOSE_IMPL_REQUEST_UB_OF_RANGE = prove
 (`!p (Lm:beal_lm) si X G f g h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> g i z IN ring_carrier (beal_lm_r Lm i)) /\
        beal_pc_groups G /\
        (!i. group_homomorphism (G i,ring_additive_group (beal_lm_r Lm i)) (f i)) /\
        eventually
         (\i. !z. z IN X i ==> g i z IN IMAGE (f i) (group_carrier (G i)))
         beal_lm_u /\
        &0 < s
        ==> beal_pc_read_ub (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
              (beal_lm_bose_impl_request Lm si X g h s)
              (beal_pc_read_bot (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i)))
              (\i. beal_lm_bose_impl_test_price Lm si
                     (\i. group_carrier (G i)) f h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_request] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (X i))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\i. ring_additive_group (beal_lm_r Lm i))
      (beal_lm_bose_impl_radial_ask Lm si h s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ASK]; ALL_TAC] THEN
  (* preimages of the labels g under f, chosen at every index (the neutral   *)
  (* element where there is none)                                            *)
  ABBREV_TAC
   `x = \(i:(B)beal_lm_iota) (z:idx).
          if ?w. w IN group_carrier (G i) /\
                 (f:(B)beal_lm_iota->idx->idx) i w = g i z
          then @w. w IN group_carrier (G i) /\ f i w = g i z
          else group_id (G i)` THEN
  SUBGOAL_THEN
   `!(i:(B)beal_lm_iota) (z:idx).
        (x:(B)beal_lm_iota->idx->idx) i z IN group_carrier (G i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:(B)beal_lm_iota) (z:idx).
        (f:(B)beal_lm_iota->idx->idx) i (x i z) IN
        ring_carrier (beal_lm_r (Lm:beal_lm) i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_ADDITIVE_LABELS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:(B)beal_lm_iota. !z:idx. z IN X i
           ==> g i z = (f:(B)beal_lm_iota->idx->idx) i (x i z)) beal_lm_u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; IN_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  (* the request through g is the pullback along f read through x *)
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`;
    `g:(B)beal_lm_iota->idx->idx`;
    `\(i:(B)beal_lm_iota) (z:idx). (f:(B)beal_lm_iota->idx->idx) i (x i z)`]
   BEAL_PC_PROBE_READ_CONGR) THEN
  ASM_REWRITE_TAC[BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP;
                  BEAL_LM_SERIES_CLAUSES; BEAL_LM_BOSE_IMPL_ETYPE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `G:(B)beal_lm_iota->(idx)group`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`;
    `f:(B)beal_lm_iota->idx->idx`; `x:(B)beal_lm_iota->idx->idx`]
   BEAL_LM_BOSE_IMPL_READ_PULL) THEN
  ASM_REWRITE_TAC[BEAL_LM_BOSE_IMPL_ETYPE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* which is bounded over the bottom reading by the defect of the pullback  *)
  (* over the tap at the origin: its capacity there, its length, the price   *)
  W(MP_TAC o PART_MATCH (rator o rand) BEAL_PC_PROBE_READ_UB_BOT o rator o
    snd) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_ETYPE; BEAL_PC_PROBE_PULL] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_PC_READ_UB_CONGR THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_DEFECT_TAP_RIGHT o
    lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP_LE_PULL; BEAL_LM_SERIES_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_PC_PROBE_CAP_ZERO o
    rand o lhand o snd) THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_LEN_PULL) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN REPEAT DISCH_TAC THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

(* The tap of the identity on a constant fresh letter Y *)
let BEAL_LM_BOSE_IMPL_COST_TAP = prove
 (`!p (Lm:beal_lm) si (Y:idx->bool) h.
        beal_lm_local_model p Lm /\ FINITE Y /\ ~(Y = {}) /\ &0 <= h
        ==> beal_asym_eq beal_lm_u
              (beal_pc_read_cost (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si Y)
                 (beal_pc_read_tap (beal_lm_series Lm)
                    (\i. beal_cone_env_atom si Y)
                    (beal_cone_up h) (\(i:(B)beal_lm_iota) (x:idx). x)))
              (\i. beal_cone_sector_mass si * h * lib_rlog(&(CARD Y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
                 `(\i. Y):(B)beal_lm_iota->idx->bool`; `beal_cone_up h`]
    BEAL_PC_READ_COST_TAP_ATOM) THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_CONE_TEMP_UP] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_LM_SERIES]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= h ==> max h (&0) = h`;
               BEAL_CONE_SECTOR_WIDTH_CONST; GSYM REAL_MUL_ASSOC]);;

type_invention_error := false;;
