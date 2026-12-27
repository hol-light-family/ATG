(* ========================================================================= *)
(* The calculus of requests: congruence (BEAL_LM_BOSE_IMPL_REQUEST_CONGR),   *)
(* change of the letter (_COMAP_REQUEST, _TEST_PRICE_EQUIV), constants       *)
(* (_REQUEST_CONST), sums (_REQUEST_ADD), products (_REQUEST_MUL), powers    *)
(* (_REQUEST_POW), auxiliary values at a tap (_REQUEST_LE_TAP), scaling by a *)
(* lab scalar (_REQUEST_SCALE); and the test price on product letters: the   *)
(* joint lower bound (_TEST_PRICE_JOINT), recovery of a first letter query   *)
(* from a product query (_TEST_PRICE_RECOVER), and the price of precision    *)
(* noise (_TEST_PRICE_NOISE). The file has no definition.                    *)
(*                                                                           *)
(* Encoding: as Beal/beal_bose_radial_bounds.ml (the fresh letters X, Y:     *)
(* (B)beal_lm_iota->idx->bool, finite and nonempty at every i; the labels    *)
(* f, g, r, q, d : (B)beal_lm_iota->idx->idx typed into ring_carrier         *)
(* (beal_lm_r Lm i) on their letter at every i; requests and test prices     *)
(* with the arguments Lm si X f h s). Further:                               *)
(* - That a condition on the labels holds eventually is                      *)
(*   eventually (\i. !z. z IN X i ==> ..) beal_lm_u: the quantifier over z   *)
(*   is relative to the letter.                                              *)
(* - The product letter is ixprod (X i) (Y i), with the components ixfst z,  *)
(*   ixsnd z of z; its atom environment is the product of the atom           *)
(*   environments (BEAL_LM_BOSE_IMPL_ATOM_PROD, an equality of families of   *)
(*   environments).                                                          *)
(* - A map k of letters maps Y i into X i at every i; an equivalence of      *)
(*   letters is e with BIJ (e i) (Y i) (X i).                                *)
(* - Sums, products and powers of labels are ring_add, ring_mul, ring_pow    *)
(*   of beal_lm_r Lm i; the order of readings is beal_pc_read_le, the sup    *)
(*   beal_pc_read_sup, the bottom reading beal_pc_read_bot, the comap of a   *)
(*   reading along a map of letters beal_pc_read_comap, with the environment *)
(*   of the reading first.                                                   *)
(* - BEAL_LM_BOSE_IMPL_REQUEST_LE_TAP: the auxiliary values have one type V  *)
(*   (x:(B)beal_lm_iota->idx->V; beal_pc_read_tap takes values in any type), *)
(*   and y is typed on the values of x:                                      *)
(*   y i (x i z) IN ring_carrier (beal_lm_r Lm i) for z IN X i.              *)
(* - BEAL_LM_BOSE_IMPL_DECOUPLE: S, tt, R, D are readings (beal_pc_read on   *)
(*   the atom environments of X, Y, the product letter, Y).                  *)
(* - The file needs Beal/beal_cone.ml (the cost laws).                       *)
(* Inputs: Beal/beal_bose_radial_bounds.ml, Beal/beal_cone.ml (the laws      *)
(* BEAL_CONE_COSTS_...).                                                     *)
(* Three auxiliary lemmas: BEAL_BOSE_RECOVERY_SEES_REQUEST (what a world     *)
(* sees of a request: the form of BEAL_PC_WORLD_SEES_READ at the atom letter *)
(* that BEAL_LM_BOSE_IMPL_REQUEST_CONST, _REQUEST_ADD, _REQUEST_MUL and      *)
(* _REQUEST_LE_TAP use), BEAL_BOSE_RECOVERY_TEST_PRICE_FST (the test price   *)
(* of labels through the first coordinate of a product letter) and           *)
(* BEAL_BOSE_RECOVERY_TEST_PRICE_SUP_BOUND (the test price of a request      *)
(* below the sup of a request and a bounded reading), the two steps of       *)
(* _TEST_PRICE_NOISE.                                                        *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_radial_bounds.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Requests: congruence, change of the letter, constants, sums.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_REQUEST_CONGR = prove
 (`!p (Lm:beal_lm) si X f g h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN X i ==> g i z IN ring_carrier (beal_lm_r Lm i)) /\
        eventually (\i. !z. z IN X i ==> f i z = g i z) beal_lm_u
        ==> beal_lm_bose_impl_request Lm si X f h s =
            beal_lm_bose_impl_request Lm si X g h s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_request] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ_CONGR THEN
  ASM_SIMP_TAC[BEAL_PC_ENVS_ATOM; BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_LM_SERIES_CLAUSES;
    BEAL_LM_BOSE_IMPL_ETYPE; BEAL_LM_SERIES; BEAL_LM_BOSE_IMPL_RADIAL_ASK]);;

(* The comap of a request along a map k of the letters (Y i into X i) *)
let BEAL_LM_BOSE_IMPL_COMAP_REQUEST = prove
 (`!p (Lm:beal_lm) si X Y f h s k.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN Y i ==> k i z IN X i)
        ==> beal_pc_read_comap (beal_lm_series Lm)
              (\i. beal_cone_env_atom si (X i))
              (\i. beal_cone_env_atom si (Y i))
              (beal_lm_bose_impl_request Lm si X f h s) k =
            beal_lm_bose_impl_request Lm si Y (\i z. f i (k i z)) h s`,
  ASM_SIMP_TAC[beal_lm_bose_impl_request; BEAL_PC_READ_COMAP_READ; BEAL_PC_ENVS_ATOM;
    BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP; BEAL_LM_SERIES; BEAL_LM_BOSE_IMPL_RADIAL_ASK;
      ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_ATOM;
    BEAL_CONE_ENV_TYPED_ATOM]);;

(* The test price under an equivalence e of the letters (f on X, r on Y) *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_EQUIV = prove
 (`!p (Lm:beal_lm) si X Y f r e h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN Y i ==> r i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i. BIJ (e i) (Y i) (X i)) /\
        eventually (\i. !z. z IN Y i ==> f i (e i z) = r i z) beal_lm_u
        ==> beal_lm_bose_impl_test_price Lm si X f h s =
            beal_lm_bose_impl_test_price Lm si Y r h s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test_price] THEN
  MATCH_MP_TAC BEAL_ASYM_ST_CONG THEN REWRITE_TAC[BEAL_LM_U] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `!i z. z IN (Y:(B)beal_lm_iota->idx->bool) i
          ==> (e:(B)beal_lm_iota->idx->idx) i z IN X i`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`; `Y:(B)beal_lm_iota->idx->bool`;
    `f:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`;
    `e:(B)beal_lm_iota->idx->idx`] BEAL_LM_BOSE_IMPL_COMAP_REQUEST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `Y:(B)beal_lm_iota->idx->bool`;
    `\(i:(B)beal_lm_iota) (z:idx). (f:(B)beal_lm_iota->idx->idx) i (e i z)`;
    `r:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`]
   BEAL_LM_BOSE_IMPL_REQUEST_CONGR) THEN
  ASM_SMT_TAC[BEAL_PC_READ_COST_COMAP; BEAL_LM_SERIES_CLAUSES; BEAL_PC_ENVS_ATOM;
    BEAL_CONE_ENV_ATOM; BEAL_LM_BOSE_IMPL_REQUEST; BEAL_LM_BOSE_IMPL_ISO_ATOM; BEAL_ASYM_EQ_SYM]);;

(* What a world sees of a request (BEAL_PC_WORLD_SEES_READ at the atom       *)
(* letter, with the typing of the value on the right side)                   *)
let BEAL_BOSE_RECOVERY_SEES_REQUEST = prove
 (`!p (Lm:beal_lm) si X f h s W y.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i))
        ==> (beal_pc_world_sees W (beal_lm_bose_impl_request Lm si X f h s) y <=>
             (!i w. y i w IN X i) /\
             beal_pc_world_assigns (beal_lm_series Lm) W
               (\i. beal_cone_env_atom si (X i)) y /\
             beal_pc_world_has W (beal_lm_bose_impl_radial_ask Lm si h s)
               (\i w. f i (y i w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  ASM_CASES_TAC
   `!(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (y:beal_lm_value) i w IN
        X i` THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_READ; BEAL_LM_BOSE_IMPL_RADIAL_ASK; BEAL_CONE_ENV_ATOM;
     RING_ADDITIVE_GROUP; beal_pc_val; BEAL_LM_BOSE_IMPL_ETYPE;
     beal_lm_bose_impl_request; BEAL_PC_ENVS_ATOM];
    ASM_SMT_TAC[beal_pc_world_sees; BEAL_PC_READ_NORMAL; BEAL_CONE_ENV_ATOM; beal_pc_val;
      BEAL_LM_BOSE_IMPL_REQUEST]]);;

let BEAL_LM_BOSE_IMPL_REQUEST_CONST = prove
 (`!p (Lm:beal_lm) si X x h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i. x i IN ring_carrier (beal_lm_r Lm i))
        ==> beal_lm_bose_impl_request Lm si X (\i (z:idx). x i) h s =
            beal_pc_read_bot (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:(B)beal_lm_iota. beal_cone_env_atom si (X i))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[BEAL_PC_ENVS_ATOM]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  ASM_SMT_TAC[BEAL_PC_READ_BOT; BEAL_LM_BOSE_IMPL_REQUEST; BEAL_CONE_ENV_ATOM; beal_pc_val;
    BEAL_BOSE_RECOVERY_SEES_REQUEST; BEAL_PC_WORLD_SEES_BOT; BEAL_PC_WORLD_HAS_CONST;
    BEAL_LM_BOSE_IMPL_RADIAL_ASK; RING_ADDITIVE_GROUP]);;

let BEAL_LM_BOSE_IMPL_REQUEST_ADD = prove
 (`!p (Lm:beal_lm) si X f g h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN X i ==> g i z IN ring_carrier (beal_lm_r Lm i))
        ==> beal_pc_read_le
              (beal_lm_bose_impl_request Lm si X
                 (\i z. ring_add (beal_lm_r Lm i) (f i z) (g i z)) h s)
              (beal_pc_read_sup
                 (beal_lm_bose_impl_request Lm si X f h s)
                 (beal_lm_bose_impl_request Lm si X g h s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP; BEAL_BOSE_RECOVERY_SEES_REQUEST;
    RING_ADD] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `y:beal_lm_value`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (f:(B)beal_lm_iota->idx->idx) i (y i w)`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (g:(B)beal_lm_iota->idx->idx) i (y i w)`]
   BEAL_PC_WORLD_HAS_ADD) THEN
  ASM_REWRITE_TAC[beal_pc_val_add; RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_BOSE_IMPL_RADIAL_ASK]);;

(* ------------------------------------------------------------------------- *)
(* Requests: products, powers, auxiliary values, scaling.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_REQUEST_MUL = prove
 (`!p (Lm:beal_lm) si X f g h s t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN X i ==> g i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 <= s /\ &0 <= t
        ==> beal_pc_read_le
              (beal_lm_bose_impl_request Lm si X
                 (\i z. ring_mul (beal_lm_r Lm i) (f i z) (g i z)) h (s + t))
              (beal_pc_read_sup
                 (beal_lm_bose_impl_request Lm si X f h s)
                 (beal_lm_bose_impl_request Lm si X g h t))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_READ_LE_IFF; BEAL_PC_WORLD_SEES_SUP; BEAL_BOSE_RECOVERY_SEES_REQUEST;
    RING_MUL] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `y:beal_lm_value`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
    `si:beal_sector`; `Beal_shape_id`; `Beal_shape_id`; `Beal_shape_id`;
    `vec 0:real^2`; `beal_cone_up h`; `s:real`; `t:real`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (f:(B)beal_lm_iota->idx->idx) i (y i w)`;
    `\(i:(B)beal_lm_iota) (w:(B,(B)beal_lm_iota)beal_pc_samples).
        (g:(B)beal_lm_iota->idx->idx) i (y i w)`;
    `Beal_shape_bilin_mul`]
   BEAL_LM_BOSE_IMPL_HAS_QUERY_BILIN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_lm_bose_impl_radial_ask; beal_lm_ask]) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_MUL; BEAL_PROF_SHAPE_ID_XOPS;
                  beal_lm_bose_impl_radial_ask; beal_lm_ask]);;

let BEAL_LM_BOSE_IMPL_REQUEST_POW = prove
 (`!p (Lm:beal_lm) si X f h s (n:num).
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 <= s
        ==> beal_pc_read_le
              (beal_lm_bose_impl_request Lm si X
                 (\i z. ring_pow (beal_lm_r Lm i) (f i z) n) h (&n * s))
              (beal_lm_bose_impl_request Lm si X f h s)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; BEAL_LM_BOSE_IMPL_REQUEST_CONST; RING_1;
      BEAL_LM_BOSE_IMPL_REQUEST; BEAL_PC_READ_BOT_LE];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; GSYM REAL_OF_NUM_SUC;
              REAL_ARITH `(n + &1) * s = s + n * s`] THEN
  TRANS_TAC BEAL_PC_READ_LE_TRANS `beal_pc_read_sup (beal_lm_bose_impl_request (Lm:beal_lm) si X f h
    s) (beal_lm_bose_impl_request Lm si X (\i z. ring_pow (beal_lm_r Lm i) (f i z) n) h (&n * s))`
    THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_REQUEST_MUL; RING_POW; REAL_LE_MUL; BEAL_PC_READ_SUP_LE;
    BEAL_PC_READ_LE_REFL]);;

(* Auxiliary values that depend just on a tap at the destination can be      *)
(* queried (x with values in any type V)                                     *)
let BEAL_LM_BOSE_IMPL_REQUEST_LE_TAP = prove
 (`!p (Lm:beal_lm) si X (x:(B)beal_lm_iota->idx->V) y h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> y i (x i z) IN ring_carrier (beal_lm_r Lm i)) /\
        &0 <= s
        ==> beal_pc_read_le
              (beal_lm_bose_impl_request Lm si X (\i z. y i (x i z)) h s)
              (beal_pc_read_tap (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
                 (beal_cone_up h) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `z:beal_lm_value`] THEN
  DISCH_THEN(LABEL_TAC "sees") THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `beal_pc_read_tap (beal_lm_series (Lm:beal_lm))
       (\i. beal_cone_env_atom si (X i)) (beal_cone_up h)
       (x:(B)beal_lm_iota->idx->V)`;
    `W:(B,(B)beal_lm_iota)beal_pc_world`; `z:beal_lm_value`] BEAL_PC_READ_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_TAP; beal_pc_world_sees; BEAL_PC_ENVS_ATOM];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CONE_ENV_ATOM; beal_pc_val] THEN STRIP_TAC THEN
  REMOVE_THEN "sees" MP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_TAP; BEAL_CONE_ENV_ATOM; beal_pc_val;
               BEAL_BOSE_RECOVERY_SEES_REQUEST; BEAL_PC_ENVS_ATOM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
  EXISTS_TAC
   `beal_pc_probe_sup
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (vec 0))
      (beal_pc_probe_tap (beal_lm_series Lm) si
         (\i. ring_additive_group (beal_lm_r Lm i)) (beal_cone_up h))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_SUP; BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
                 RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPECL
     [`beal_lm_series (Lm:beal_lm)`; `W:(B,(B)beal_lm_iota)beal_pc_world`;
      `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`; `si:beal_sector`; `z:beal_lm_value`;
      `\(i:(B)beal_lm_iota) (z:idx).
          (y:(B)beal_lm_iota->V->idx) i ((x:(B)beal_lm_iota->idx->V) i z)`]
     BEAL_PC_WORLD_ASSIGNS_TYPED) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_ETYPE; BEAL_PC_WORLD_AT_MAP; BEAL_PC_WORLD_ASSIGNS_ZERO];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_QUERY_LE_TAPS; beal_lm_bose_impl_radial_ask; beal_lm_ask;
      BEAL_LM_ASK_GROUPS_EQ]]);;

(* Multiplication by a lab scalar shifts the score *)
let BEAL_LM_BOSE_IMPL_REQUEST_SCALE = prove
 (`!p (Lm:beal_lm) si X f u h s t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        u IN beal_lm_o Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--t) /\
        &0 <= s
        ==> beal_lm_bose_impl_request Lm si X
              (\i z. ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i u) (f i z)) h s =
            beal_lm_bose_impl_request Lm si X f h (s + t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_ASK_GROUPS) THEN
  REWRITE_TAC[beal_lm_bose_impl_request] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `Beal_shape_id`;
    `vec 0:real^2`; `beal_cone_up h`; `s:real`; `t:real`; `u:B`]
   BEAL_LM_BOSE_IMPL_PULL_QUERY_SCALE) THEN
  ASM_SIMP_TAC[BEAL_LM_ASK_GROUPS_EQ; GSYM beal_lm_ask;
                  GSYM beal_lm_bose_impl_radial_ask] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\i:(B)beal_lm_iota. ring_additive_group (beal_lm_r (Lm:beal_lm) i)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `beal_lm_bose_impl_radial_ask (Lm:beal_lm) si h s`;
    `\i:(B)beal_lm_iota. beal_prof_shape_xscale Beal_shape_id
        (beal_lm_r (Lm:beal_lm) i) (beal_lm_red Lm i u)`;
    `f:(B)beal_lm_iota->idx->idx`] BEAL_LM_BOSE_IMPL_READ_PULL) THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM; RING_ADDITIVE_GROUP;
                  BEAL_LM_BOSE_IMPL_ETYPE; BEAL_PC_ENVS_ATOM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ASK; BEAL_PROF_SHAPE_XSCALE; BEAL_PROF_SHAPE_ID_X;
      BEAL_LM_RED];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_XOPS; RING_POW_1; BEAL_LM_RED]);;

(* ------------------------------------------------------------------------- *)
(* Product letters.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The atom environment of a product letter (any index type) *)
let BEAL_LM_BOSE_IMPL_ATOM_PROD = prove
 (`!si (X:I->idx->bool) Y.
        (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) =
        (\i. beal_cone_env_prod (beal_cone_env_atom si (X i))
                                (beal_cone_env_atom si (Y i)))`,
  ASM_SMT_TAC[BEAL_CONE_ENV_EXT; BEAL_CONE_ENV_ATOM; BEAL_CONE_ENVIRONMENT_PROD_REL;
    TR_BASIC_IXPROD_FST_SND]);;

let BEAL_LM_BOSE_IMPL_COST_REQUEST_FST = prove
 (`!p (Lm:beal_lm) si X Y f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i))
        ==> beal_asym_eq beal_lm_u
              (beal_pc_read_cost (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si (ixprod (X i) (Y i)))
                 (beal_lm_bose_impl_request Lm si (\i. ixprod (X i) (Y i))
                    (\i z. f i (ixfst z)) h s))
              (beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
                 (beal_lm_bose_impl_request Lm si X f h s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`;
    `\i:(B)beal_lm_iota. ixprod (X i) (Y i)`;
    `f:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`;
    `\i:(B)beal_lm_iota. ixfst`] BEAL_LM_BOSE_IMPL_COMAP_REQUEST) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN ANTS_TAC THENL
   [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_ATOM_PROD; BEAL_PC_READ_COST_LEFT; beal_pc_read_left;
    BEAL_LM_SERIES_CLAUSES; BEAL_PC_ENVS_ATOM; BEAL_LM_BOSE_IMPL_REQUEST]);;

(* Decoupling: S on X, tt on Y, R on the product letter, D on Y              *)
let BEAL_LM_BOSE_IMPL_DECOUPLE = prove
 (`!p (Lm:beal_lm) si X Y S tt R D.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i)) S /\
        beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si (Y i)) tt /\
        beal_pc_read (beal_lm_series Lm)
          (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) R /\
        beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si (Y i)) D /\
        beal_pc_read_le
          (beal_pc_read_comap (beal_lm_series Lm) (\i. beal_cone_env_atom si (Y i))
             (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) tt (\i. ixsnd))
          R /\
        beal_pc_read_le
          (beal_pc_read_comap (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i))
             (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) S (\i. ixfst))
          (beal_pc_read_sup R
             (beal_pc_read_comap (beal_lm_series Lm) (\i. beal_cone_env_atom si (Y i))
                (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) D (\i. ixsnd)))
        ==> beal_asym_le beal_lm_u
              (\i. beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i)) S i +
                   beal_pc_read_cost (beal_lm_series Lm) (\i. beal_cone_env_atom si (Y i)) tt i)
              (beal_pc_read_cost (beal_lm_series Lm)
                 (\i. beal_cone_env_atom si (ixprod (X i) (Y i))) R)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_LM_BOSE_IMPL_ATOM_PROD] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`beal_lm_series (Lm:beal_lm)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (X i)`;
    `\i:(B)beal_lm_iota. beal_cone_env_atom si (Y i)`]
   BEAL_PC_READ_COST_DECOUPLE)) THEN
  ASM_SMT_TAC[beal_pc_read_left; beal_pc_read_right; BEAL_LM_SERIES_CLAUSES; BEAL_LM_SERIES]);;

(* ------------------------------------------------------------------------- *)
(* The test price on product letters: joint lower bound, recovery, noise.    *)
(* ------------------------------------------------------------------------- *)

(* The joint lower bound: f on X, r on Y, q on the product letter, d on Y *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_JOINT = prove
 (`!p (Lm:beal_lm) si X Y f r q d h s t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN Y i ==> r i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN ixprod (X i) (Y i) ==> q i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN Y i ==> d i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s /\ &0 < t /\
        beal_pc_read_le
          (beal_lm_bose_impl_request Lm si (\i. ixprod (X i) (Y i))
             (\i z. r i (ixsnd z)) h t)
          (beal_lm_bose_impl_request Lm si (\i. ixprod (X i) (Y i)) q h s) /\
        eventually
         (\i. !z. z IN ixprod (X i) (Y i)
                  ==> ring_mul (beal_lm_r Lm i) (q i z) (d i (ixsnd z)) =
                      f i (ixfst z))
         beal_lm_u
        ==> beal_lm_bose_impl_test_price Lm si X f h s +
            beal_lm_bose_impl_test_price Lm si Y r h t <=
            beal_lm_bose_impl_test_price Lm si (\i. ixprod (X i) (Y i)) q h s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`; `Y:(B)beal_lm_iota->idx->bool`;
    `beal_lm_bose_impl_request (Lm:beal_lm) si X f h s`;
    `beal_lm_bose_impl_request (Lm:beal_lm) si Y r h t`;
    `beal_lm_bose_impl_request (Lm:beal_lm) si (\i. ixprod (X i) (Y i)) q h s`;
    `beal_lm_bose_impl_request (Lm:beal_lm) si Y d h (&0)`]
   BEAL_LM_BOSE_IMPL_DECOUPLE) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REQUEST; BEAL_LM_BOSE_IMPL_COMAP_REQUEST;
    TR_BASIC_IXPROD_FST_SND; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_REQUEST_CONGR; RING_MUL; BEAL_LM_BOSE_IMPL_REQUEST_MUL;
      REAL_ADD_RID; TR_BASIC_IXPROD_FST_SND; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `Y:(B)beal_lm_iota->idx->bool`; `r:(B)beal_lm_iota->idx->idx`;
    `h:real`; `t:real`] BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ixprod (X i) (Y i)`; `q:(B)beal_lm_iota->idx->idx`;
    `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY] THEN
  REPEAT DISCH_TAC THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_LM_BOSE_IMPL_TEST_PRICE_RECOVER = prove
 (`!p (Lm:beal_lm) si X Y f q d h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN ixprod (X i) (Y i) ==> q i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN Y i ==> d i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s /\
        eventually
         (\i. !z. z IN ixprod (X i) (Y i)
                  ==> ring_mul (beal_lm_r Lm i) (q i z) (d i (ixsnd z)) =
                      f i (ixfst z))
         beal_lm_u
        ==> beal_lm_bose_impl_test_price Lm si X f h s <=
            beal_lm_bose_impl_test_price Lm si (\i. ixprod (X i) (Y i)) q h s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `X:(B)beal_lm_iota->idx->bool`; `Y:(B)beal_lm_iota->idx->bool`;
    `f:(B)beal_lm_iota->idx->idx`;
    `\(i:(B)beal_lm_iota) (z:idx). ring_0 (beal_lm_r (Lm:beal_lm) i)`;
    `q:(B)beal_lm_iota->idx->idx`; `d:(B)beal_lm_iota->idx->idx`;
    `h:real`; `s:real`; `s:real`] BEAL_LM_BOSE_IMPL_TEST_PRICE_JOINT) THEN
  ASM_SIMP_TAC[RING_0] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REQUEST_CONST; RING_0; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPROD_EQ_EMPTY; BEAL_PC_READ_BOT_LE; BEAL_LM_BOSE_IMPL_REQUEST];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_TEST_PRICE_NONNEG; RING_0]);;

(* Two auxiliary facts on test prices: the labels through the first          *)
(* coordinate of a product letter have the test price of the labels; and a   *)
(* request below the sup of a request and a reading that is bounded by d     *)
(* over the bottom reading costs at most the test price of that request      *)
(* plus d.                                                                   *)
let BEAL_BOSE_RECOVERY_TEST_PRICE_FST = prove
 (`!p (Lm:beal_lm) si X Y f h s.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i))
        ==> beal_lm_bose_impl_test_price Lm si (\i. ixprod (X i) (Y i))
              (\i z. f i (ixfst z)) h s =
            beal_lm_bose_impl_test_price Lm si X f h s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_bose_impl_test_price] THEN
  MATCH_MP_TAC BEAL_ASYM_ST_CONG THEN ASM_SMT_TAC[BEAL_LM_U; BEAL_LM_BOSE_IMPL_COST_REQUEST_FST]);;

let BEAL_BOSE_RECOVERY_TEST_PRICE_SUP_BOUND = prove
 (`!p (Lm:beal_lm) si X q f R h s d.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\
        (!i z. z IN X i ==> q i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s /\
        beal_pc_read (beal_lm_series Lm) (\i. beal_cone_env_atom si (X i)) R /\
        beal_pc_read_bound (beal_lm_series Lm)
          (\i. beal_cone_env_atom si (X i)) R
          (beal_pc_read_bot (beal_lm_series Lm)
             (\i. beal_cone_env_atom si (X i)))
          (\i. d) /\
        beal_pc_read_le
          (beal_lm_bose_impl_request Lm si X q h s)
          (beal_pc_read_sup (beal_lm_bose_impl_request Lm si X f h s) R)
        ==> beal_lm_bose_impl_test_price Lm si X q h s <=
            beal_lm_bose_impl_test_price Lm si X f h s + d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_read_bound (beal_lm_series (Lm:beal_lm))
      (\i. beal_cone_env_atom si (X i))
      (beal_lm_bose_impl_request Lm si X q h s)
      (beal_lm_bose_impl_request Lm si X f h s)
      (\i. d)`
  MP_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_sup
         (beal_lm_bose_impl_request (Lm:beal_lm) si X f h s) R`;
      `beal_lm_bose_impl_request (Lm:beal_lm) si X f h s`] THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_REQUEST; BEAL_PC_READ_SUP; BEAL_PC_READ_LE_REFL;
      BEAL_PC_READ_BOUND_SUP_LEFT; BEAL_PC_READ_SUP_BOT];
    DISCH_THEN(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_BOUND_COST)) THEN
    ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_REQUEST; BEAL_LM_SERIES_CLAUSES] THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `X:(B)beal_lm_iota->idx->bool`;
      `q:(B)beal_lm_iota->idx->idx`; `h:real`; `s:real`]
     BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
    MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_COST_REQUEST) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC BEAL_BOSE_RADIAL_BOUNDS_CONST_LE THEN
    BEAL_ASYM_ASM_ARITH_TAC[]]);;

(* Adding precision noise *)
let BEAL_LM_BOSE_IMPL_TEST_PRICE_NOISE = prove
 (`!p (Lm:beal_lm) si X Y f q g u h s t.
        beal_lm_local_model p Lm /\ (!i. FINITE (X i) /\ ~(X i = {})) /\ (!i. FINITE (Y i) /\ ~(Y i = {})) /\
        (!i z. z IN X i ==> f i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN ixprod (X i) (Y i) ==> q i z IN ring_carrier (beal_lm_r Lm i)) /\
        (!i z. z IN ixprod (X i) (Y i) ==> g i z IN ring_carrier (beal_lm_r Lm i)) /\
        &0 < s /\ &0 < t /\
        u IN beal_lm_o Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--t) /\
        eventually
         (\i. !z. z IN ixprod (X i) (Y i)
                  ==> q i z =
                      ring_add (beal_lm_r Lm i) (f i (ixfst z))
                        (ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i u) (g i z)))
         beal_lm_u
        ==> beal_lm_bose_impl_test_price Lm si (\i. ixprod (X i) (Y i)) q h s <=
            beal_lm_bose_impl_test_price Lm si X f h s + beal_bose_cost h t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
    `\i:(B)beal_lm_iota. ixprod (X i) (Y i)`; `q:(B)beal_lm_iota->idx->idx`;
    `\(i:(B)beal_lm_iota) (z:idx). (f:(B)beal_lm_iota->idx->idx) i (ixfst z)`;
    `beal_lm_bose_impl_request (Lm:beal_lm) si (\i. ixprod (X i) (Y i))
       g h (s + t)`;
    `h:real`; `s:real`; `beal_lm_pot (Lm:beal_lm) si h (s + t)`]
   BEAL_BOSE_RECOVERY_TEST_PRICE_SUP_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_ADD; BEAL_LM_BOSE_IMPL_REQUEST; BEAL_PC_READ_UB_BOUND;
               BEAL_LM_BOSE_IMPL_REQUEST_UB; BEAL_PC_READ_BOT;
               BEAL_PC_ENVS_ATOM; BEAL_LM_SERIES; TR_BASIC_IXPROD_FST_SND; TR_BASIC_FINITE_IXPROD;
                 TR_BASIC_IXPROD_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. ixprod (X i) (Y i)`;
      `q:(B)beal_lm_iota->idx->idx`;
      `\(i:(B)beal_lm_iota) (z:idx).
          ring_add (beal_lm_r (Lm:beal_lm) i) (f i (ixfst z))
            (ring_mul (beal_lm_r Lm i) (beal_lm_red Lm i u) (g i z))`;
      `h:real`; `s:real`] BEAL_LM_BOSE_IMPL_REQUEST_CONGR) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; TR_BASIC_IXPROD_FST_SND; BEAL_LM_RED; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPROD_EQ_EMPTY] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `Lm:beal_lm`; `si:beal_sector`;
      `\i:(B)beal_lm_iota. ixprod (X i) (Y i)`;
      `g:(B)beal_lm_iota->idx->idx`; `u:B`; `h:real`; `s:real`; `t:real`]
     BEAL_LM_BOSE_IMPL_REQUEST_SCALE) THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_REQUEST_ADD; RING_MUL; TR_BASIC_IXPROD_FST_SND; BEAL_LM_RED;
      TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_BOSE_RECOVERY_TEST_PRICE_FST) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `h:real`;
                 `t:real`; `s + t:real`] BEAL_LM_BOSE_IMPL_POT_ANTI) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_POT_LE]);;

type_invention_error := false;;
