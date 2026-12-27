(* ========================================================================= *)
(* The pure readings of one convolution gate over a finite field: the        *)
(* reading of the input digits at given heights, the reading of the inputs   *)
(* and of the masked convolution outputs, what a world sees in them, the     *)
(* interpolation and the cost of the digit readings, and the lower bound     *)
(* beal_width_val for the cost of the gradient reading, from the Segre       *)
(* saturation by raising, reversal and interpolation                         *)
(* (BEAL_WIDTH_PURE_VAL_LE).                                                 *)
(*                                                                           *)
(*   beal_width_pure_digits L g n ff h                                       *)
(*                                 the reading of the input digits at the    *)
(*                                 heights h                                 *)
(*   beal_width_pure_pair L g n ff h k                                       *)
(*                                 the reading of the inputs (heights h) and *)
(*                                 of the masked convolution outputs         *)
(*                                 (heights k)                               *)
(*   beal_width_pure_plus L g n ff H                                         *)
(*                                 the gradient reading: the pair at the     *)
(*                                 heights beal_width_ig n H and             *)
(*                                 beal_width_og n H H                       *)
(*   beal_width_pure_rev n x       the letter x with both input strings      *)
(*                                 reversed                                  *)
(*     BEAL_WIDTH_UP_MID                                                     *)
(*     BEAL_WIDTH_PURE_SEES_DIGITS, _SEES_PAIR, _INTERP_DIGITS, _COST_DIGITS *)
(*     BEAL_WIDTH_PURE_RAISE_LE, _COST_REV_LE                                *)
(*     BEAL_WIDTH_PURE_VAL_LE                                                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_segre_laws.ml and Beal/beal_segre_read.ml).   *)
(* - The finite field is ff:(idx)ring with field ff and FINITE               *)
(*   (ring_carrier ff) (F is a HOL constant); the environment is             *)
(*   beal_segre_env g n (ring_carrier ff), the constant family \i. .., and   *)
(*   the value group of the masked probes is \i. ring_additive_group ff.     *)
(* - A reading on the Segre environment is R with                            *)
(*   beal_pc_read L (\i. beal_segre_env g n (ring_carrier ff)) R (no         *)
(*   constant); BEAL_WIDTH_PURE_DIGITS, _PAIR, _PLUS say that the three      *)
(*   readings are such readings.                                             *)
(* - A letter (two input strings of length n over the field) is a code x;    *)
(*   its entry at (b,j) is beal_segre_dec n x (b,j), and its convolution     *)
(*   coefficient at r is beal_segre_coeff ff n (beal_segre_dec n x) r. For a *)
(*   value x of letters the entry at (b,j) and the coefficient at r are the  *)
(*   values beal_segre_get n x (b,j) and                                     *)
(*   beal_segre_prod_coeff (\i. ff) n x r of Beal/beal_segre_read.ml; the    *)
(*   typing of x is beal_segre_vector n (\i. ff) x.                          *)
(* - The supremum of readings over the entries is beal_pc_read_fsup over the *)
(*   set (:bool) CROSS {j | j < n} of pairs v:bool#num (the index set of the *)
(*   sum in beal_width_spent); over the outputs it is over                   *)
(*   {r | r < 2 * n - 1}; the binary supremum is beal_pc_read_sup. The       *)
(*   heights are h:num->real, k:num->real, used below n and below 2 * n - 1  *)
(*   only; the reversal of j is n - 1 - j and the reversal of r is           *)
(*   2 * n - 1 - 1 - r.                                                      *)
(* - Costs are sequences I->real up to beal_asym_eq (FST L): a constant a is *)
(*   \i. a, = is beal_asym_eq, <= is beal_asym_le; R <= S on readings is     *)
(*   beal_pc_read_le R S.                                                    *)
(* - log is taken at the cardinal of the finite field.                       *)
(* - BEAL_WIDTH_PURE_SEES_DIGITS and _SEES_PAIR have beal_pc_world L W and   *)
(*   the typing of x beside the hypothesis beal_pc_world_assigns (the left   *)
(*   sides are normalized, beal_pc_world_assigns is not).                    *)
(* - The hypotheses on the heights are asked below n only.                   *)
(* Inputs: Beal/beal_width_gradient.ml (beal_width_ig, beal_width_og,        *)
(* beal_width_val, beal_width_center, BEAL_WIDTH_COEFF_REV);                 *)
(* Beal/beal_segre_read.ml (beal_segre_get, beal_segre_prod_coeff,           *)
(* beal_segre_vector, BEAL_SEGRE_SEES_OUTPUTS, BEAL_SEGRE_TYPED_OUTPUT;      *)
(* through it Beal/beal_segre_laws.ml: beal_segre_env, beal_segre_taps,      *)
(* beal_segre_saturated, and Beal/beal_probe_calculus_tuples.ml);            *)
(* Beal/beal_sector_tap_interpolation.ml (BEAL_PC_READ_INTERP_READ_MASK);    *)
(* Beal/beal_probe_calculus_shift.ml (BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF);      *)
(* BEAL_PC_READ_INTERP_TAP of Beal/beal_probe_calculus_reading_laws_c.ml.    *)
(* Lemmas of the proofs: BEAL_WIDTH_PURE_REV_DEC, _REV_IN, _REV_REV,         *)
(* _REV_ISO (the reversal is an isomorphism and a local map of the Segre     *)
(* environment), _REV_COEFF (BEAL_WIDTH_COEFF_REV at the letters), for       *)
(* BEAL_WIDTH_PURE_COST_REV_LE; BEAL_WIDTH_PURE_DIGITS_PI (the reading of    *)
(* the digits is the tuple reading of the identity taps on the atoms; for    *)
(* BEAL_WIDTH_PURE_COST_DIGITS), BEAL_WIDTH_PURE_TAP_ID (the reading of the  *)
(* digits at one height is the identity tap of the environment).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_gradient.ml";;
needs "Beal/beal_segre_read.ml";;
needs "Beal/beal_sector_tap_interpolation.ml";;
needs "Beal/beal_probe_calculus_shift.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_WIDTH_UP_MID = prove
 (`!a b c. a + b = &2 * c
           ==> beal_cone_up c =
               (&1 - &1 / &2) % beal_cone_up a + (&1 / &2) % beal_cone_up b`,
  ASM_SMT_TAC[BEAL_CONE_UP_MUL; BEAL_CONE_UP_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The readings.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Read the input digits *)
let beal_width_pure_digits = new_definition
 `beal_width_pure_digits (L:beal_series) (g:beal_angle) (n:num)
                         (ff:(idx)ring) (h:num->real) =
    beal_pc_read_fsup L (\i. beal_segre_env g n (ring_carrier ff))
      ((:bool) CROSS {j | j < n})
      (\v:bool#num.
         beal_pc_read_tap L (\i. beal_segre_env g n (ring_carrier ff))
           (beal_cone_up (h (SND v)))
           (\(i:I) x. beal_segre_dec n x v))`;;

(* Read the inputs and the convolution outputs *)
let beal_width_pure_pair = new_definition
 `beal_width_pure_pair (L:beal_series) (g:beal_angle) (n:num)
                       (ff:(idx)ring) (h:num->real) (k:num->real) =
    beal_pc_read_sup
      (beal_width_pure_digits L g n ff h)
      (beal_pc_read_fsup L (\i. beal_segre_env g n (ring_carrier ff))
         {r | r < 2 * n - 1}
         (\r. beal_pc_probe_read L (beal_angle_all g)
                (\i. ring_additive_group ff)
                (\i. beal_segre_env g n (ring_carrier ff))
                (beal_pc_probe_mask L (beal_angle_all g)
                   (\i. ring_additive_group ff) (beal_angle_mid g) (vec 0)
                   (beal_cone_up (k r)))
                (\(i:I) x. beal_segre_coeff ff n (beal_segre_dec n x) r)))`;;

(* beal_width_pure_digits is a reading on the Segre environment *)
let BEAL_WIDTH_PURE_DIGITS = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) h.
        beal_pc_series L /\ FINITE (ring_carrier ff)
        ==> beal_pc_read L (\i. beal_segre_env g n (ring_carrier ff))
                         (beal_width_pure_digits L g n ff h)`,
  ASM_SIMP_TAC[beal_width_pure_digits; BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY;
    BEAL_PC_READ_FSUP; FINITE_CROSS; FINITE_BOOL; FINITE_NUMSEG_LT; BEAL_PC_READ_TAP]);;

(* beal_width_pure_pair is a reading on the Segre environment *)
let BEAL_WIDTH_PURE_PAIR = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) h k.
        beal_pc_series L /\ FINITE (ring_carrier ff)
        ==> beal_pc_read L (\i. beal_segre_env g n (ring_carrier ff))
                         (beal_width_pure_pair L g n ff h k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_pure_pair] THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. ring_carrier (ff:(idx)ring)`]
    BEAL_SEGRE_ENVS) THEN
  ASM_SMT_TAC[BEAL_PC_READ_SUP; BEAL_WIDTH_PURE_DIGITS;
    BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT; BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP;
    BEAL_SEGRE_COEFF; BEAL_PC_PROBE_MASK; beal_pc_groups; ABELIAN_RING_ADDITIVE_GROUP]);;

let BEAL_WIDTH_PURE_SEES_DIGITS = prove
 (`!(L:beal_series) W g (n:num) (ff:(idx)ring) h x.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        beal_pc_world L W /\ beal_segre_vector n (\i:I. ff) x /\
        beal_pc_world_assigns L W
          (\i. beal_segre_env g n (ring_carrier ff)) x
        ==> (beal_pc_world_sees W (beal_width_pure_digits L g n ff h) x <=>
             !b (j:num).
                j < n
                ==> beal_pc_world_at L W (beal_cone_up (h j))
                                     (beal_segre_get n x (b,j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_pure_digits] THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. (ff:(idx)ring)`;
                 `x:beal_val`] BEAL_SEGRE_VECTOR) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; FORALL_PAIR_THM; IN_CROSS; IN_UNIV;
    IN_ELIM_THM; BEAL_PC_WORLD_SEES_TAP; beal_segre_get; BEAL_SEGRE_ENVS;
      RING_CARRIER_NONEMPTY]);;

let BEAL_WIDTH_PURE_SEES_PAIR = prove
 (`!(L:beal_series) W g (n:num) (ff:(idx)ring) h k x.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        beal_pc_world L W /\ beal_segre_vector n (\i:I. ff) x /\
        beal_pc_world_assigns L W
          (\i. beal_segre_env g n (ring_carrier ff)) x
        ==> (beal_pc_world_sees W (beal_width_pure_pair L g n ff h k) x <=>
             (!b (j:num).
                 j < n
                 ==> beal_pc_world_at L W (beal_cone_up (h j))
                                      (beal_segre_get n x (b,j))) /\
             (!r:num.
                 r < 2 * n - 1
                 ==> beal_pc_world_has W
                       (beal_pc_probe_mask L (beal_angle_all g)
                          (\i. ring_additive_group ff) (beal_angle_mid g)
                          (vec 0) (beal_cone_up (k r)))
                       (beal_segre_prod_coeff (\i:I. ff) n x r)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_width_pure_pair; BEAL_PC_WORLD_SEES_SUP;
    BEAL_WIDTH_PURE_SEES_DIGITS] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. (ff:(idx)ring)`;
                 `x:beal_val`] BEAL_SEGRE_VECTOR) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; IN_ELIM_THM; BEAL_PC_WORLD_SEES_READ;
    RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF; BEAL_PC_PROBE_MASK; beal_pc_groups;
    ABELIAN_RING_ADDITIVE_GROUP; BEAL_SEGRE_TYPED_OUTPUT; beal_segre_prod_coeff;
      BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY]);;

let BEAL_WIDTH_PURE_INTERP_DIGITS = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) p q h.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        (!j:num. j < n ==> p j + q j = &2 * h j)
        ==> beal_pc_read_interp L
              (\i. beal_segre_env g n (ring_carrier ff)) (&1 / &2)
              (beal_width_pure_digits L g n ff p)
              (beal_width_pure_digits L g n ff q)
              (beal_width_pure_digits L g n ff h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_width_pure_digits] THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. ring_carrier (ff:(idx)ring)`]
    BEAL_SEGRE_ENVS) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL; FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[BEAL_PC_READ_TAP; IN_CROSS; BEAL_PC_READ_INTERP_TAP; BEAL_WIDTH_UP_MID]);;

(* The reading of the digits is the tuple of the identity taps on the      *)
(* atoms of the Segre environment (for BEAL_WIDTH_PURE_COST_DIGITS)        *)
let BEAL_WIDTH_PURE_DIGITS_PI = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) h.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff)
        ==> beal_width_pure_digits L g n ff h =
            beal_pc_read_pi L (ixprod (ixnums 2) (ixnums n))
              (\k (i:I). beal_cone_env_atom
                           (beal_angle_side g (ixfst k = Ixn 1))
                           (ring_carrier ff))
              (\k. beal_pc_read_tap L
                     (\i:I. beal_cone_env_atom
                              (beal_angle_side g (ixfst k = Ixn 1))
                              (ring_carrier ff))
                     (beal_cone_up (h (@j. ixsnd k = Ixn j)))
                     (\(i:I) (x:idx). x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixprod (ixnums 2) (ixnums n))` ASSUME_TAC THENL
   [SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. beal_pc_envs
          (\i:I. beal_cone_env_atom (beal_angle_side g (ixfst k = Ixn 1))
                                    (ring_carrier (ff:(idx)ring)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_ENVS_ATOM; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`;
    `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_READ_PI; beal_segre_env; BEAL_PC_READ_TAP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_PURE_SEES_DIGITS) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_VECTOR];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_val
      (\i:I. ixpi (ixprod (ixnums 2) (ixnums n))
                  (\k. ring_carrier (ff:(idx)ring))) (x:beal_val)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check ((=) `beal_pc_val:(I->idx->bool)->beal_val->bool` o fst o
      strip_comb o concl)) THEN
    REWRITE_TAC[BEAL_SEGRE_ENV_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_PI; BEAL_CONE_ENV_ATOM; BEAL_PC_READ_TAP] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `ixprod (ixnums 2) (ixnums n)`;
    `\k (i:I). beal_cone_env_atom (beal_angle_side g (ixfst k = Ixn 1))
                                  (ring_carrier (ff:(idx)ring))`;
    `x:beal_val`] BEAL_PC_WORLD_ASSIGNS_PI) THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_ATOM] THEN
  UNDISCH_TAC
   `beal_pc_world_assigns (L:beal_series) W
      (\i. beal_segre_env g n (ring_carrier (ff:(idx)ring))) x` THEN
  REWRITE_TAC[beal_segre_env] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. k IN ixprod (ixnums 2) (ixnums n)
        ==> (beal_pc_world_sees W
               (beal_pc_read_tap (L:beal_series)
                 (\i:I. beal_cone_env_atom
                          (beal_angle_side g (ixfst k = Ixn 1))
                          (ring_carrier (ff:(idx)ring)))
                 (beal_cone_up (h (@j. ixsnd k = Ixn j)))
                 (\(i:I) (x:idx). x))
               (\i w. ixapp (ixprod (ixnums 2) (ixnums n))
                            ((x:beal_val) i w) k) <=>
             beal_pc_world_at L W (beal_cone_up (h (@j. ixsnd k = Ixn j)))
               (\i w. ixapp (ixprod (ixnums 2) (ixnums n)) (x i w) k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_SEES_TAP; BEAL_CONE_ENV_ATOM; beal_pc_val;
     TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `!k. k IN ixprod (ixnums 2) (ixnums n) ==> beal_pc_world_at
    (L:beal_series) W (beal_cone_up (h (@j. ixsnd k = Ixn j))) (\i w. ixapp (ixprod
    (ixnums 2) (ixnums n)) ((x:beal_val) i w) k)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; beal_segre_get;
                BEAL_SEGRE_DEC_PAIR];
    ASM_SMT_TAC[]]);;

let BEAL_WIDTH_PURE_COST_DIGITS = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) h.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        (!j:num. j < n ==> &0 <= h j)
        ==> beal_asym_eq (FST L)
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_width_pure_digits L g n ff h))
              (\i. sum ((:bool) CROSS {j | j < n})
                       (\v:bool#num. h (SND v) * beal_angle_omega g *
                                     log(&(CARD(ring_carrier ff)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS_PI] THEN
  SUBGOAL_THEN `FINITE (ixprod (ixnums 2) (ixnums n))` ASSUME_TAC THENL
   [SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `ixprod (ixnums 2) (ixnums n)`;
    `\k (i:I). beal_cone_env_atom (beal_angle_side g (ixfst k = Ixn 1))
                                  (ring_carrier (ff:(idx)ring))`;
    `\k. beal_pc_read_tap (L:beal_series)
           (\i:I. beal_cone_env_atom (beal_angle_side g (ixfst k = Ixn 1))
                                     (ring_carrier (ff:(idx)ring)))
           (beal_cone_up (h (@j. ixsnd k = Ixn j)))
           (\(i:I) (x:idx). x)`] BEAL_PC_READ_PI_COST) THEN
  ASM_SIMP_TAC[GSYM beal_segre_env; BEAL_PC_READ_TAP; BEAL_PC_ENVS_ATOM;
               RING_CARRIER_NONEMPTY] THEN
  DISCH_THEN(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] BEAL_ASYM_EQ_TRANS)) THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\i:I. sum (ixprod (ixnums 2) (ixnums n)) (\k.
    (beal_cone_sector_mass (beal_angle_side g (ixfst k = Ixn 1)) * h (@j. ixsnd k = Ixn
    j)) * lib_rlog(&(CARD(ring_carrier (ff:(idx)ring)))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_ASYM_EQ_SUM; ETA_AX; BEAL_SEGRE_FORALL_IX;
      BEAL_SEGRE_IX_PROJ; BEAL_PC_READ_COST_TAP_ID_ATOM_UP; RING_CARRIER_NONEMPTY];
    MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_REFL]
       `x = y ==> beal_asym_eq (u:(I)net) x y`) THEN
      ABS_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
      EXISTS_TAC `\v:bool#num. ixpair (if FST v then Ixn 1 else Ixn 0) (Ixn (SND v))` THEN
      EXISTS_TAC `\c:idx. ((ixfst c = Ixn 1),(@j:num. ixsnd c = Ixn j))` THEN
      REWRITE_TAC[BEAL_SEGRE_FORALL_IX; FORALL_PAIR_THM; IN_CROSS; IN_UNIV;
                  IN_ELIM_THM; BEAL_SEGRE_IX_PROJ; BEAL_SEGRE_IX_IN;
                  BEAL_ANGLE_MASS_SIDE; LIB_RLOG_NUM] THEN
      ASM_SMT_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY]]);;

(* A pair of constant heights supplies raised taps *)
let BEAL_WIDTH_PURE_RAISE_LE = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) c H.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        &0 <= c
        ==> beal_pc_read_le
              (beal_pc_read_raise L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_taps L g n ff H) c)
              (beal_width_pure_pair L g n ff (\j. c) (\r. c + H))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_WIDTH_PURE_PAIR] THEN
  SUBGOAL_THEN `beal_segre_vector n (\i:I. (ff:(idx)ring)) (x:beal_val)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_VECTOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `ff:(idx)ring`; `\j:num. (c:real)`; `\r:num. c + H`; `x:beal_val`]
    BEAL_WIDTH_PURE_SEES_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. ring_additive_group (ff:(idx)ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                    ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_RAISE; BEAL_SEGRE_TAPS; beal_segre_taps;
    BEAL_SEGRE_SEES_OUTPUTS; BEAL_PC_WORLD_SHIFT; BEAL_PC_PROBE_MASK] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF; VECTOR_NEG_NEG] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `beal_cone_up c`;
      `ixprod (ixnums 2) (ixnums n)`;
      `\(k:idx) (i:I). ring_carrier (ff:(idx)ring)`; `x:beal_val`]
      BEAL_PC_WORLD_AT_IXPI) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `beal_pc_val
         (\i:I. beal_cone_env_carrier
                  (beal_segre_env g n (ring_carrier (ff:(idx)ring))))
         (x:beal_val)` THEN
      REWRITE_TAC[BEAL_SEGRE_ENV_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[BEAL_SEGRE_FORALL_IX] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:bool`)) THEN
    REWRITE_TAC[beal_segre_get; BEAL_SEGRE_DEC_PAIR];
    DISCH_TAC] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_angle_all g`;
    `\i:I. ring_additive_group (ff:(idx)ring)`;
    `beal_pc_probe_mask (L:beal_series) (beal_angle_all g)
       (\i:I. ring_additive_group (ff:(idx)ring)) (beal_angle_mid g) (vec 0)
       (beal_cone_up (c + H))`;
    `--(beal_cone_up c)`;
    `beal_segre_prod_coeff (\i:I. (ff:(idx)ring)) n (x:beal_val) r`]
    BEAL_PC_WORLD_HAS_SHIFT) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_MASK; BEAL_PC_PROBE_SHIFT_MASK;
               BEAL_ANGLE_MID_LE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BEAL_CONE_UP_ADD; VECTOR_ARITH `vec 0 + --a:real^2 = --a /\ (a + b) + --a =
    b`; beal_pc_probe_mask] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CHANGE_FOCUS THEN
  EXISTS_TAC `--(beal_cone_up c)` THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TAP; BEAL_ANGLE_MID_LE; beal_segre_prod_coeff] THEN
  BEAL_PC_MAP_TAC[BEAL_PC_WORLD_SHIFT; BEAL_PC_WORLD_ASSIGNS_ZERO]);;

(* The reversal of both input strings of a letter, an isomorphism of the   *)
(* Segre environment (for BEAL_WIDTH_PURE_COST_REV_LE)                     *)
let beal_width_pure_rev = new_definition
 `beal_width_pure_rev (n:num) (x:idx) =
    beal_segre_enc n (\v. beal_segre_dec n x (FST v,n - 1 - SND v))`;;

let BEAL_WIDTH_PURE_REV_DEC = prove
 (`!(n:num) x b (i:num).
        i < n
        ==> beal_segre_dec n (beal_width_pure_rev n x) (b,i) =
            beal_segre_dec n x (b,n - 1 - i)`,
  SIMP_TAC[beal_width_pure_rev; BEAL_SEGRE_DEC_ENC]);;

let BEAL_WIDTH_PURE_REV_IN = prove
 (`!(n:num) X x.
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)
        ==> beal_width_pure_rev n x IN
            ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_pure_rev; BEAL_SEGRE_ENC_IN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SEGRE_DEC_IN THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let BEAL_WIDTH_PURE_REV_REV = prove
 (`!(n:num) X x.
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)
        ==> beal_width_pure_rev n (beal_width_pure_rev n x) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SEGRE_DEC_EXT THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `X:idx->bool`] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_REV_IN] THEN
  ASM_SMT_TAC[BEAL_WIDTH_PURE_REV_DEC]);;

let BEAL_WIDTH_PURE_REV_ISO = prove
 (`!g (n:num) X.
        beal_cone_env_is_iso (beal_segre_env g n X) (beal_segre_env g n X)
                             (beal_width_pure_rev n) /\
        beal_cone_env_local (beal_segre_env g n X) (beal_segre_env g n X)
                            (beal_width_pure_rev n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_is_iso; beal_cone_env_local;
              BEAL_SEGRE_ENV_CARRIER; BEAL_SEGRE_ENV_REL] THEN
  SUBGOAL_THEN
   `!si x y.
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\
        y IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)
        ==> ((!b (i:num).
                i < n /\ beal_cone_sector_le (beal_angle_side g b) si
                ==> beal_segre_dec n (beal_width_pure_rev n x) (b,i) =
                    beal_segre_dec n (beal_width_pure_rev n y) (b,i)) <=>
             (!b (i:num).
                i < n /\ beal_cone_sector_le (beal_angle_side g b) si
                ==> beal_segre_dec n x (b,i) = beal_segre_dec n y (b,i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_PURE_REV_DEC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN
    MESON_TAC[BEAL_WIDTH_PURE_REV_IN; BEAL_WIDTH_PURE_REV_REV];
    ASM_SIMP_TAC[BEAL_WIDTH_PURE_REV_IN];
    ASM_SIMP_TAC[BEAL_WIDTH_PURE_REV_IN]]);;

(* The coefficients of a reversed letter (from BEAL_WIDTH_COEFF_REV)       *)
let BEAL_WIDTH_PURE_REV_COEFF = prove
 (`!(ff:(idx)ring) (n:num) y (r:num).
        r < 2 * n - 1
        ==> beal_segre_coeff ff n
              (beal_segre_dec n (beal_width_pure_rev n y))
              (2 * n - 1 - 1 - r) =
            beal_segre_coeff ff n (beal_segre_dec n y) r`,
  ASM_SMT_TAC[BEAL_SEGRE_COEFF_CONGR; BEAL_WIDTH_PURE_REV_DEC;
    BEAL_WIDTH_COEFF_REV]);;

(* Reversing both inputs *)
let BEAL_WIDTH_PURE_COST_REV_LE = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) h k.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff)
        ==> beal_asym_le (FST L)
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_width_pure_pair L g n ff
                    (\j. h (n - 1 - j)) (\r. k (2 * n - 1 - 1 - r))))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_width_pure_pair L g n ff h k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. ring_carrier (ff:(idx)ring)`]
    BEAL_SEGRE_ENVS) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  ABBREV_TAC
   `cm = beal_pc_read_comap (L:beal_series)
           (\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring)))
           (\i:I. beal_segre_env g n (ring_carrier ff))
           (beal_width_pure_pair L g n ff h k)
           (\i:I. beal_width_pure_rev n)` THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series)
      (\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))) cm`
  ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN ASM_SIMP_TAC[BEAL_PC_READ_COMAP; BEAL_WIDTH_PURE_PAIR;
      BEAL_SEGRE_ENV_CARRIER; BEAL_WIDTH_PURE_REV_IN];
    ALL_TAC] THEN
  TRANS_TAC BEAL_ASYM_LE_TRANS `beal_pc_read_cost (L:beal_series) (\i:I. beal_segre_env g
    n (ring_carrier (ff:(idx)ring))) cm` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_COST_MONO THEN
    ASM_SIMP_TAC[BEAL_WIDTH_PURE_PAIR];
    MP_TAC(ISPECL
     [`L:beal_series`;
      `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`;
      `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`;
      `beal_width_pure_pair (L:beal_series) g n ff h k`;
      `\i:I. beal_width_pure_rev n`] BEAL_PC_READ_COST_COMAP) THEN
    ASM_SIMP_TAC[BEAL_WIDTH_PURE_PAIR; BEAL_WIDTH_PURE_REV_ISO;
                 EVENTUALLY_TRUE] THEN
    ASM_SMT_TAC[beal_cone_env_is_iso; BEAL_WIDTH_PURE_REV_ISO; beal_asym_eq]] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[BEAL_PC_READ_LE_IFF] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun rd -> FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ rd)) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=)
    `beal_pc_world_sees:beal_pc_world->beal_probe->beal_val->bool` o fst o strip_comb o
    concl)) THEN
  BEAL_PC_SIMP_TAC[BEAL_WIDTH_PURE_PAIR; BEAL_WIDTH_PURE_REV_ISO; EVENTUALLY_TRUE;
    BEAL_SEGRE_ENV_CARRIER; BEAL_WIDTH_PURE_REV_IN] THEN DISCH_TAC THEN
  BEAL_PC_NORMAL_TAC[BEAL_WIDTH_PURE_PAIR] THEN
  SUBGOAL_THEN
   `beal_segre_vector n (\i:I. (ff:(idx)ring)) (x:beal_val) /\
    beal_segre_vector n (\i:I. (ff:(idx)ring))
      (\(i:I) (w:beal_pc_samples). beal_width_pure_rev n ((x:beal_val) i w))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_VECTOR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_SEES_PAIR] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `g:beal_angle`; `n:num`;
    `ff:(idx)ring`; `h:num->real`; `k:num->real`;
    `\(i:I) (w:beal_pc_samples). beal_width_pure_rev n ((x:beal_val) i w)`]
    BEAL_WIDTH_PURE_SEES_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `n - 1 - j`]) THEN
      ASM_SIMP_TAC[ARITH_RULE `j < n ==> n - 1 - j < n`; beal_segre_get;
                   BEAL_WIDTH_PURE_REV_DEC;
                   ARITH_RULE `j < n ==> n - 1 - (n - 1 - j) = j`];
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `2 * n - 1 - 1 - r`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[beal_segre_prod_coeff; BEAL_WIDTH_PURE_REV_COEFF]]);;

(* The pure (digit, convolution) gradients on both sides *)
let beal_width_pure_plus = new_definition
 `beal_width_pure_plus (L:beal_series) (g:beal_angle) (n:num)
                       (ff:(idx)ring) (H:real) =
    beal_width_pure_pair L g n ff
      (\j. beal_width_ig n H j) (\r. beal_width_og n H H r)`;;

(* beal_width_pure_plus is a reading on the Segre environment *)
let BEAL_WIDTH_PURE_PLUS = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) H.
        beal_pc_series L /\ FINITE (ring_carrier ff)
        ==> beal_pc_read L (\i. beal_segre_env g n (ring_carrier ff))
                         (beal_width_pure_plus L g n ff H)`,
  SIMP_TAC[beal_width_pure_plus; BEAL_WIDTH_PURE_PAIR]);;

(* The reading of the digits at one height is the identity tap of the      *)
(* Segre environment (BEAL_PC_READ_PI_TAP_ID at the atoms)                 *)
let BEAL_WIDTH_PURE_TAP_ID = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) c.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff)
        ==> beal_width_pure_digits L g n ff (\j. c) =
            beal_pc_read_tap L (\i. beal_segre_env g n (ring_carrier ff))
                             (beal_cone_up c) (\(i:I) (x:idx). x)`,
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS_PI; BEAL_PC_READ_PI_TAP_ID; BEAL_PC_ENVS_ATOM;
    RING_CARRIER_NONEMPTY; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    beal_segre_env]);;

let BEAL_WIDTH_PURE_VAL_LE = prove
 (`!(L:beal_series) g (n:num) (ff:(idx)ring) H.
        beal_pc_series L /\ field ff /\ FINITE (ring_carrier ff) /\
        beal_segre_saturated L /\ &0 <= H
        ==> beal_asym_le (FST L)
              (\i. beal_width_val g n H (log(&(CARD(ring_carrier ff)))))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_width_pure_plus L g n ff H))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:beal_angle`; `n:num`; `\i:I. ring_carrier (ff:(idx)ring)`]
    BEAL_SEGRE_ENVS) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_groups (\i:I. ring_additive_group (ff:(idx)ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_groups; RING_ADDITIVE_GROUP;
                    ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= beal_width_center n H` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_CENTER_NONNEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = beal_width_center n H` THEN
  REWRITE_TAC[beal_width_pure_plus] THEN
  SUBGOAL_THEN
   `!t (r:num).
      beal_pc_read (L:beal_series)
        (\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring)))
        (beal_pc_probe_read L (beal_angle_all g)
           (\i:I. ring_additive_group ff)
           (\i:I. beal_segre_env g n (ring_carrier ff))
           (beal_pc_probe_mask L (beal_angle_all g)
              (\i:I. ring_additive_group ff) (beal_angle_mid g) (vec 0)
              (beal_cone_up t))
           (\(i:I) x. beal_segre_coeff ff n (beal_segre_dec n x) r))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
     BEAL_PC_PROBE_MASK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read_interp (L:beal_series)
      (\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))) (&1 / &2)
      (beal_width_pure_pair L g n ff
         (\j. beal_width_ig n H j) (\r. beal_width_og n H H r))
      (beal_width_pure_pair L g n ff
         (\j. beal_width_ig n H (n - 1 - j))
         (\r. beal_width_og n H H (2 * n - 1 - 1 - r)))
      (beal_width_pure_pair L g n ff (\j. c) (\r. c + H))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_width_pure_pair] THEN
    MATCH_MP_TAC BEAL_PC_READ_INTERP_SUP THEN
    ASM_SIMP_TAC[BEAL_WIDTH_PURE_DIGITS; BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WIDTH_PURE_INTERP_DIGITS THEN ASM_SMT_TAC[BEAL_WIDTH_IG_REV];
      MATCH_MP_TAC BEAL_PC_READ_INTERP_FINSET_SUP THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `r:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC BEAL_PC_READ_INTERP_READ_MASK THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
                      BEAL_ANGLE_MID_LE] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_SEGRE_TYPED_OUTPUT];
        ASM_SMT_TAC[BEAL_WIDTH_UP_MID; BEAL_WIDTH_OG_REV]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`;
    `&1 / &2`;
    `beal_width_pure_pair (L:beal_series) g n ff
         (\j. beal_width_ig n H j) (\r. beal_width_og n H H r)`;
    `beal_width_pure_pair (L:beal_series) g n ff
         (\j. beal_width_ig n H (n - 1 - j))
         (\r. beal_width_og n H H (2 * n - 1 - 1 - r))`;
    `beal_width_pure_pair (L:beal_series) g n ff (\j. c) (\r. c + H)`]
    BEAL_PC_READ_INTERP_COST) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_PAIR] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(LABEL_TAC "f5")] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `g:beal_angle`; `n:num`; `ff:(idx)ring`;
    `\j:num. beal_width_ig n H j`; `\r:num. beal_width_og n H H r`]
    BEAL_WIDTH_PURE_COST_REV_LE)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "f6") THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`;
    `beal_pc_read_raise (L:beal_series)
       (\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring)))
       (beal_segre_taps L g n ff H) c`;
    `beal_width_pure_pair (L:beal_series) g n ff (\j. c) (\r. c + H)`]
    BEAL_PC_READ_COST_MONO) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_PAIR; BEAL_PC_READ_RAISE;
               BEAL_WIDTH_PURE_RAISE_LE; BEAL_SEGRE_TAPS] THEN
  DISCH_THEN(LABEL_TAC "f4") THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. beal_segre_env g n (ring_carrier (ff:(idx)ring))`;
    `beal_segre_taps (L:beal_series) g n ff H`; `c:real`]
    BEAL_PC_READ_COST_RAISE) THEN
  ASM_SIMP_TAC[BEAL_SEGRE_TAPS] THEN DISCH_THEN(LABEL_TAC "f2") THEN
  FIRST_ASSUM(MP_TAC o SPECL [`g:beal_angle`; `n:num`; `ff:(idx)ring`; `H:real`] o
    REWRITE_RULE[beal_segre_saturated]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "f1") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:beal_series`; `g:beal_angle`; `n:num`; `ff:(idx)ring`; `\j:num. (c:real)`]
    BEAL_WIDTH_PURE_COST_DIGITS)) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_PURE_TAP_ID] THEN
  DISCH_THEN(LABEL_TAC "f3") THEN
  SUBGOAL_THEN
   `beal_width_val g n H (log(&(CARD(ring_carrier (ff:(idx)ring))))) =
    ((H * beal_angle_omega g) * log (&(CARD (ring_carrier ff)))) *
    ((&2 * &n) * (&1 - &10 * beal_angle_eta g) - sqrt (&2 * &n)) +
    sum ((:bool) CROSS {j:num | j < n})
        (\v:bool#num. c * beal_angle_omega g *
                      log (&(CARD (ring_carrier ff))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[beal_width_val; beal_width_seg; SUM_CONST; FINITE_CROSS;
      FINITE_BOOL; FINITE_NUMSEG_LT; CARD_CROSS; CARD_BOOL; CARD_NUMSEG_LT;
      GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "f1" (fun f1 -> USE_THEN "f2" (fun f2 -> USE_THEN "f3" (fun f3 ->
  USE_THEN "f4" (fun f4 -> USE_THEN "f5" (fun f5 -> USE_THEN "f6" (fun f6 ->
    BEAL_ASYM_ARITH_TAC[f1; f2; f3; f4; f5; f6])))))));;

type_invention_error := false;;
