(* ========================================================================= *)
(* The vocabulary of the Segre bound for one convolution gate: the           *)
(* environment of 2 n independent inputs in the left and the right sector of *)
(* an angle, the reading that asks a probe on every coefficient of the       *)
(* product of the two short polynomials, the taps at height h masked to the  *)
(* middle sector, and the proposition beal_segre_saturated (the Segre bound  *)
(* with square-root and angular losses, for every finite field).             *)
(*                                                                           *)
(*   beal_segre_env g n X             the environment (X the carrier of the  *)
(*                                    inputs)                                *)
(*   BEAL_SEGRE_TYPED                 beal_cone_env_typed for the            *)
(*                                    environment at beal_angle_all g        *)
(*   beal_segre_outputs L g n R P     the reading that asks the probe P on   *)
(*                                    every coefficient of the product       *)
(*   beal_segre_taps L g n ff h       the taps at height h masked to the     *)
(*                                    middle sector                          *)
(*   beal_segre_saturated L           the Segre bound                        *)
(*   beal_segre_dec n x : bool#num->idx   the function coded by x            *)
(*   beal_segre_enc n f : idx             the code of f : bool#num->idx      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set of the 2 n inputs (a side b and a number i < n) is the    *)
(*   set of codes ixprod (ixnums 2) (ixnums n), with false = Ixn 0 and       *)
(*   true = Ixn 1 (the convention of Beal/beal_packet.ml); the code of (b,i) *)
(*   is ixpair (if b then Ixn 1 else Ixn 0) (Ixn i). A function from the     *)
(*   indices to a ring R is a code in                                        *)
(*   ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X), X the carrier of R (the    *)
(*   carrier of beal_cone_env_pi). beal_segre_dec n x z is the value at      *)
(*   z:bool#num of the function coded by x (the form that beal_segre_coeff   *)
(*   takes), and beal_segre_enc n f the code of f; they are inverse on the   *)
(*   codes and for the indices (b,i) with i < n (BEAL_SEGRE_DEC_ENC,         *)
(*   _ENC_DEC).                                                              *)
(* - beal_segre_env takes the carrier X:idx->bool of the ring (the ring      *)
(*   structure plays no part); the environments of a family R of rings are   *)
(*   \i. beal_segre_env g n (ring_carrier (R i)).                            *)
(* - A family of finite commutative rings is R:I->(idx)ring with             *)
(*   !i. FINITE (ring_carrier (R i)); the probes on it live on the groups    *)
(*   \i. ring_additive_group (R i). The ring of the taps is ff:(idx)ring (F  *)
(*   is a HOL constant).                                                     *)
(* - Probes and readings are the normalized predicates of the probe          *)
(*   calculus; the series L, the sector beal_angle_all g and the families    *)
(*   are explicit arguments of its constants. The sup over the 2 n - 1       *)
(*   coefficients is beal_pc_read_fsup over {k | k < 2 * n - 1} (the bottom  *)
(*   reading for n = 0); the point 0 of the plane is vec 0, the point up h   *)
(*   is beal_cone_up h.                                                      *)
(* - beal_segre_saturated: the quantifier over all finite fields is the      *)
(*   quantifier over all ff:(idx)ring with field ff and                      *)
(*   FINITE (ring_carrier ff) (every finite field has a copy on idx:         *)
(*   beal_ix_ring of Beal/beal_lib_ix.ml); that the constant a is            *)
(*   asymptotically at most x is beal_asym_le (FST L) (\i. a) x; the         *)
(*   logarithm of the number of elements of the field is                     *)
(*   log(&(CARD(ring_carrier ff))), covered by the two hypotheses (a finite  *)
(*   field has at least two elements); the square root has a nonnegative     *)
(*   argument.                                                               *)
(* - BEAL_SEGRE_TYPED holds for every function f:idx->B and every set X:     *)
(*   the relation of the environment at beal_angle_all g is equality on the  *)
(*   carrier.                                                                *)
(* Further theorems.                                                         *)
(* - The coding: BEAL_SEGRE_IX_IN, _IX_PROJ, _FORALL_IX (the index set),     *)
(*   BEAL_SEGRE_DEC_PAIR, _DEC_ENC, _ENC_IN, _DEC_IN, _ENC_DEC, _DEC_EXT.    *)
(* - BEAL_SEGRE_ENV_CARRIER, BEAL_SEGRE_ENV_REL (the carrier and the         *)
(*   relation of the environment), BEAL_SEGRE_ENVS (the carriers of a        *)
(*   family are finite and not empty, in the form beal_pc_envs),             *)
(*   BEAL_SEGRE_ENVS_RING (the same for the carriers of finite rings).       *)
(* - BEAL_SEGRE_OUTPUTS, BEAL_SEGRE_TAPS: the typing of the two readings.    *)
(*   Their proofs use the typing laws of the probe calculus                  *)
(*   (BEAL_PC_READ_FSUP, BEAL_PC_PROBE_READ, BEAL_PC_PROBE_MASK), which are  *)
(*   in the law files Beal/beal_probe_calculus_reading_laws_*.ml, not in the *)
(*   definitions file: hence the needs line of                               *)
(*   Beal/beal_probe_calculus_reading_laws.ml (no cycle: the law files do    *)
(*   not need this file).                                                    *)
(* Inputs: Beal/beal_segre_coefficients.ml (beal_segre_coeff);               *)
(* Beal/beal_angle.ml (the type beal_angle, beal_angle_side, _all, _mid,     *)
(* _omega, _eta, BEAL_ANGLE_SIDE_LE);                                        *)
(* Beal/beal_probe_calculus_definitions.ml (the public constants of the      *)
(* probe calculus: beal_pc_read_fsup,                                        *)
(* beal_pc_probe_read, beal_pc_probe_mask, beal_pc_read_cost, beal_pc_read,  *)
(* beal_pc_probe, beal_pc_series, beal_pc_envs; through it                   *)
(* Beal/beal_cone_environment.ml, Beal/beal_asymptotic.ml);                  *)
(* Beal/beal_probe_calculus_reading_laws.ml (the typing laws of fsup, read   *)
(* and mask, for the two typing statements only).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_coefficients.ml";;
needs "Beal/beal_angle.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The coding of the functions on the indices (b,i), i < n.                  *)
(* ------------------------------------------------------------------------- *)

(* The function bool#num->idx coded by x *)
let beal_segre_dec = new_definition
 `beal_segre_dec (n:num) (x:idx) (z:bool#num) =
    ixapp (ixprod (ixnums 2) (ixnums n)) x
          (ixpair (if FST z then Ixn 1 else Ixn 0) (Ixn (SND z)))`;;

(* The code of a function bool#num->idx *)
let beal_segre_enc = new_definition
 `beal_segre_enc (n:num) (f:bool#num->idx) =
    ixfun (ixprod (ixnums 2) (ixnums n))
          (\k. f ((ixfst k = Ixn 1),(@i. ixsnd k = Ixn i)))`;;

(* The codes of the indices (b,i), i < n *)
let BEAL_SEGRE_IX_IN = prove
 (`!n b i. ixpair (if b then Ixn 1 else Ixn 0) (Ixn i) IN
           ixprod (ixnums 2) (ixnums n) <=> i < n`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

(* The index (b,i) from its code *)
let BEAL_SEGRE_IX_PROJ = prove
 (`!b i. (ixfst (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i)) = Ixn 1 <=>
          b) /\
         (@j. ixsnd (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i)) = Ixn j) =
         i`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

(* Every element of the index set is the code of an index (b,i), i < n *)
let BEAL_SEGRE_FORALL_IX = prove
 (`!n P. (!k. k IN ixprod (ixnums 2) (ixnums n) ==> P k) <=>
         (!b i. i < n
                ==> P (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i)))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[BEAL_SEGRE_IX_IN];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
    ASM_SMT_TAC[]]);;

(* The value at an index (b,i) *)
let BEAL_SEGRE_DEC_PAIR = prove
 (`!n x b i. beal_segre_dec n x (b,i) =
             ixapp (ixprod (ixnums 2) (ixnums n)) x
                   (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i))`,
  REWRITE_TAC[beal_segre_dec]);;

let BEAL_SEGRE_DEC_ENC = prove
 (`!n f b i. i < n ==> beal_segre_dec n (beal_segre_enc n f) (b,i) = f (b,i)`,
  ASM_SMT_TAC[beal_segre_dec; beal_segre_enc; TR_BASIC_IXAPP_IXFUN;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_IX_IN;
    BEAL_SEGRE_IX_PROJ]);;

let BEAL_SEGRE_ENC_IN = prove
 (`!n X f. beal_segre_enc n f IN
           ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) <=>
           !b i. i < n ==> f (b,i) IN X`,
  ASM_SIMP_TAC[beal_segre_enc; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ]);;

let BEAL_SEGRE_DEC_IN = prove
 (`!n X x b i.
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\ i < n
        ==> beal_segre_dec n x (b,i) IN X`,
  ASM_SMT_TAC[beal_segre_dec; TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_IX_IN]);;

let BEAL_SEGRE_ENC_DEC = prove
 (`!n X x. x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)
           ==> beal_segre_enc n (beal_segre_dec n x) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ixprod (ixnums 2) (ixnums n)`; `\k:idx. (X:idx->bool)`; `x:idx`]
   TR_BASIC_IXFUN_IXAPP) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  ASM_SIMP_TAC[beal_segre_enc; TR_BASIC_IXFUN_EQ; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ;
    beal_segre_dec]);;

(* Codes with the same values at the indices (b,i), i < n, are equal *)
let BEAL_SEGRE_DEC_EXT = prove
 (`!n X x y.
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\
        y IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\
        (!b i. i < n ==> beal_segre_dec n x (b,i) = beal_segre_dec n y (b,i))
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ixprod (ixnums 2) (ixnums n)`; `\k:idx. (X:idx->bool)`;
    `\k:idx. (X:idx->bool)`; `x:idx`; `y:idx`] TR_BASIC_IXPI_EXT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS;
    BEAL_SEGRE_FORALL_IX; GSYM BEAL_SEGRE_DEC_PAIR]);;

(* ------------------------------------------------------------------------- *)
(* The environment.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The environment: independent inputs in the left and the right sector *)
let beal_segre_env = new_definition
 `beal_segre_env (g:beal_angle) (n:num) (X:idx->bool) =
    beal_cone_env_pi (ixprod (ixnums 2) (ixnums n))
      (\k. beal_cone_env_atom (beal_angle_side g (ixfst k = Ixn 1)) X)`;;

(* The carrier of the environment: the codes of the functions into X *)
let BEAL_SEGRE_ENV_CARRIER = prove
 (`!g n X. beal_cone_env_carrier (beal_segre_env g n X) =
           ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X)`,
  ASM_SIMP_TAC[beal_segre_env; BEAL_CONE_ENV_PI; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ENV_ATOM]);;

(* The relation of the environment: agreement at the inputs whose side is    *)
(* inside the sector                                                         *)
let BEAL_SEGRE_ENV_REL = prove
 (`!g n X si x y.
        beal_cone_env_rel (beal_segre_env g n X) si x y <=>
        x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\
        y IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k. X) /\
        !b i. i < n /\ beal_cone_sector_le (beal_angle_side g b) si
              ==> beal_segre_dec n x (b,i) = beal_segre_dec n y (b,i)`,
  REPEAT GEN_TAC THEN SIMP_TAC[beal_segre_env; BEAL_CONE_ENV_PI;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_CONE_ENV_ATOM;
    BEAL_SEGRE_FORALL_IX; BEAL_SEGRE_IX_PROJ; GSYM BEAL_SEGRE_DEC_PAIR] THEN
  ASM_CASES_TAC
   `x IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k:idx. (X:idx->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `y IN ixpi (ixprod (ixnums 2) (ixnums n)) (\k:idx. (X:idx->bool))` THEN
  ASM_SIMP_TAC[BEAL_SEGRE_DEC_IN] THEN MESON_TAC[]);;

(* beal_pc_envs for a family of finite carriers that are not empty *)
let BEAL_SEGRE_ENVS = prove
 (`!g n (X:I->idx->bool).
        (!i. FINITE (X i) /\ ~(X i = {}))
        ==> beal_pc_envs (\i. beal_segre_env g n (X i))`,
  ASM_SMT_TAC[beal_pc_envs; BEAL_SEGRE_ENV_CARRIER; TR_BASIC_FINITE_IXPI;
    TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; TR_BASIC_IXPI_EQ_EMPTY]);;

let BEAL_SEGRE_TYPED = prove
 (`!g n X (f:idx->B).
        beal_cone_env_typed (beal_segre_env g n X) (beal_angle_all g) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_env_typed; BEAL_SEGRE_ENV_REL;
              BEAL_ANGLE_SIDE_LE] THEN
  ASM_SMT_TAC[BEAL_SEGRE_DEC_EXT]);;

(* ------------------------------------------------------------------------- *)
(* The readings.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The outputs: read the probe P on each output coordinate *)
let beal_segre_outputs = new_definition
 `beal_segre_outputs (L:beal_series) (g:beal_angle) (n:num)
                     (R:I->(idx)ring) (P:beal_probe) =
    beal_pc_read_fsup L (\i. beal_segre_env g n (ring_carrier (R i)))
      {k | k < 2 * n - 1}
      (\k. beal_pc_probe_read L (beal_angle_all g)
             (\i. ring_additive_group (R i))
             (\i. beal_segre_env g n (ring_carrier (R i))) P
             (\i x. beal_segre_coeff (R i) n (beal_segre_dec n x) k))`;;

(* The environments of a family of finite rings *)
let BEAL_SEGRE_ENVS_RING = prove
 (`!g n (R:I->(idx)ring).
        (!i. FINITE (ring_carrier (R i)))
        ==> beal_pc_envs (\i. beal_segre_env g n (ring_carrier (R i)))`,
  ASM_SIMP_TAC[BEAL_SEGRE_ENVS; RING_CARRIER_NONEMPTY]);;

(* The typing of the outputs *)
let BEAL_SEGRE_OUTPUTS = prove
 (`!(L:beal_series) g n (R:I->(idx)ring) P.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (R i))) /\
        beal_pc_probe L (beal_angle_all g) (\i. ring_additive_group (R i)) P
        ==> beal_pc_read L (\i. beal_segre_env g n (ring_carrier (R i)))
                         (beal_segre_outputs L g n R P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_outputs] THEN
  MATCH_MP_TAC BEAL_PC_READ_FSUP THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; BEAL_SEGRE_ENVS_RING] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF;
    BEAL_SEGRE_ENVS_RING]);;

(* The taps: output taps at height h, masked to the middle sector *)
let beal_segre_taps = new_definition
 `beal_segre_taps (L:beal_series) (g:beal_angle) (n:num) (ff:(idx)ring)
                  (h:real) =
    beal_segre_outputs L g n (\i:I. ff)
      (beal_pc_probe_mask L (beal_angle_all g)
         (\i. ring_additive_group ff) (beal_angle_mid g) (vec 0)
         (beal_cone_up h))`;;

(* The typing of the taps *)
let BEAL_SEGRE_TAPS = prove
 (`!(L:beal_series) g n (ff:(idx)ring) h.
        beal_pc_series L /\ FINITE (ring_carrier ff)
        ==> beal_pc_read L (\i:I. beal_segre_env g n (ring_carrier ff))
                         (beal_segre_taps L g n ff h)`,
  ASM_SMT_TAC[beal_segre_taps; BEAL_SEGRE_OUTPUTS; BEAL_PC_PROBE_MASK;
    beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP]);;

(* The Segre bound with square-root and angular losses *)
let beal_segre_saturated = new_definition
 `beal_segre_saturated (L:beal_series) <=>
    !g n (ff:(idx)ring) h.
        field ff /\ FINITE (ring_carrier ff) /\ &0 <= h
        ==> beal_asym_le (FST L)
              (\i:I. ((h * beal_angle_omega g) *
                      log(&(CARD(ring_carrier ff)))) *
                     ((&2 * &n) * (&1 - &10 * beal_angle_eta g) -
                      sqrt(&2 * &n)))
              (beal_pc_read_cost L
                 (\i. beal_segre_env g n (ring_carrier ff))
                 (beal_segre_taps L g n ff h))`;;

type_invention_error := false;;
