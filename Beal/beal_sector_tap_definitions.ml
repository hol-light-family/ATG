(* ========================================================================= *)
(* Sector taps, the definitions: the supply predicate of a residue or exact  *)
(* sector tap (beal_pc_world_has_tap_mod), the positive moduli that realize  *)
(* exact taps (beal_stap_seq), and the reading that taps x across the        *)
(* sector J of the cut c at depth d modulo m (beal_pc_read_tap_mod; m = 0    *)
(* denotes an exact tap).                                                    *)
(*                                                                           *)
(*   beal_pc_world_has_tap_mod L k W c d m x                                 *)
(*                                     the supply predicate                  *)
(*                                     (x:I->beal_pc_samples->K)             *)
(*   beal_stap_seq u i                 the moduli of the exact taps          *)
(*                                     (u:(I)net)                            *)
(*   beal_pc_read_tap_mod L k A c d m x                                      *)
(*                                     the reading (A:beal_env, x:idx->K; a  *)
(*                                     reading on the constant family \i. A) *)
(*   ring_additive_group               the value group of a residue tap and  *)
(*     (beal_stap_mod_ring k n),       the residue of x as a value, of       *)
(*   beal_stap_mod_map k n x           Beal/beal_sector_tap_support_mod_o.ml *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field is k:K ring; its integers are the carrier of                  *)
(*   ring_of_integers k (ANT/numfield.ml), whose operations are those of k   *)
(*   (RING_OF_INTEGERS). number_field k is a hypothesis of the statements    *)
(*   that need it (here BEAL_STAP_MOD_RING_GROUPS and BEAL_PC_READ_TAP_MOD). *)
(*   k is an explicit argument, after L.                                     *)
(* - A world value with values in the integers of k has the INFINITE value   *)
(*   type K: x:I->beal_pc_samples->K, with the polymorphic                   *)
(*   beal_pc_world_typed and beal_pc_world_at.                               *)
(* - beal_pc_world_has_tap_mod is the conjunction of three conditions        *)
(*   (BEAL_PC_WORLD_HAS_TAP_MOD_TYPED, _FLOOR, _SEND), preceded by           *)
(*   beal_pc_world L W and !i w. x i w IN ring_carrier (ring_of_integers k). *)
(*   So it is a NORMALIZED predicate, like a probe: it implies that W is a   *)
(*   world of the series and that x is typed                                 *)
(*   (BEAL_PC_WORLD_HAS_TAP_MOD_WORLD, _VAL), and a statement with a         *)
(*   hypothesis beal_pc_world_has_tap_mod needs neither. (For a series L     *)
(*   the two conjuncts follow from the last condition, at the trivial        *)
(*   group, because a probe is normalized; they are written out so that      *)
(*   nobody has to prove it.)                                                *)
(* - The last condition quantifies over the families of finite abelian       *)
(*   groups carried by idx, G:I->(idx)group with beal_pc_groups G, and over  *)
(*   the additive maps ph:I->K->idx with group_homomorphism                  *)
(*   (ring_additive_group (ring_of_integers k),G i) (ph i). That ph i kills  *)
(*   the multiples of m is ph i (ring_mul k (ring_of_num k m) z) =           *)
(*   group_id (G i) for z in the ring of integers. (The variable is ph: phi  *)
(*   is a HOL constant.)                                                     *)
(* - The mask is beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)        *)
(*   (vec 0) (beal_cone_up d): the sector of the probe FIRST, the masked     *)
(*   one after the family.                                                   *)
(* - beal_stap_seq u i: the choice of a function to the naturals that tends  *)
(*   to infinity along u is @, with the existence theorem                    *)
(*   BEAL_COUNTABLE_EXISTS_TENDSTO of Beal/beal_lib_countable.ml. That u is  *)
(*   countably incomplete is the hypothesis ~beal_countable_inter_filter u,  *)
(*   and that u is an ultrafilter is lib_ultrafilter u (in the statements    *)
(*   about a series: FST L with beal_pc_series L).                           *)
(* - beal_pc_read_tap_mod has the two cases m = 0 and ~(m = 0). The value    *)
(*   group of the masked probe is ring_additive_group                        *)
(*   (beal_stap_mod_ring k n) and the map is \y. beal_stap_mod_map k n (x y) *)
(*   (the residue ring on codes, Beal/beal_sector_tap_support_mod_o.ml).     *)
(*   The environment is ONE environment A:beal_env; the reading is a         *)
(*   reading on the constant family \i. A, with the hypotheses               *)
(*   FINITE (beal_cone_env_carrier A), ~(.. = {}), that is                   *)
(*   beal_pc_envs (\i. A). x:idx->K is used on the carrier of A only         *)
(*   (BEAL_PC_READ_TAP_MOD_AGREE).                                           *)
(* - beal_cone_env_typed A (beal_cut_i c) x and, for exact taps,             *)
(*   ~beal_countable_inter_filter (FST L) are not part of the definition of  *)
(*   beal_pc_read_tap_mod; they are hypotheses of the laws                   *)
(*   (Beal/beal_sector_tap_basic.ml, Beal/beal_sector_tap_exact.ml).         *)
(* Theorems.                                                                 *)
(* - BEAL_PC_WORLD_HAS_TAP_MOD_WORLD, _VAL: the normalization; _TYPED,       *)
(*   _FLOOR, _SEND: the three conditions.                                    *)
(* - BEAL_STAP_SEQ_NE_ZERO, BEAL_STAP_SEQ_TENDSTO: the moduli are not zero,  *)
(*   and they tend to infinity along a countably incomplete ultrafilter.     *)
(* - BEAL_STAP_MOD_RING_GROUPS: a family of residue rings with nonzero       *)
(*   moduli is a family of finite abelian groups; it is here and not in the  *)
(*   support file because beal_pc_groups is a constant of the probe          *)
(*   calculus.                                                               *)
(* - BEAL_PC_READ_TAP_MOD_NE_ZERO, _EXACT: the two cases of the definition.  *)
(*   BEAL_PC_READ_TAP_MOD: beal_pc_read_tap_mod is a reading.                *)
(*   BEAL_PC_READ_TAP_MOD_AGREE: it depends on x on the carrier of A only.   *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (the public constants of  *)
(* the probe calculus), Beal/beal_cut.ml (beal_cut, beal_cut_i, beal_cut_j), *)
(* Beal/beal_lib_countable.ml (beal_countable_inter_filter),                 *)
(* Beal/beal_residue.ml (through the support file), the support file         *)
(* Beal/beal_sector_tap_support_mod_o.ml, and                                *)
(* Beal/beal_probe_calculus_reading_laws.ml: the proofs of                   *)
(* BEAL_PC_READ_TAP_MOD and BEAL_PC_READ_TAP_MOD_AGREE use the typing laws   *)
(* BEAL_PC_PROBE_READ, BEAL_PC_PROBE_MASK and BEAL_PC_PROBE_READ_AGREE.      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_cut.ml";;
needs "Beal/beal_lib_countable.ml";;
needs "Beal/beal_residue.ml";;
needs "Beal/beal_sector_tap_support_mod_o.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The supply predicate.                                                     *)
(* ------------------------------------------------------------------------- *)

(* All finite additive images killing the modulus have the corresponding     *)
(* mask; includes typing and tap at zero. Modulus zero denotes an exact      *)
(* tap.                                                                      *)
let beal_pc_world_has_tap_mod = new_definition
 `beal_pc_world_has_tap_mod (L:beal_series) (k:K ring) (W:beal_pc_world)
                            (c:beal_cut) (d:real) (m:num)
                            (x:I->beal_pc_samples->K) <=>
    beal_pc_world L W /\
    (!i w. x i w IN ring_carrier (ring_of_integers k)) /\
    beal_pc_world_typed L W (beal_cut_i c) x /\
    beal_pc_world_at L W (vec 0) x /\
    (!(G:I->(idx)group) (ph:I->K->idx).
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i)) /\
        (!i z. z IN ring_carrier (ring_of_integers k)
               ==> ph i (ring_mul k (ring_of_num k m) z) = group_id (G i))
        ==> beal_pc_world_has W
              (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                                  (vec 0) (beal_cone_up d))
              (\i w. ph i (x i w)))`;;

(* The normalization: W is a world of the series *)
let BEAL_PC_WORLD_HAS_TAP_MOD_WORLD = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_world_has_tap_mod L k W c d m x ==> beal_pc_world L W`,
  SIMP_TAC[beal_pc_world_has_tap_mod]);;

(* The normalization: the values of x are integers of k *)
let BEAL_PC_WORLD_HAS_TAP_MOD_VAL = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_world_has_tap_mod L k W c d m x
        ==> !i w. x i w IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_pc_world_has_tap_mod]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_TYPED = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_world_has_tap_mod L k W c d m x
        ==> beal_pc_world_typed L W (beal_cut_i c) x`,
  SIMP_TAC[beal_pc_world_has_tap_mod]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_FLOOR = prove
 (`!(L:beal_series) (k:K ring) W c d m x.
        beal_pc_world_has_tap_mod L k W c d m x
        ==> beal_pc_world_at L W (vec 0) x`,
  SIMP_TAC[beal_pc_world_has_tap_mod]);;

let BEAL_PC_WORLD_HAS_TAP_MOD_SEND = prove
 (`!(L:beal_series) (k:K ring) W c d m x (G:I->(idx)group) ph.
        beal_pc_world_has_tap_mod L k W c d m x /\
        beal_pc_groups G /\
        (!i. group_homomorphism
               (ring_additive_group (ring_of_integers k),G i) (ph i)) /\
        (!i z. z IN ring_carrier (ring_of_integers k)
               ==> ph i (ring_mul k (ring_of_num k m) z) = group_id (G i))
        ==> beal_pc_world_has W
              (beal_pc_probe_mask L (beal_cut_i c) G (beal_cut_j c)
                                  (vec 0) (beal_cone_up d))
              (\i w. ph i (x i w))`,
  ASM_SMT_TAC[beal_pc_world_has_tap_mod]);;

(* ------------------------------------------------------------------------- *)
(* Positive moduli to realize exact taps.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_stap_seq = new_definition
 `beal_stap_seq (u:(I)net) (i:I) =
    if ~beal_countable_inter_filter u
    then (@f:I->num. lib_tendsto f u sequentially) i + 1
    else 1`;;

let BEAL_STAP_SEQ_NE_ZERO = prove
 (`!(u:(I)net) i. ~(beal_stap_seq u i = 0)`,
  ASM_SMT_TAC[beal_stap_seq]);;

let BEAL_STAP_SEQ_TENDSTO = prove
 (`!u:(I)net.
        lib_ultrafilter u /\ ~beal_countable_inter_filter u
        ==> lib_tendsto (beal_stap_seq u) u sequentially`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY] THEN
  ASM_REWRITE_TAC[beal_stap_seq] THEN
  MP_TAC(ISPEC `u:(I)net` BEAL_COUNTABLE_EXISTS_TENDSTO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ASM_SMT_TAC[BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY; EVENTUALLY_MONO]);;

(* Residue rings with nonzero moduli are a family of finite abelian groups   *)
(* (for beal_stap_seq use BEAL_STAP_SEQ_NE_ZERO)                             *)
let BEAL_STAP_MOD_RING_GROUPS = prove
 (`!(k:K ring) (m:I->num).
        number_field k /\ (!i. ~(m i = 0))
        ==> beal_pc_groups
              (\i. ring_additive_group (beal_stap_mod_ring k (m i)))`,
  ASM_SMT_TAC[beal_pc_groups; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
    BEAL_STAP_MOD_RING_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The reading.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Tap x across the sector J of c at depth d, modulo m; m = 0 denotes an     *)
(* exact tap                                                                 *)
let beal_pc_read_tap_mod = new_definition
 `beal_pc_read_tap_mod (L:beal_series) (k:K ring) (A:beal_env) (c:beal_cut)
                       (d:real) (m:num) (x:idx->K) =
    if m = 0 then
      beal_pc_probe_read L (beal_cut_i c)
        (\i. ring_additive_group
               (beal_stap_mod_ring k (beal_stap_seq (FST L) i)))
        (\i. A)
        (beal_pc_probe_mask L (beal_cut_i c)
           (\i. ring_additive_group
                  (beal_stap_mod_ring k (beal_stap_seq (FST L) i)))
           (beal_cut_j c) (vec 0) (beal_cone_up d))
        (\i y. beal_stap_mod_map k (beal_stap_seq (FST L) i) (x y))
    else
      beal_pc_probe_read L (beal_cut_i c)
        (\i. ring_additive_group (beal_stap_mod_ring k m)) (\i. A)
        (beal_pc_probe_mask L (beal_cut_i c)
           (\i. ring_additive_group (beal_stap_mod_ring k m))
           (beal_cut_j c) (vec 0) (beal_cone_up d))
        (\i y. beal_stap_mod_map k m (x y))`;;

let BEAL_PC_READ_TAP_MOD_NE_ZERO = prove
 (`!(L:beal_series) (k:K ring) A c d m x.
        ~(m = 0)
        ==> beal_pc_read_tap_mod L k A c d m x =
            beal_pc_probe_read L (beal_cut_i c)
              (\i. ring_additive_group (beal_stap_mod_ring k m)) (\i. A)
              (beal_pc_probe_mask L (beal_cut_i c)
                 (\i. ring_additive_group (beal_stap_mod_ring k m))
                 (beal_cut_j c) (vec 0) (beal_cone_up d))
              (\i y. beal_stap_mod_map k m (x y))`,
  SIMP_TAC[beal_pc_read_tap_mod]);;

let BEAL_PC_READ_TAP_MOD_EXACT = prove
 (`!(L:beal_series) (k:K ring) A c d x.
        beal_pc_read_tap_mod L k A c d 0 x =
        beal_pc_probe_read L (beal_cut_i c)
          (\i. ring_additive_group
                 (beal_stap_mod_ring k (beal_stap_seq (FST L) i)))
          (\i. A)
          (beal_pc_probe_mask L (beal_cut_i c)
             (\i. ring_additive_group
                    (beal_stap_mod_ring k (beal_stap_seq (FST L) i)))
             (beal_cut_j c) (vec 0) (beal_cone_up d))
          (\i y. beal_stap_mod_map k (beal_stap_seq (FST L) i) (x y))`,
  REWRITE_TAC[beal_pc_read_tap_mod]);;

(* beal_pc_read_tap_mod L k A c d m x is a reading on the constant family    *)
(* \i. A. No hypothesis on the cut, the depth or the modulus.                *)
let BEAL_PC_READ_TAP_MOD = prove
 (`!(L:beal_series) (k:K ring) A c d m x.
        beal_pc_series L /\ number_field k /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!y. y IN beal_cone_env_carrier A
             ==> x y IN ring_carrier (ring_of_integers k))
        ==> beal_pc_read L (\i. A) (beal_pc_read_tap_mod L k A c d m x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_read_tap_mod] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[BEAL_PC_PROBE_READ; beal_pc_envs;
    RING_ADDITIVE_GROUP; BEAL_PC_PROBE_MASK; BEAL_STAP_MOD_RING_GROUPS;
    BEAL_STAP_SEQ_NE_ZERO; BEAL_STAP_MOD_MAP_IN]);;

(* beal_pc_read_tap_mod depends on x on the carrier of A only *)
let BEAL_PC_READ_TAP_MOD_AGREE = prove
 (`!(L:beal_series) (k:K ring) A c d m x x'.
        (!y. y IN beal_cone_env_carrier A ==> x y = x' y)
        ==> beal_pc_read_tap_mod L k A c d m x =
            beal_pc_read_tap_mod L k A c d m x'`,
  ASM_SMT_TAC[beal_pc_read_tap_mod; BEAL_PC_PROBE_READ_AGREE]);;

type_invention_error := false;;
