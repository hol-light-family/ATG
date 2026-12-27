(* ========================================================================= *)
(* The digit taps and the prefix taps of a width step in a world of any      *)
(* series: the heights of the input taps, the unexpanded part of an          *)
(* assignment of the large packet, its new digits at one prime, the prefix   *)
(* of an output of the large packet, the masked probe of an output digit,    *)
(* the predicates beal_width_run_given, beal_width_run_prefixes,             *)
(* beal_width_run_loaded, and the theorems that the carries are supplied by  *)
(* the input taps, so that prefixes are equivalent to pure convolution       *)
(* coefficients (BEAL_WIDTH_RUN_LOADED_PREFIX_IFF), and that bumped input    *)
(* taps give all prefixes (BEAL_WIDTH_RUN_OF_BUMP).                          *)
(*                                                                           *)
(*   beal_width_setup_inp P s i j, beal_width_setup_bump P H i j             *)
(*                                 the heights of the input taps             *)
(*   beal_width_run_ori A z        the unexpanded part of the assignment z   *)
(*   beal_width_run_digits P A a i z (b,j)                                   *)
(*                                 the new digits of z at the prime i        *)
(*   beal_width_run_pfx k D P A r a i n z                                    *)
(*                                 the prefix of the output n of the large   *)
(*                                 packet                                    *)
(*   beal_width_run_mask L P r G s i n                                       *)
(*                                 the masked probe of the output digit n    *)
(*   beal_width_run_given L P A W x h                                        *)
(*                                 the digits of x are tapped at the heights *)
(*                                 h                                         *)
(*   beal_width_run_prefixes L k D P A r W x s                               *)
(*                                 the world has every prefix of x at its    *)
(*                                 mask                                      *)
(*   beal_width_run_loaded L k D P A r W x s                                 *)
(*                                 three conditions: beal_pc_world_assigns   *)
(*                                 for x at the environment of the large     *)
(*                                 packet, beal_width_run_hh r <= s, and     *)
(*                                 beal_width_run_given at the heights       *)
(*                                 beal_width_setup_inp P s                  *)
(*     BEAL_WIDTH_RUN_LOADED_AX, _HIGH, _GIVEN                               *)
(*     BEAL_WIDTH_RUN_TYPED, _HAS_SUM, _HAS_IFF_OF_SUB                       *)
(*     BEAL_WIDTH_RUN_LOADED_NONNEG, _BOTTOM, _LOW, _PART, _PREFIX_IFF       *)
(*     BEAL_WIDTH_RUN_OF_BUMP                                                *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_gradient.ml, Beal/beal_width_cross.ml and   *)
(* Beal/beal_packet.ml).                                                     *)
(* - The series is any L:beal_series, W:beal_pc_world a world of it, and a   *)
(*   value x of assignments of the large packet is x:beal_val with the       *)
(*   typing beal_pc_val                                                      *)
(*   (\z. beal_packet_assign A (beal_width_run_large k D P r)) x. In         *)
(*   \z w. .. the variable z is the index of the series and w the sample.    *)
(* - An assignment z of the large packet has the letters                     *)
(*   beal_packet_letter A z a b in the alphabet of the expanded leaf, the    *)
(*   set ixprod (alphabet of beal_width_run_l r a)                           *)
(*   (beal_width_low_digits k L q): the two components of a letter are ixfst *)
(*   and ixsnd of it (BEAL_WIDTH_RUN_LARGE_LETTER).                          *)
(* - The digits are the FUNCTION                                             *)
(*   beal_width_run_digits P A a i z : bool#num->idx, the form that          *)
(*   beal_segre_coeff takes (it is the argument of beal_segre_coeff in       *)
(*   BEAL_WIDTH_SETUP_CARRY up to beta conversion); as a point of the Segre  *)
(*   environment (Beal/beal_width_step.ml) it is                             *)
(*   beal_segre_enc (beal_width_setup_n P i) of it.                          *)
(* - The index of an input digit at i is j:num with                          *)
(*   j < beal_width_setup_n P i; the index of an output is n:num with        *)
(*   n < 2 * beal_width_setup_n P i - 1 (k is the field); the heights are    *)
(*   h:idx->num->real.                                                       *)
(* - The value groups are ring_additive_group                                *)
(*   (beal_width_low_prefix k L i b) for a prefix ring and                   *)
(*   ring_additive_group (beal_width_res k (beal_width_low_v L i)) for a     *)
(*   residue field, constant families \z. .. The family G of value groups    *)
(*   is an explicit argument of beal_width_run_mask; in                      *)
(*   beal_width_run_prefixes and on the left of                              *)
(*   BEAL_WIDTH_RUN_LOADED_PREFIX_IFF it is the prefix group, on the right   *)
(*   the residue field.                                                      *)
(* - The three predicates quantify over a, i, j, n relative to A, the index  *)
(*   set of the factorization and the bounds. They do not contain the        *)
(*   validity of the world, the setup or the run: the statements about them  *)
(*   have beal_pc_series L, beal_pc_world L W, number_field k, the validity  *)
(*   of the setup and of the run, and the typing of x where they need them.  *)
(* - BEAL_WIDTH_RUN_HAS_SUM, _HAS_IFF_OF_SUB: the value group is a group     *)
(*   Y:(idx)group on codes (finite and abelian by the hypothesis that tt is  *)
(*   a probe on the constant family); the sum is group_sum Y J over a finite *)
(*   set J of any type; f - g is beal_pc_val_sub. The probe is tt (T is a    *)
(*   HOL constant).                                                          *)
(* - BEAL_WIDTH_RUN_HAS_IFF_OF_SUB has the typing of the two values f and g  *)
(*   (without it the two sides differ outside the carrier).                  *)
(* - In BEAL_WIDTH_RUN_TYPED, BEAL_WIDTH_RUN_LOADED_BOTTOM, _LOW the         *)
(*   function f on the alphabet of a leaf (on the digit strings) is          *)
(*   f:idx->Y, any type Y, with no typing (it is only applied).              *)
(* The typing of the operations: BEAL_WIDTH_RUN_LARGE_LETTER (the two        *)
(* components of a letter of the large packet), BEAL_WIDTH_RUN_ORI,          *)
(* _ORI_LETTER (the unexpanded part is an assignment of the old packet, with *)
(* its letters), BEAL_WIDTH_RUN_DIGITS (the digits are residues),            *)
(* BEAL_WIDTH_RUN_PFX (the prefix lies in the prefix ring),                  *)
(* BEAL_WIDTH_RUN_MASK (the mask is a probe).                                *)
(* Inputs: Beal/beal_width_cross.ml (beal_width_side; through it             *)
(* Beal/beal_width_gradient.ml, the setup, the low digits, the probe         *)
(* interface and its public laws).                                           *)
(* Lemmas of the proofs: BEAL_WIDTH_PREFIXES_GROUPS (the additive groups of  *)
(* a prefix ring and of a residue field are value groups of probes),         *)
(* _LETTER (the two components of a letter of the large packet: an integral  *)
(* signal and a digit string), _CARRY (BEAL_WIDTH_SETUP_CARRY at the letters *)
(* of an assignment: the prefix is the inserted coefficient plus the         *)
(* correction terms), BEAL_WIDTH_PREFIXES_SUMMAND (one correction term is    *)
(* supplied at the mask), _DIGIT_SIDE (a digit tapped at the bumped height   *)
(* is a side value), _PRODUCT (one product of the coefficient is supplied at *)
(* the mask).                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_cross.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The heights of the input taps.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_width_setup_inp = new_definition
 `beal_width_setup_inp (P:beal_width_setup) (s:real) (i:idx) (j:num) =
    beal_width_widen (beal_width_setup_angle P)
      (beal_width_ig (beal_width_setup_n P i) s j)`;;

let beal_width_setup_bump = new_definition
 `beal_width_setup_bump (P:beal_width_setup) (H:real) (i:idx) (j:num) =
    beal_width_cap (beal_width_setup_angle P) (beal_width_setup_n P i) H j`;;

(* ------------------------------------------------------------------------- *)
(* The parts of an assignment of the large packet.                           *)
(* ------------------------------------------------------------------------- *)

(* The unexpanded part of the assignment *)
let beal_width_run_ori = new_definition
 `beal_width_run_ori (A:idx->bool) (z:idx) =
    beal_packet_assign_mk A (\a b. ixfst (beal_packet_letter A z a b))`;;

(* The new digits at one prime *)
let beal_width_run_digits = new_definition
 `beal_width_run_digits (P:beal_width_setup) (A:idx->bool) (a:idx) (i:idx)
                        (z:idx) (u:bool#num) =
    beal_width_low_digit (beal_width_setup_l P) (beal_width_setup_q P)
      (ixsnd (beal_packet_letter A z a (FST u))) i (SND u)`;;

(* The actual prefix on one packet (n is the index of the output) *)
let beal_width_run_pfx = new_definition
 `beal_width_run_pfx (k:K ring) (D:num) (P:beal_width_setup) (A:idx->bool)
                     (r:beal_width_run) (a:idx) (i:idx) (n:num) (z:idx) =
    beal_width_low_clip k (beal_width_setup_l P) i
      (n DIV beal_width_setup_q P)
      (beal_packet_out k (beal_width_setup_q P) A
         (beal_width_run_large k D P r) a (beal_width_setup_slot P n) z)`;;

(* The masked probe of an output digit (G is the family of value groups) *)
let beal_width_run_mask = new_definition
 `beal_width_run_mask (L:beal_series) (P:beal_width_setup)
                      (r:beal_width_run) (G:I->(idx)group) (s:real) (i:idx)
                      (n:num) =
    beal_pc_probe_mask L (beal_angle_all (beal_width_setup_angle P)) G
      (beal_angle_mid (beal_width_setup_angle P)) (vec 0)
      (beal_cone_up
         (beal_width_og (beal_width_setup_n P i) s (beal_width_run_hh r) n))`;;

let beal_width_run_given = new_definition
 `beal_width_run_given (L:beal_series) (P:beal_width_setup) (A:idx->bool)
                       (W:beal_pc_world) (x:beal_val) (h:idx->num->real) <=>
    !a i b (j:num).
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P) /\
        j < beal_width_setup_n P i
        ==> beal_pc_world_at L W (beal_cone_up (h i j))
              (\z w. beal_width_run_digits P A a i (x z w) (b,j))`;;

let beal_width_run_prefixes = new_definition
 `beal_width_run_prefixes (L:beal_series) (k:K ring) (D:num)
                          (P:beal_width_setup) (A:idx->bool)
                          (r:beal_width_run) (W:beal_pc_world) (x:beal_val)
                          (s:real) <=>
    !a i (n:num).
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P) /\
        n < 2 * beal_width_setup_n P i - 1
        ==> beal_pc_world_has W
              (beal_width_run_mask L P r
                 (\z. ring_additive_group
                        (beal_width_low_prefix k (beal_width_setup_l P) i
                           (n DIV beal_width_setup_q P)))
                 s i n)
              (\z w. beal_width_run_pfx k D P A r a i n (x z w))`;;

(* Three conditions (BEAL_WIDTH_RUN_LOADED_AX, _HIGH, _GIVEN) *)
let beal_width_run_loaded = new_definition
 `beal_width_run_loaded (L:beal_series) (k:K ring) (D:num)
                        (P:beal_width_setup) (A:idx->bool)
                        (r:beal_width_run) (W:beal_pc_world) (x:beal_val)
                        (s:real) <=>
    beal_pc_world_assigns L W
      (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
    beal_width_run_hh r <= s /\
    beal_width_run_given L P A W x (beal_width_setup_inp P s)`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the operations.                                             *)
(* ------------------------------------------------------------------------- *)

(* The two components of a letter of the large packet *)
let BEAL_WIDTH_RUN_LARGE_LETTER = prove
 (`!(k:K ring) D P A r z a b.
        FINITE A /\ a IN A /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> ixfst (beal_packet_letter A z a b) IN
            beal_packet_leaf_alpha (beal_width_run_l r a) /\
            ixsnd (beal_packet_letter A z a b) IN
            beal_width_low_digits k (beal_width_setup_l P)
                                  (beal_width_setup_q P)`,
  ASM_SMT_TAC[BEAL_PACKET_LETTER; BEAL_WIDTH_RUN_LARGE_CLAUSES; BEAL_WIDTH_SETUP_EXPAND_CLAUSES;
    TR_BASIC_IXPROD_FST_SND]);;

(* The unexpanded part is an assignment of the old packet *)
let BEAL_WIDTH_RUN_ORI = prove
 (`!(k:K ring) D P A r z.
        FINITE A /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> beal_width_run_ori A z IN
            beal_packet_assign A (beal_width_run_old k P r)`,
  ASM_SMT_TAC[beal_width_run_ori; BEAL_PACKET_ASSIGN_MK; BEAL_WIDTH_RUN_OLD_CLAUSES;
    BEAL_WIDTH_RUN_LARGE_LETTER]);;

(* The letters of the unexpanded part *)
let BEAL_WIDTH_RUN_ORI_LETTER = prove
 (`!A z a b.
        FINITE A /\ a IN A
        ==> beal_packet_letter A (beal_width_run_ori A z) a b =
            ixfst (beal_packet_letter A z a b)`,
  SIMP_TAC[beal_width_run_ori; BEAL_PACKET_LETTER_MK]);;

(* The digits are residues at the prime i *)
let BEAL_WIDTH_RUN_DIGITS = prove
 (`!(k:K ring) D P A r a i z b (j:num).
        beal_width_setup k D P /\ FINITE A /\ a IN A /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        j < beal_width_setup_n P i /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> beal_width_run_digits P A a i z (b,j) IN
            ring_carrier
              (beal_width_res k (beal_width_low_v (beal_width_setup_l P) i))`,
  ASM_SMT_TAC[beal_width_run_digits; BEAL_WIDTH_LOW_DIGIT; beal_width_setup_n; BEAL_WIDTH_LOW_FIN;
    BEAL_WIDTH_SETUP_LOW; BEAL_WIDTH_RUN_LARGE_LETTER]);;

(* The prefix is an element of the prefix ring (for every z) *)
let BEAL_WIDTH_RUN_PFX = prove
 (`!(k:K ring) D P A r a i (n:num) z.
        number_field k /\ beal_width_setup k D P /\
        i IN beal_width_low_iota (beal_width_setup_l P)
        ==> beal_width_run_pfx k D P A r a i n z IN
            ring_carrier
              (beal_width_low_prefix k (beal_width_setup_l P) i
                 (n DIV beal_width_setup_q P))`,
  ASM_SMT_TAC[beal_width_run_pfx; BEAL_WIDTH_LOW_CLIP_IN; BEAL_PACKET_OUT; BEAL_WIDTH_SETUP_LOW]);;

(* The mask is a probe on the sector all of the angle *)
let BEAL_WIDTH_RUN_MASK = prove
 (`!(L:beal_series) (P:beal_width_setup) (r:beal_width_run) G s i (n:num).
        beal_pc_series L /\ beal_pc_groups G
        ==> beal_pc_probe L (beal_angle_all (beal_width_setup_angle P)) G
                          (beal_width_run_mask L P r G s i n)`,
  SIMP_TAC[beal_width_run_mask; BEAL_PC_PROBE_MASK]);;

let BEAL_WIDTH_RUN_LOADED_AX = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s.
        beal_width_run_loaded L k D P A r W x s
        ==> beal_pc_world_assigns L W
              (\z. beal_packet_env A (beal_width_run_large k D P r)) x`,
  SIMP_TAC[beal_width_run_loaded]);;

let BEAL_WIDTH_RUN_LOADED_HIGH = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s.
        beal_width_run_loaded L k D P A r W x s ==> beal_width_run_hh r <= s`,
  SIMP_TAC[beal_width_run_loaded]);;

let BEAL_WIDTH_RUN_LOADED_GIVEN = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s.
        beal_width_run_loaded L k D P A r W x s
        ==> beal_width_run_given L P A W x (beal_width_setup_inp P s)`,
  SIMP_TAC[beal_width_run_loaded]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on typing and sums.                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_RUN_TYPED = prove
 (`!(L:beal_series) (k:K ring) D P A r W x a b (f:idx->Y).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns L W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        a IN A
        ==> beal_pc_world_typed L W
              (beal_angle_side (beal_width_setup_angle P) b)
              (\z w. f (beal_packet_letter A (x z w) a b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`;
    `(\z:I. beal_packet_env A (beal_width_run_large (k:K ring) D P r))`;
    `beal_angle_side (beal_width_setup_angle (P:beal_width_setup)) b`; `x:beal_val`;
    `\(z:I) (y:idx). (f:idx->Y) (beal_packet_letter A y a b)`]
   BEAL_PC_WORLD_ASSIGNS_TYPED) THEN
  ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PACKET_TYPED_PROJ; BEAL_WIDTH_RUN_LARGE_CLAUSES;
    BEAL_WIDTH_RUN_FINITE; beal_cone_env_typed]);;

let BEAL_WIDTH_RUN_HAS_SUM = prove
 (`!(L:beal_series) W si (Y:(idx)group) tt (J:B->bool) (f:B->beal_val).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_probe L si (\i. Y) tt /\ FINITE J /\
        (!j. j IN J ==> beal_pc_world_has W tt (f j))
        ==> beal_pc_world_has W tt (\i w. group_sum Y J (\j. f j i w))`,
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUM; beal_pc_val_sum]);;

let BEAL_WIDTH_RUN_HAS_IFF_OF_SUB = prove
 (`!(L:beal_series) W si (Y:(idx)group) tt (f:beal_val) (g:beal_val).
        beal_pc_series L /\ beal_pc_probe L si (\i. Y) tt /\
        beal_pc_val (\i. group_carrier Y) f /\
        beal_pc_val (\i. group_carrier Y) g /\
        beal_pc_world_has W tt (beal_pc_val_sub (\i. Y) f g)
        ==> (beal_pc_world_has W tt f <=> beal_pc_world_has W tt g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:idx. a IN group_carrier Y /\ b IN group_carrier Y
              ==> group_mul Y a
                    (group_inv Y (group_mul Y a (group_inv Y b))) = b /\
                  group_mul Y (group_mul Y a (group_inv Y b)) b = a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV_MUL; GROUP_INV; abelian_group; GROUP_MUL_ASSOC;
     GROUP_MUL_LID; GROUP_MUL_LINV; BEAL_PC_PROBE_GROUPS; beal_pc_groups];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `\i:I. (Y:(idx)group)`; `tt:beal_probe`;
      `beal_pc_val_sub (\i:I. (Y:(idx)group)) (f:beal_val)
         (beal_pc_val_sub (\i:I. Y) f (g:beal_val))`; `g:beal_val`]
     BEAL_PC_WORLD_HAS_CONGR) THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_SUB; ALWAYS_EVENTUALLY; beal_pc_val_sub; FUN_EQ_THM];
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`; `si:beal_sector`;
      `\i:I. (Y:(idx)group)`; `tt:beal_probe`;
      `beal_pc_val_add (\i:I. (Y:(idx)group))
         (beal_pc_val_sub (\i:I. Y) (f:beal_val) (g:beal_val)) g`;
      `f:beal_val`]
     BEAL_PC_WORLD_HAS_CONGR) THEN
    ASM_SMT_TAC[beal_pc_val; BEAL_PC_WORLD_HAS_ADD; ALWAYS_EVENTUALLY; beal_pc_val_sub;
      beal_pc_val_add; FUN_EQ_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of beal_width_run_loaded.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_RUN_LOADED_NONNEG = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s.
        beal_width_run k P A r /\ beal_width_run_loaded L k D P A r W x s
        ==> &0 <= s`,
  ASM_SMT_TAC[BEAL_WIDTH_RUN_NONNEG; BEAL_WIDTH_RUN_LOADED_HIGH]);;

(* A side function is tapped at zero *)
let BEAL_WIDTH_RUN_LOADED_BOTTOM = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s a b (f:idx->Y).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded L k D P A r W x s /\ a IN A
        ==> beal_width_side L W (beal_width_setup_angle P) b (&0)
              (\z w. f (beal_packet_letter A (x z w) a b))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_width_side; REAL_LE_REFL; BEAL_WIDTH_WIDEN_ZERO;
              BEAL_CONE_UP_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_AX) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_RUN_TYPED];
    BEAL_PC_MAP_TAC[]]);;

(* The low part is tapped through the height 2 H *)
let BEAL_WIDTH_RUN_LOADED_LOW = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s a b (f:idx->Y).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded L k D P A r W x s /\ a IN A
        ==> beal_width_side L W (beal_width_setup_angle P) b
              (&2 * beal_width_run_hh r)
              (\z w. f (ixsnd (beal_packet_letter A (x z w) a b)))`,
  let at_tac th xs =
    MP_TAC(ISPECL
     ([`L:beal_series`; `W:beal_pc_world`;
       `beal_cone_up
         (beal_width_widen (beal_width_setup_angle (P:beal_width_setup))
                           (&2 * beal_width_run_hh (r:beal_width_run)))`] @
      xs) th) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_AX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  SUBGOAL_THEN `&0 <= s /\ beal_width_run_hh (r:beal_width_run) <= s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_LOADED_HIGH];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_side] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `D:num`; `P:beal_width_setup`;
      `A:idx->bool`; `r:beal_width_run`; `W:beal_pc_world`; `x:beal_val`;
      `a:idx`; `b:bool`; `\y:idx. (f:idx->Y) (ixsnd y)`]
      BEAL_WIDTH_RUN_TYPED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  at_tac BEAL_PC_WORLD_AT_MAP
   [`\(z:I) (w:beal_pc_samples).
        ixsnd (beal_packet_letter A ((x:beal_val) z w) a b)`;
    `\(z:I) (y:idx). (f:idx->Y) y`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!(z:I) (w:beal_pc_samples).
        ixsnd (beal_packet_letter A ((x:beal_val) z w) a b) IN
        beal_width_low_digits (k:K ring) (beal_width_setup_l P)
                              (beal_width_setup_q P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_LARGE_LETTER; beal_pc_val];
    ALL_TAC] THEN
  at_tac BEAL_PC_WORLD_AT_IXPI
   [`beal_width_low_iota (beal_width_setup_l (P:beal_width_setup))`;
    `\(i:idx) (z:I).
        beal_width_words
          (beal_width_low_m (beal_width_setup_l (P:beal_width_setup)) i *
           beal_width_setup_q P)
          (ring_carrier
            (beal_width_res (k:K ring)
               (beal_width_low_v (beal_width_setup_l P) i)))`;
    `\(z:I) (w:beal_pc_samples).
        ixsnd (beal_packet_letter A ((x:beal_val) z w) a b)`] THEN
  ASM_REWRITE_TAC[beal_pc_val] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_width_low_digits]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  at_tac BEAL_PC_WORLD_AT_IXPI
   [`ixnums (beal_width_low_m (beal_width_setup_l (P:beal_width_setup)) i *
             beal_width_setup_q P)`;
    `\(c:idx) (z:I).
        ring_carrier
          (beal_width_res (k:K ring)
             (beal_width_low_v (beal_width_setup_l (P:beal_width_setup)) i))`;
    `\(z:I) (w:beal_pc_samples).
        ixapp (beal_width_low_iota (beal_width_setup_l (P:beal_width_setup)))
              (ixsnd (beal_packet_letter A ((x:beal_val) z w) a b)) i`] THEN
  ASM_REWRITE_TAC[beal_pc_val; TR_BASIC_FINITE_IXNUMS] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:I`; `w:beal_pc_samples`] THEN
    ASM_SMT_TAC[beal_width_words; beal_width_low_digits; TR_BASIC_IXAPP_IN_IXPI];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN X_GEN_TAC `c:idx` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_GIVEN) THEN
  REWRITE_TAC[beal_width_run_given] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:idx`; `i:idx`; `b:bool`; `j:num`]) THEN
  ASM_REWRITE_TAC[beal_width_setup_n; beal_width_run_digits;
                  beal_width_low_digit; beal_width_word] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP; beal_width_setup_inp; BEAL_WIDTH_WIDEN_MONO;
    BEAL_WIDTH_IG_LB; beal_width_setup_n]);;

(* The terms of the carry expansion are side values at the input gradient *)
let BEAL_WIDTH_RUN_LOADED_PART = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s a i b d.
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded L k D P A r W x s /\ a IN A /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        d IN beal_width_setup_idx P i
        ==> beal_width_side L W (beal_width_setup_angle P) b
              (beal_width_ig (beal_width_setup_n P i) s
                             (beal_width_setup_deg P i d))
              (\z w. beal_width_setup_term k D P i
                       (beal_packet_leaf_sig (beal_width_run_l r a)
                          (ixfst (beal_packet_letter A (x z w) a b)))
                       (ixsnd (beal_packet_letter A (x z w) a b)) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_AX) THEN
  UNDISCH_TAC `(d:num+num) IN beal_width_setup_idx (P:beal_width_setup) i` THEN
  REWRITE_TAC[BEAL_WIDTH_SETUP_IDX_CASES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[beal_width_side; beal_width_setup_deg; beal_width_setup_term;
      BEAL_WIDTH_IG_NONNEG; BEAL_WIDTH_RUN_LOADED_NONNEG] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`L:beal_series`; `k:K ring`; `D:num`; `P:beal_width_setup`;
          `A:idx->bool`; `r:beal_width_run`; `W:beal_pc_world`; `x:beal_val`;
          `a:idx`; `b:bool`;
          `\y:idx. ring_mul (ring_of_integers (k:K ring))
                     (ring_pow (ring_of_integers k)
                        (beal_width_low_delta k (beal_width_setup_l P))
                        (c DIV beal_width_setup_q P))
                     (beal_width_low_rep k (beal_width_setup_l P) i
                        (beal_width_low_digit (beal_width_setup_l P)
                           (beal_width_setup_q P) (ixsnd y) i c))`]
         BEAL_WIDTH_RUN_TYPED) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_WIDTH_RUN_LOADED_GIVEN) THEN
        ASM_SIMP_TAC[beal_width_run_given; beal_width_setup_inp; BEAL_PC_WORLD_AT_MAP;
          beal_width_run_digits]];
    SIMP_TAC[beal_width_setup_deg; BEAL_WIDTH_IG_HIGH; LE_ADD] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `D:num`; `P:beal_width_setup`;
      `A:idx->bool`; `r:beal_width_run`; `W:beal_pc_world`; `x:beal_val`;
      `s:real`; `a:idx`; `b:bool`;
      `\y:idx. beal_width_setup_term (k:K ring) D P i
                 (beal_packet_leaf_sig (beal_width_run_l r a) (ixfst y))
                 (ixsnd y) (INR (j:num))`]
     BEAL_WIDTH_RUN_LOADED_BOTTOM) THEN
    ASM_SIMP_TAC[]]);;

(* The value groups of the masks are finite abelian groups *)
let BEAL_WIDTH_PREFIXES_GROUPS = prove
 (`!(k:K ring) D Lw i (b:num).
        number_field k /\ beal_width_low k D Lw /\
        i IN beal_width_low_iota Lw
        ==> beal_pc_groups
              (\z:I. ring_additive_group (beal_width_low_prefix k Lw i b)) /\
            beal_pc_groups
              (\z:I. ring_additive_group
                       (beal_width_res k (beal_width_low_v Lw i)))`,
  ASM_SMT_TAC[beal_pc_groups; ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
    BEAL_WIDTH_LOW_PREFIX_FINITE; BEAL_WIDTH_RES_FINITE; BEAL_WIDTH_LOW_V]);;

(* The components of a letter of the large packet: an integral signal and *)
(* a digit string                                                           *)
let BEAL_WIDTH_PREFIXES_LETTER = prove
 (`!(k:K ring) D P A r a b z.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        a IN A /\ z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> (!c. c < beal_width_setup_q P
                 ==> beal_packet_leaf_sig (beal_width_run_l r a)
                       (ixfst (beal_packet_letter A z a b)) c IN
                     ring_carrier (ring_of_integers k)) /\
            ixsnd (beal_packet_letter A z a b) IN
            beal_width_low_digits k (beal_width_setup_l P)
                                  (beal_width_setup_q P)`,
  ASM_SMT_TAC[BEAL_WIDTH_RUN_FINITE; BEAL_WIDTH_RUN_LARGE_LETTER; BEAL_PACKET_LEAF_SIG_INTEGER;
    BEAL_WIDTH_RUN_L]);;

(* The carry theorem at the letters of an assignment of the large packet: *)
(* the prefix is the inserted pure coefficient plus the correction terms   *)
let BEAL_WIDTH_PREFIXES_CARRY = prove
 (`!(k:K ring) D P A r a i (n:num) z.
        number_field k /\ beal_width_setup k D P /\ beal_width_run k P A r /\
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P) /\
        n < 2 * beal_width_setup_n P i - 1 /\
        z IN beal_packet_assign A (beal_width_run_large k D P r)
        ==> beal_width_run_pfx k D P A r a i n z =
            ring_add
              (beal_width_low_prefix k (beal_width_setup_l P) i
                 (n DIV beal_width_setup_q P))
              (beal_width_low_insert_last k (beal_width_setup_l P) i
                 (n DIV beal_width_setup_q P)
                 (beal_segre_coeff
                    (beal_width_res k
                       (beal_width_low_v (beal_width_setup_l P) i))
                    (beal_width_setup_n P i)
                    (beal_width_run_digits P A a i z) n))
              (ring_sum
                 (beal_width_low_prefix k (beal_width_setup_l P) i
                    (n DIV beal_width_setup_q P))
                 (beal_width_setup_idx P i)
                 (\d. ring_sum
                        (beal_width_low_prefix k (beal_width_setup_l P) i
                           (n DIV beal_width_setup_q P))
                        (beal_width_setup_idx P i)
                        (\e. if 2 * beal_width_wo (beal_width_setup_n P i) n <
                                beal_width_wi (beal_width_setup_n P i)
                                              (beal_width_setup_deg P i d) +
                                beal_width_wi (beal_width_setup_n P i)
                                              (beal_width_setup_deg P i e)
                             then beal_width_low_clip k
                                    (beal_width_setup_l P) i
                                    (n DIV beal_width_setup_q P)
                                    (beal_width_setup_contrib k D P i
                                       (beal_packet_leaf_sig
                                          (beal_width_run_l r a)
                                          (ixfst (beal_packet_letter A z a F)))
                                       (beal_packet_leaf_sig
                                          (beal_width_run_l r a)
                                          (ixfst (beal_packet_letter A z a T)))
                                       (ixsnd (beal_packet_letter A z a F))
                                       (ixsnd (beal_packet_letter A z a T))
                                       n d e)
                             else ring_0
                                    (beal_width_low_prefix k
                                       (beal_width_setup_l P) i
                                       (n DIV beal_width_setup_q P)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`; `i:idx`;
    `\b:bool. beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
               (ixfst (beal_packet_letter A z a b)):num->K`;
    `\b:bool. ixsnd (beal_packet_letter A z a b)`; `n:num`]
    BEAL_WIDTH_SETUP_CARRY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PACKET_LEAF_SIG_INTEGER; BEAL_WIDTH_RUN_L; BEAL_WIDTH_RUN_LARGE_LETTER];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_run_pfx; beal_packet_out;
              BEAL_WIDTH_RUN_LARGE_CLAUSES;
              BEAL_WIDTH_SETUP_EXPAND_CLAUSES] THEN
  SUBGOAL_THEN
   `beal_width_run_digits (P:beal_width_setup) A a i z =
    (\u. beal_width_low_digit (beal_width_setup_l P) (beal_width_setup_q P)
           (ixsnd (beal_packet_letter A z a (FST u))) i (SND u))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_width_run_digits];
    DISCH_THEN ACCEPT_TAC]);;

(* One correction term of the carry expansion is supplied at the mask of    *)
(* the output digit (for BEAL_WIDTH_RUN_LOADED_PREFIX_IFF)                  *)
let BEAL_WIDTH_PREFIXES_SUMMAND = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s a i (n:num) d e.
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded L k D P A r W x s /\ a IN A /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        d IN beal_width_setup_idx P i /\ e IN beal_width_setup_idx P i
        ==> beal_pc_world_has W
              (beal_width_run_mask L P r
                 (\z. ring_additive_group
                        (beal_width_low_prefix k (beal_width_setup_l P) i
                           (n DIV beal_width_setup_q P)))
                 s i n)
              (\z w. if 2 * beal_width_wo (beal_width_setup_n P i) n <
                        beal_width_wi (beal_width_setup_n P i)
                                      (beal_width_setup_deg P i d) +
                        beal_width_wi (beal_width_setup_n P i)
                                      (beal_width_setup_deg P i e)
                     then beal_width_low_clip k (beal_width_setup_l P) i
                            (n DIV beal_width_setup_q P)
                            (beal_width_setup_contrib k D P i
                               (beal_packet_leaf_sig (beal_width_run_l r a)
                                  (ixfst (beal_packet_letter A (x z w) a F)))
                               (beal_packet_leaf_sig (beal_width_run_l r a)
                                  (ixfst (beal_packet_letter A (x z w) a T)))
                               (ixsnd (beal_packet_letter A (x z w) a F))
                               (ixsnd (beal_packet_letter A (x z w) a T))
                               n d e)
                     else ring_0
                            (beal_width_low_prefix k (beal_width_setup_l P) i
                               (n DIV beal_width_setup_q P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `n DIV beal_width_setup_q (P:beal_width_setup)`]
    (INST_TYPE [`:I`,`:I`] BEAL_WIDTH_PREFIXES_GROUPS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `2 * beal_width_wo (beal_width_setup_n (P:beal_width_setup) i) n <
    beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i d) +
    beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i e)` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    BEAL_PC_APPLY_TAC[BEAL_WIDTH_RUN_MASK; RING_ADDITIVE_GROUP;
      RING_0] BEAL_PC_WORLD_HAS_CONST] THEN
  SUBGOAL_THEN `&0 <= s /\ beal_width_run_hh (r:beal_width_run) <= s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_RUN_LOADED_NONNEG; BEAL_WIDTH_RUN_LOADED_HIGH];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_setup_contrib; beal_width_run_mask] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`;
    `beal_width_setup_angle (P:beal_width_setup)`;
    `beal_width_ig (beal_width_setup_n (P:beal_width_setup) i) s
                   (beal_width_setup_deg P i d)`;
    `beal_width_ig (beal_width_setup_n (P:beal_width_setup) i) s
                   (beal_width_setup_deg P i e)`;
    `beal_width_og (beal_width_setup_n (P:beal_width_setup) i) s
                   (beal_width_run_hh (r:beal_width_run)) n`;
    `\(z:I) (w:beal_pc_samples).
        beal_width_setup_term (k:K ring) D P i
          (beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
             (ixfst (beal_packet_letter A ((x:beal_val) z w) a F)))
          (ixsnd (beal_packet_letter A (x z w) a F)) d`;
    `\(z:I) (w:beal_pc_samples).
        beal_width_setup_term (k:K ring) D P i
          (beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
             (ixfst (beal_packet_letter A ((x:beal_val) z w) a T)))
          (ixsnd (beal_packet_letter A (x z w) a T)) e`;
    `\z:I. ring_additive_group
            (beal_width_low_prefix (k:K ring) (beal_width_setup_l P) i
               (n DIV beal_width_setup_q P))`;
    `\(z:I) (u:K) (v:K).
        beal_width_low_clip (k:K ring) (beal_width_setup_l P) i
          (n DIV beal_width_setup_q P)
          (ring_mul (ring_of_integers k)
             (beal_width_twist k (beal_width_setup_q P)
                (beal_width_setup_stage k P) (beal_width_setup_slot P n)
                (beal_width_setup_slot P (beal_width_setup_deg P i d))
                (beal_width_setup_slot P (beal_width_setup_deg P i e)))
             (ring_mul (ring_of_integers k) u v))`]
    BEAL_WIDTH_SIDE_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_RUN_LOADED_PART THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_WIDTH_RUN_LOADED_PART THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_WIDTH_CORRECTION_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_ADDITIVE_GROUP; BEAL_WIDTH_LOW_CLIP_IN; beal_pc_val; RING_MUL; BEAL_WIDTH_TWIST;
    BEAL_WIDTH_SETUP_STAGE; BEAL_WIDTH_SETUP_TERM; BEAL_WIDTH_PREFIXES_LETTER]);;

(* The carries are supplied by the input taps, so prefixes are equivalent to *)
(* pure coefficients                                                         *)
let BEAL_WIDTH_RUN_LOADED_PREFIX_IFF = prove
 (`!(L:beal_series) (k:K ring) D P A r W x s a i (n:num).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_width_run_loaded L k D P A r W x s /\ a IN A /\
        i IN beal_width_low_iota (beal_width_setup_l P) /\
        n < 2 * beal_width_setup_n P i - 1
        ==> (beal_pc_world_has W
               (beal_width_run_mask L P r
                  (\z. ring_additive_group
                         (beal_width_low_prefix k (beal_width_setup_l P) i
                            (n DIV beal_width_setup_q P)))
                  s i n)
               (\z w. beal_width_run_pfx k D P A r a i n (x z w)) <=>
             beal_pc_world_has W
               (beal_width_run_mask L P r
                  (\z. ring_additive_group
                         (beal_width_res k
                            (beal_width_low_v (beal_width_setup_l P) i)))
                  s i n)
               (\z w. beal_segre_coeff
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i))
                        (beal_width_setup_n P i)
                        (beal_width_run_digits P A a i (x z w)) n))`,
  let cbody =
    `if 2 * beal_width_wo (beal_width_setup_n (P:beal_width_setup) i) n <
        beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i d) +
        beal_width_wi (beal_width_setup_n P i) (beal_width_setup_deg P i e)
     then beal_width_low_clip (k:K ring) (beal_width_setup_l P) i
            (n DIV beal_width_setup_q P)
            (beal_width_setup_contrib k D P i
               (beal_packet_leaf_sig (beal_width_run_l (r:beal_width_run) a)
                  (ixfst (beal_packet_letter A ((x:beal_val) z w) a F)))
               (beal_packet_leaf_sig (beal_width_run_l r a)
                  (ixfst (beal_packet_letter A (x z w) a T)))
               (ixsnd (beal_packet_letter A (x z w) a F))
               (ixsnd (beal_packet_letter A (x z w) a T))
               n d e)
     else ring_0 (beal_width_low_prefix k (beal_width_setup_l P) i
                    (n DIV beal_width_setup_q P))` in
  let rr = `beal_width_low_prefix (k:K ring) (beal_width_setup_l P) i
              (n DIV beal_width_setup_q P)` in
  let yy = mk_comb(`ring_additive_group:(idx)ring->(idx)group`,rr) in
  let ygrp = mk_abs(`z:I`,yy) in
  let ff = `beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i)` in
  let fgrp = mk_abs(`z:I`,mk_comb(`ring_additive_group:(idx)ring->(idx)group`,ff)) in
  let maskr = list_mk_comb(
   `beal_width_run_mask:beal_series->beal_width_setup->beal_width_run->
                        (I->(idx)group)->real->idx->num->beal_probe`,
     [`L:beal_series`; `P:beal_width_setup`; `r:beal_width_run`; ygrp; `s:real`; `i:idx`; `n:num`]) in
  let dv = `d:num+num` and ev = `e:num+num` and zv = `z:I` and wv = `w:beal_pc_samples` in
  let cfval =
    `\(z:I) (w:beal_pc_samples).
        beal_segre_coeff
          (beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i))
          (beal_width_setup_n P i)
          (beal_width_run_digits P A a i ((x:beal_val) z w)) n` in
  let insval =
    `\(z:I) (w:beal_pc_samples).
        beal_width_low_insert_last (k:K ring) (beal_width_setup_l P) i
          (n DIV beal_width_setup_q P)
          (beal_segre_coeff
            (beal_width_res k (beal_width_low_v (beal_width_setup_l P) i))
            (beal_width_setup_n P i)
            (beal_width_run_digits P A a i ((x:beal_val) z w)) n)` in
  let insf =
    `\z:I. beal_width_low_insert_last (k:K ring) (beal_width_setup_l P) i
             (n DIV beal_width_setup_q P)` in
  let midtm = list_mk_comb(`beal_pc_world_has:beal_pc_world->beal_probe->beal_val->bool`,
     [`W:beal_pc_world`; maskr; insval]) in
  let pfval = `\(z:I) (w:beal_pc_samples).
       beal_width_run_pfx (k:K ring) D P A r a i n ((x:beal_val) z w)` in
  let idxs = `beal_width_setup_idx (P:beal_width_setup) i` in
  let inner_fam = list_mk_abs([ev;zv;wv],cbody) in
  let inner_sum = list_mk_comb(`group_sum:(idx)group->(num+num->bool)->(num+num->idx)->idx`,
      [yy; idxs; mk_abs(ev,cbody)]) in
  let outer_fam = list_mk_abs([dv;zv;wv],inner_sum) in
  let sumval = list_mk_abs([zv;wv],
    list_mk_comb(`group_sum:(idx)group->(num+num->bool)->(num+num->idx)->idx`,
      [yy; idxs; mk_abs(dv,inner_sum)])) in
  let mask_tac th =
    MP_TAC(ISPECL
     [`L:beal_series`; `W:beal_pc_world`;
      `beal_angle_all (beal_width_setup_angle (P:beal_width_setup))`;
      `beal_angle_mid (beal_width_setup_angle (P:beal_width_setup))`;
      fgrp; ygrp; `vec 0:real^2`;
      `beal_cone_up
        (beal_width_og (beal_width_setup_n (P:beal_width_setup) i) s
                       (beal_width_run_hh (r:beal_width_run)) n)`;
      insf; cfval] th) THEN
    ASM_REWRITE_TAC[BEAL_ANGLE_MID_LE] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `n DIV beal_width_setup_q (P:beal_width_setup)`]
    (INST_TYPE [`:I`,`:I`] BEAL_WIDTH_PREFIXES_GROUPS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `n DIV beal_width_setup_q (P:beal_width_setup)`]
    BEAL_WIDTH_LOW_INSERT_LAST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(z:I) (w:beal_pc_samples).
        (x:beal_val) z w IN
        beal_packet_assign A (beal_width_run_large (k:K ring) D P r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_pc_val];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
              (beal_width_res (k:K ring)
                 (beal_width_low_v (beal_width_setup_l P) i))
        ==> beal_width_low_insert_last k (beal_width_setup_l P) i
              (n DIV beal_width_setup_q P) y IN
            ring_carrier
              (beal_width_low_prefix k (beal_width_setup_l P) i
                 (n DIV beal_width_setup_q P))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check ((=) `group_homomorphism:(idx)group#(idx)group->(idx->idx)->bool` o
      fst o strip_comb o concl)) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC midtm THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[beal_width_run_mask] THEN EQ_TAC THEN DISCH_TAC THENL
     [mask_tac BEAL_PC_WORLD_HAS_MASK_OF_INJECTIVE THEN ASM_SMT_TAC[beal_pc_val;
        RING_ADDITIVE_GROUP; BEAL_SEGRE_COEFF; ALWAYS_EVENTUALLY; BEAL_WIDTH_LOW_INSERT_LAST_INJ];
      mask_tac BEAL_PC_WORLD_HAS_MASK_MAP]] THEN
  MATCH_MP_TAC BEAL_WIDTH_RUN_HAS_IFF_OF_SUB THEN MAP_EVERY EXISTS_TAC [`L:beal_series`;
    `beal_angle_all (beal_width_setup_angle (P:beal_width_setup))`; yy] THEN
  SUBGOAL_THEN
   (list_mk_comb(`beal_pc_probe:beal_series->beal_sector->(I->(idx)group)->beal_probe->bool`,
     [`L:beal_series`;
      `beal_angle_all (beal_width_setup_angle (P:beal_width_setup))`;
      ygrp; maskr]))
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_RUN_MASK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pc_val; RING_ADDITIVE_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_WIDTH_RUN_PFX THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_SEGRE_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`beal_pc_world_has:beal_pc_world->beal_probe->beal_val->bool`,
     [`W:beal_pc_world`; maskr; sumval]))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_RUN_HAS_SUM; BEAL_WIDTH_SETUP_IDX_FINITE; BEAL_WIDTH_PREFIXES_SUMMAND];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`;
    `beal_angle_all (beal_width_setup_angle (P:beal_width_setup))`;
    ygrp; sumval] THEN
  ASM_REWRITE_TAC[beal_pc_val; beal_pc_val_sub; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_NEG; BEAL_WIDTH_RUN_PFX; BEAL_SEGRE_COEFF]; ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:I` THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:beal_pc_samples` THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; BEAL_WIDTH_PREFIXES_CARRY] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add r (ring_add r y z) (ring_neg r y) = z:A`) THEN
  ASM_SIMP_TAC[RING_SUM; BEAL_SEGRE_COEFF]);;

(* A digit tapped at the bumped height is a side value *)
let BEAL_WIDTH_PREFIXES_DIGIT_SIDE = prove
 (`!(L:beal_series) (k:K ring) D P A r W x a i b (j:num).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns L W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        beal_width_run_given L P A W x
          (beal_width_setup_bump P (beal_width_run_hh r)) /\
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P) /\
        j < beal_width_setup_n P i
        ==> beal_width_side L W (beal_width_setup_angle P) b
              (beal_width_ig (beal_width_setup_n P i)
                             (&2 * beal_width_run_hh r) j +
               beal_width_run_hh r)
              (\z w. beal_width_run_digits P A a i (x z w) (b,j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  REWRITE_TAC[beal_width_side] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_IG_NONNEG];
    MP_TAC(ISPECL
     [`L:beal_series`; `k:K ring`; `D:num`; `P:beal_width_setup`;
      `A:idx->bool`; `r:beal_width_run`; `W:beal_pc_world`; `x:beal_val`;
      `a:idx`; `b:bool`;
      `\y:idx. beal_width_low_digit (beal_width_setup_l (P:beal_width_setup))
                 (beal_width_setup_q P) (ixsnd y) i j`]
      BEAL_WIDTH_RUN_TYPED) THEN
    ASM_REWRITE_TAC[beal_width_run_digits];
    UNDISCH_TAC
     `beal_width_run_given (L:beal_series) (P:beal_width_setup) A W x
        (beal_width_setup_bump P (beal_width_run_hh (r:beal_width_run)))` THEN
    ASM_SIMP_TAC[beal_width_run_given; beal_width_setup_bump; beal_width_cap]]);;

(* One product of the pure convolution coefficient is supplied at the       *)
(* mask of the output digit when the input digits are tapped at the bumped  *)
(* heights (for BEAL_WIDTH_RUN_OF_BUMP)                                     *)
let BEAL_WIDTH_PREFIXES_PRODUCT = prove
 (`!(L:beal_series) (k:K ring) D P A r W x a i (n:num) (d:num) (e:num).
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns L W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        beal_width_run_given L P A W x
          (beal_width_setup_bump P (beal_width_run_hh r)) /\
        a IN A /\ i IN beal_width_low_iota (beal_width_setup_l P) /\
        d < beal_width_setup_n P i /\ e < beal_width_setup_n P i
        ==> beal_pc_world_has W
              (beal_width_run_mask L P r
                 (\z. ring_additive_group
                        (beal_width_res k
                           (beal_width_low_v (beal_width_setup_l P) i)))
                 (&2 * beal_width_run_hh r) i n)
              (\z w. if d + e = n
                     then ring_mul
                            (beal_width_res k
                               (beal_width_low_v (beal_width_setup_l P) i))
                            (beal_width_run_digits P A a i (x z w) (F,d))
                            (beal_width_run_digits P A a i (x z w) (T,e))
                     else ring_0
                            (beal_width_res k
                               (beal_width_low_v (beal_width_setup_l P) i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `0`] (INST_TYPE [`:I`,`:I`] BEAL_WIDTH_PREFIXES_GROUPS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC `d + e:num = n` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    BEAL_PC_APPLY_TAC[BEAL_WIDTH_RUN_MASK; RING_ADDITIVE_GROUP;
      RING_0] BEAL_PC_WORLD_HAS_CONST] THEN
  REWRITE_TAC[beal_width_run_mask] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`;
    `beal_width_setup_angle (P:beal_width_setup)`;
    `beal_width_ig (beal_width_setup_n (P:beal_width_setup) i)
                   (&2 * beal_width_run_hh (r:beal_width_run)) d +
     beal_width_run_hh r`;
    `beal_width_ig (beal_width_setup_n (P:beal_width_setup) i)
                   (&2 * beal_width_run_hh (r:beal_width_run)) e +
     beal_width_run_hh r`;
    `beal_width_og (beal_width_setup_n (P:beal_width_setup) i)
                   (&2 * beal_width_run_hh (r:beal_width_run))
                   (beal_width_run_hh r) n`;
    `\(z:I) (w:beal_pc_samples).
        beal_width_run_digits (P:beal_width_setup) A a i
                              ((x:beal_val) z w) (F,d)`;
    `\(z:I) (w:beal_pc_samples).
        beal_width_run_digits (P:beal_width_setup) A a i
                              ((x:beal_val) z w) (T,e)`;
    `\z:I. ring_additive_group
            (beal_width_res (k:K ring)
               (beal_width_low_v (beal_width_setup_l P) i))`;
    `\(z:I) (u:idx) (v:idx).
        ring_mul (beal_width_res (k:K ring)
                    (beal_width_low_v (beal_width_setup_l P) i)) u v`]
    BEAL_WIDTH_SIDE_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_PREFIXES_DIGIT_SIDE];
    ASM_SIMP_TAC[BEAL_WIDTH_PREFIXES_DIGIT_SIDE];
    ASM_SMT_TAC[BEAL_WIDTH_LEADING_EQ];
    ASM_SMT_TAC[RING_ADDITIVE_GROUP; RING_MUL; BEAL_WIDTH_RUN_DIGITS; beal_pc_val]]);;

let BEAL_WIDTH_RUN_OF_BUMP = prove
 (`!(L:beal_series) (k:K ring) D P A r W x.
        beal_pc_series L /\ beal_pc_world L W /\ number_field k /\
        beal_width_setup k D P /\ beal_width_run k P A r /\
        beal_pc_val
          (\z. beal_packet_assign A (beal_width_run_large k D P r)) x /\
        beal_pc_world_assigns L W
          (\z. beal_packet_env A (beal_width_run_large k D P r)) x /\
        beal_width_run_given L P A W x
          (beal_width_setup_bump P (beal_width_run_hh r))
        ==> beal_width_run_loaded L k D P A r W x
              (&2 * beal_width_run_hh r) /\
            beal_width_run_prefixes L k D P A r W x
              (&2 * beal_width_run_hh r)`,
  let ffr = `beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i)` in
  let fy = mk_comb(`ring_additive_group:(idx)ring->(idx)group`,ffr) in
  let fgr = mk_abs(`z:I`,fy) in
  let maskf = list_mk_comb(
   `beal_width_run_mask:beal_series->beal_width_setup->beal_width_run->
                        (I->(idx)group)->real->idx->num->beal_probe`,
     [`L:beal_series`; `P:beal_width_setup`; `r:beal_width_run`; fgr;
      `&2 * beal_width_run_hh (r:beal_width_run)`; `i:idx`; `n:num`]) in
  let pbody =
    `if d + e = n
     then ring_mul
            (beal_width_res (k:K ring) (beal_width_low_v (beal_width_setup_l P) i))
            (beal_width_run_digits P A a i ((x:beal_val) z w) (F,d))
            (beal_width_run_digits P A a i (x z w) (T,e))
     else ring_0 (beal_width_res k (beal_width_low_v (beal_width_setup_l P) i))` in
  let dn = `d:num` and en = `e:num` and zv = `z:I` and wv = `w:beal_pc_samples` in
  let nset = `{j:num | j < beal_width_setup_n (P:beal_width_setup) i}` in
  let gsum = `group_sum:(idx)group->(num->bool)->(num->idx)->idx` in
  let pinner_fam = list_mk_abs([en;zv;wv],pbody) in
  let pinner_sum = list_mk_comb(gsum,[fy; nset; mk_abs(en,pbody)]) in
  let pouter_fam = list_mk_abs([dn;zv;wv],pinner_sum) in
  let psumval = list_mk_abs([zv;wv],list_mk_comb(gsum,[fy; nset; mk_abs(dn,pinner_sum)])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_RUN_NONNEG) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_width_run_loaded; beal_width_run_given] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_WORLD_AT_COOL THEN
    EXISTS_TAC
     `beal_cone_up (beal_width_setup_bump (P:beal_width_setup)
                      (beal_width_run_hh (r:beal_width_run)) i j)` THEN
    ASM_REWRITE_TAC[BEAL_CONE_TEMP_UP; beal_width_setup_inp;
                    beal_width_setup_bump] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `beal_width_run_given (L:beal_series) (P:beal_width_setup) A W x
          (beal_width_setup_bump P (beal_width_run_hh (r:beal_width_run)))` THEN
      ASM_SIMP_TAC[beal_width_run_given; beal_width_setup_bump];
      MATCH_MP_TAC BEAL_WIDTH_LE_CAP THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  REWRITE_TAC[beal_width_run_prefixes] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RUN_LOADED_PREFIX_IFF; beal_segre_coeff] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`; `i:idx`;
    `0`] (INST_TYPE [`:I`,`:I`] BEAL_WIDTH_PREFIXES_GROUPS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   (list_mk_comb(`beal_pc_probe:beal_series->beal_sector->(I->(idx)group)->beal_probe->bool`,
     [`L:beal_series`;
      `beal_angle_all (beal_width_setup_angle (P:beal_width_setup))`;
      fgr; maskf]))
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_RUN_MASK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`beal_pc_world_has:beal_pc_world->beal_probe->beal_val->bool`,
     [`W:beal_pc_world`; maskf; psumval]))
  MP_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_RUN_HAS_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM;
      BEAL_WIDTH_PREFIXES_PRODUCT];
    SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]]);;

type_invention_error := false;;
