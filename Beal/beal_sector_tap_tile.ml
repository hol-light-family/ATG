(* ========================================================================= *)
(* THE TILE BOUND. Add an independent tile (a residue class modulo p,        *)
(* through its representative with coordinates in [0,p)) to a fixed integral *)
(* signal and tap the sum exactly on a subsector: this costs at most the     *)
(* price of tapping the tile alone, plus o(1 / log p), uniformly in the      *)
(* series.                                                                   *)
(*                                                                           *)
(* The theorems: BEAL_PC_READ_TILE_BOUND, BEAL_PC_READ_TILE_SMALL,           *)
(* BEAL_PC_READ_TILE_UB.                                                     *)
(*                                                                           *)
(* Encoding (as Beal/beal_sector_tap_casting.ml and                          *)
(* Beal/beal_sector_tap_exact.ml).                                           *)
(* - The number field is k:K ring with number_field k. The integral basis is *)
(*   the pair (n:num) (b:num->K) with                                        *)
(*   free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b; its   *)
(*   index set is {q | q < n}, the coordinate q of x is                      *)
(*   basis_coordinates (integer_ring,ring_of_integers k) (ring_of_int k) n b *)
(*   x q : int, for q < n; the number of coordinates, as a real, is &n.      *)
(* - A is ONE environment A:beal_env with finite nonempty carrier, the       *)
(*   readings are on the constant family; the signal is f:idx->K, an integer *)
(*   of k on the carrier; its typing is                                      *)
(*   beal_cone_env_typed A (beal_cut_i c) f. The slack is l.                 *)
(* - The residues modulo p (the values of g, the carrier of the atom) are    *)
(*   ring_carrier (beal_stap_mod_ring k p), the residue ring on codes        *)
(*   (Beal/beal_sector_tap_support_mod_o.ml), with ~(p = 0); the             *)
(*   representative of the residue with code y is                            *)
(*   beal_stap_mod_rep k n b p y (Beal/beal_sector_tap_support_mod_rep.ml).  *)
(*   The tile is g:idx->idx with values in that carrier on the carrier of A. *)
(* - The product environment is beal_cone_env_prod A (beal_cone_env_atom     *)
(*   (beal_cut_j c) (ring_carrier (beal_stap_mod_ring k p))); the components *)
(*   of a point x are ixfst x, ixsnd x.                                      *)
(* - A constant e is \i. e; the bottom reading is beal_pc_read_bot; the      *)
(*   logarithm is lib_rlog (log p for the natural number p, also at          *)
(*   p = 0, 1, where e / log p is e / &0 = &0; the argument of the other     *)
(*   logarithm is positive); the degree of k is                              *)
(*   extension_degree (subfield_generated k {},k) I; the width of the sector *)
(*   is beal_cone_sector_hi (beal_cut_i c) - beal_cone_sector_lo (beal_cut_i *)
(*   c); the fee is beal_stap_fee. For all large p is                        *)
(*   eventually (\p. ..) sequentially.                                       *)
(* - BEAL_PC_READ_TILE_SMALL is a statement about real numbers: a, n, d, D,  *)
(*   R, e are real (n is the real number of coordinates), p is a natural     *)
(*   number.                                                                 *)
(* - UNIFORMITY IN THE SERIES (BEAL_PC_READ_TILE_UB). A formula cannot       *)
(*   quantify over types: inside the quantifier for all large p the          *)
(*   statement quantifies over all series L of the type beal_series with the *)
(*   type variables A (fields of the laboratories) and I (index type) of the *)
(*   theorem, so the threshold for p may depend on these two TYPES (not on   *)
(*   the series), as in BEAL_PC_READ_TAP_MOD_UB of                           *)
(*   Beal/beal_sector_tap_exact.ml. It is used at one type                   *)
(*   (Beal/beal_neutral_substitution_tile.ml).                               *)
(* - The typing of f, g (integers on the carrier; values in the coded ring)  *)
(*   is written out. None of the three statements has a further hypothesis   *)
(*   on the ultrafilter of the series.                                       *)
(* Proofs. BEAL_PC_READ_TILE_UB follows from BEAL_PC_READ_TILE_BOUND and     *)
(* BEAL_PC_READ_TILE_SMALL: BEAL_STAP_EXISTS_BOUND, the rank of an integral  *)
(* basis is the degree (FREE_BASES_SIZE_EQ, RING_OF_INTEGERS_FREE),          *)
(* BEAL_PC_READ_TILE_BOUND on the product environment with                   *)
(* BEAL_CONE_ENV_TYPED_COMP, BEAL_CONE_ENV_LOCAL_FST, _LOCAL_ATOM,           *)
(* _LOCAL_SND, BEAL_PC_READ_UB_WEAKEN.                                       *)
(* BEAL_PC_READ_TILE_BOUND: BEAL_STAP_EXISTS_CAST with J = (:1),             *)
(* BEAL_STAP_TILE_CARD (BEAL_STAP_LOG_RANGE_LE with the coordinates of the   *)
(* basis, BEAL_STAP_BOX_VAL_BOUND), BEAL_STAP_MOD_REP_BOUND,                 *)
(* BEAL_STAP_EXTENSION_OF_SEES, BEAL_PC_READ_TAP_UB, BEAL_PC_READ_TAP_ZERO,  *)
(* BEAL_PC_WORLD_SEES_TAP_MOD_OF, BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT,           *)
(* BEAL_STAP_BASIC_ASSIGNS_POST, BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ.           *)
(* BEAL_PC_READ_TILE_SMALL: l = 4 t with t = log p / 9,                      *)
(* BEAL_STAP_LOG_LE_LOG_ADD, and t * exp(--t) <= 4 / t                       *)
(* (BEAL_STAP_TILE_EXP_DECAY) in place of the limit of t * exp(--t).         *)
(* Lemmas: BEAL_STAP_TILE_EXP_DECAY, BEAL_STAP_TILE_COORD (the sum of two    *)
(* integers, its coordinates, and equality from equal coordinates below n),  *)
(* BEAL_STAP_TILE_CARD (the logarithm of the number of values of box value   *)
(* plus bounded tile).                                                       *)
(* Inputs: Beal/beal_sector_tap_basic.ml (BEAL_PC_WORLD_SEES_TAP_MOD_OF,     *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT, _HAS_TAP_MOD_ADD_EQ,                     *)
(* BEAL_STAP_BASIC_ASSIGNS_POST), Beal/beal_sector_tap_casting.ml            *)
(* (BEAL_STAP_EXISTS_CAST, beal_stap_fee; through it                         *)
(* Beal/beal_sector_tap_extension.ml: BEAL_STAP_EXTENSION_OF_SEES, and       *)
(* Beal/beal_sector_tap_box.ml:                                              *)
(* BEAL_STAP_LOG_RANGE_LE, BEAL_STAP_BOX_VAL_BOUND, BEAL_STAP_EXISTS_BOUND,  *)
(* BEAL_STAP_LOG_LE_LOG_ADD), Beal/beal_sector_tap_support_mod_rep.ml        *)
(* (beal_stap_mod_rep, the representative on codes).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
needs "Beal/beal_sector_tap_casting.ml";;
needs "Beal/beal_sector_tap_support_mod_rep.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cost estimate before choosing the slack parameter.                    *)
(* ------------------------------------------------------------------------- *)

(* Lemmas for BEAL_PC_READ_TILE_BOUND. Integers with equal coordinates are   *)
(* equal; the coordinates of a sum; the cardinal of the range of the tapped  *)
(* function v (BEAL_STAP_LOG_RANGE_LE, BEAL_STAP_BOX_VAL_BOUND).             *)
let BEAL_STAP_TILE_COORD = prove
 (`!(k:K ring) (n:num) (b:num->K) x y.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        x IN ring_carrier (ring_of_integers k) /\
        y IN ring_carrier (ring_of_integers k)
        ==> ring_add k x y IN ring_carrier (ring_of_integers k) /\
            (!q. basis_coordinates (integer_ring,ring_of_integers k)
                   (ring_of_int k) n b (ring_add k x y) q =
                 basis_coordinates (integer_ring,ring_of_integers k)
                   (ring_of_int k) n b x q +
                 basis_coordinates (integer_ring,ring_of_integers k)
                   (ring_of_int k) n b y q) /\
            ((!q. q < n
                  ==> basis_coordinates (integer_ring,ring_of_integers k)
                        (ring_of_int k) n b x q =
                      basis_coordinates (integer_ring,ring_of_integers k)
                        (ring_of_int k) n b y q)
             ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `x:K`; `y:K`] RING_ADD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BASIS_COORDINATES_ADD; RING_OF_INTEGERS; INTEGER_RING;
     RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_int (k:K ring)`; `integer_ring`;
      `ring_of_integers (k:K ring)`; `n:num`; `b:num->K`; `x:K`; `y:K`]
     BASIS_COORDINATES_EQ) THEN
    ASM_SMT_TAC[FUN_EQ_THM; BASIS_COORDINATES_OUTSIDE]]);;

let BEAL_STAP_TILE_CARD = prove
 (`!(k:K ring) (n:num) (b:num->K) (R:real) (l:real) (p:num) (X:idx->bool)
    (y:idx->idx) (zz:idx->K).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE X /\ ~(X = {}) /\
        (!t. t IN X
             ==> y t IN beal_stap_box (:1) {q | q < n} (\j:1. R + l + l)) /\
        (!t. t IN X ==> zz t IN ring_carrier (ring_of_integers k)) /\
        (!t q. t IN X /\ q < n
               ==> &0 <= basis_coordinates (integer_ring,ring_of_integers k)
                           (ring_of_int k) n b (zz t) q /\
                   basis_coordinates (integer_ring,ring_of_integers k)
                     (ring_of_int k) n b (zz t) q < &p)
        ==> lib_rlog(&(CARD(IMAGE
               (\t. ring_add k (beal_stap_box_val k (:1) n b (y t) one)
                               (zz t)) X))) <=
            &n * lib_rlog(&p + &2 * exp(R + l + l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`X:idx->bool`; `{q:num | q < n}`;
    `\t:idx. ring_add (k:K ring)
               (beal_stap_box_val k (:1) n b ((y:idx->idx) t) one)
               ((zz:idx->K) t)`;
    `\(x:K) (q:num). basis_coordinates (integer_ring,ring_of_integers k)
                       (ring_of_int k) n b x q`;
    `\q:num. --(exp(R + l + l))`;
    `\q:num. exp(R + l + l) + &(p:num) - &1`] BEAL_STAP_LOG_RANGE_LE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!t. t IN X
        ==> beal_stap_box_val (k:K ring) (:1) n b ((y:idx->idx) t) one IN
            ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [SIMP_TAC[BEAL_STAP_BOX_VAL; IN_UNIV]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:idx`; `t':idx`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `n:num`; `b:num->K`;
        `ring_add (k:K ring)
           (beal_stap_box_val k (:1) n b ((y:idx->idx) t) one)
           ((zz:idx->K) t)`;
        `ring_add (k:K ring)
           (beal_stap_box_val k (:1) n b ((y:idx->idx) t') one)
           ((zz:idx->K) t')`] BEAL_STAP_TILE_COORD) THEN
      ASM_SMT_TAC[RING_ADD; RING_OF_INTEGERS];
      MAP_EVERY X_GEN_TAC [`t:idx`; `q:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `n:num`; `b:num->K`;
        `beal_stap_box_val (k:K ring) (:1) n b ((y:idx->idx) t) one`;
        `(zz:idx->K) t`] BEAL_STAP_TILE_COORD) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[int_add_th] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `(:1)`; `n:num`; `b:num->K`; `\j:1. R + l + l`;
        `(y:idx->idx) t`; `one:1`; `q:num`] BEAL_STAP_BOX_VAL_BOUND) THEN
      ASM_SMT_TAC[FINITE_1]];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* g has its values in the residues modulo p and is typed on beal_cut_j c *)
let BEAL_PC_READ_TILE_BOUND = prove
 (`!(L:beal_series) (k:K ring) A c (n:num) (b:num->K)
    (d:real) (R:real) (l:real) f (p:num) g.
        beal_pc_series L /\ number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        &0 <= d /\ &0 <= R /\ &0 <= l /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        (!x (q:num).
             x IN beal_cone_env_carrier A /\ q < n
             ==> abs(real_of_int
                      (basis_coordinates (integer_ring,ring_of_integers k)
                         (ring_of_int k) n b (f x) q))
                 <= exp R) /\
        ~(p = 0) /\
        (!x. x IN beal_cone_env_carrier A
             ==> g x IN ring_carrier (beal_stap_mod_ring k p)) /\
        beal_cone_env_typed A (beal_cut_j c) g
        ==> beal_pc_read_ub L (\i. A)
              (beal_pc_read_tap_mod L k A c d 0
                 (\x. ring_add k (f x) (beal_stap_mod_rep k n b p (g x))))
              (beal_pc_read_bot L (\i. A))
              (\i. beal_cone_sector_mass (beal_cut_j c) * d *
                   (&n * lib_rlog (&p + &2 * exp(R + l + l))) +
                   &2 * beal_stap_fee (&n) d
                          (beal_cone_sector_hi (beal_cut_i c) -
                           beal_cone_sector_lo (beal_cut_i c)) R l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `D = beal_cone_sector_hi (beal_cut_i c) -
        beal_cone_sector_lo (beal_cut_i c)` THEN
  SUBGOAL_THEN `&(CARD((:1) CROSS {q:num | q < n})) = &n` ASSUME_TAC THENL
   [SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
      REWRITE_RULE[HAS_SIZE] HAS_SIZE_1; MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `A:beal_env`; `c:beal_cut`; `(:1)`;
    `n:num`; `b:num->K`; `d:real`; `D:real`; `R:real`; `l:real`;
    `\j:1. (R:real)`; `\(x:idx) (j:1). (f:idx->K) x`]
   BEAL_STAP_EXISTS_CAST) THEN
  ASM_REWRITE_TAC[FINITE_1; IN_UNIV; REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`A:beal_env`; `beal_cut_i c`; `f:idx->K`;
      `\v:K. RESTRICTION (:1) (\j:1. v)`] BEAL_CONE_ENV_TYPED_POST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `bx = beal_stap_box (:1) {q:num | q < n} (\j:1. R + l + l)` THEN
  DISCH_THEN(X_CHOOSE_THEN `B:beal_env` (X_CHOOSE_THEN `ee:beal_probe`
   (X_CHOOSE_THEN `proj:idx->idx` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC
   `AB = beal_cone_env_prod B (beal_cone_env_atom (beal_cut_j c) bx)` THEN
  ABBREV_TAC
   `zz = \x:idx. beal_stap_mod_rep (k:K ring) n b p ((g:idx->idx) x)` THEN
  SUBGOAL_THEN
   `!x. beal_stap_mod_rep (k:K ring) n b p ((g:idx->idx) x) = zz x`
  ASSUME_TAC THENL [EXPAND_TAC "zz" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `v = \t:idx. ring_add (k:K ring)
                  (beal_stap_box_val k (:1) n b (ixsnd t) one)
                  ((zz:idx->K) (proj t))` THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier AB) /\
    ~(beal_cone_env_carrier AB = {}) /\
    (!t. t IN beal_cone_env_carrier AB ==> ixsnd t IN bx)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "AB" THEN
    REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM;
                TR_BASIC_IXPROD_EQ_EMPTY] THEN
    EXPAND_TAC "bx" THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; BEAL_STAP_BOX_FINITE; FINITE_1;
      FINITE_NUMSEG_LT; BEAL_STAP_BOX_NONEMPTY; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_STAP_EXTENSION_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_STAP_EXTENSION_LOC) THEN
  SUBGOAL_THEN
   `(!x. x IN beal_cone_env_carrier A
         ==> (zz:idx->K) x IN ring_carrier (ring_of_integers k)) /\
    (!x q. x IN beal_cone_env_carrier A /\ q < n
           ==> &0 <= basis_coordinates (integer_ring,ring_of_integers k)
                       (ring_of_int k) n b ((zz:idx->K) x) q /\
               basis_coordinates (integer_ring,ring_of_integers k)
                 (ring_of_int k) n b (zz x) q < &p) /\
    beal_cone_env_typed A (beal_cut_j c) (zz:idx->K)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zz" THEN ASM_SIMP_TAC[BEAL_STAP_MOD_REP; BEAL_STAP_MOD_REP_BOUND;
      BEAL_CONE_ENV_TYPED_POST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_env_typed AB (beal_cut_j c) (v:idx->K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`AB:beal_env`; `A:beal_env`; `beal_cut_j c`; `zz:idx->K`;
      `proj:idx->idx`] BEAL_CONE_ENV_TYPED_COMP) THEN
    ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
      BEAL_CONE_ENV_ATOM; BEAL_CONE_SECTOR_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN beal_cone_env_carrier AB
        ==> (v:idx->K) t IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_OF_INTEGERS; BEAL_STAP_BOX_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lib_rlog(&(CARD(IMAGE (v:idx->K) (beal_cone_env_carrier AB)))) <=
    &n * lib_rlog(&p + &2 * exp(R + l + l))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `n:num`; `b:num->K`; `R:real`; `l:real`; `p:num`;
      `beal_cone_env_carrier AB`; `ixsnd`;
      `\t:idx. (zz:idx->K) (proj t)`] BEAL_STAP_TILE_CARD) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. (AB:beal_env)) /\
                beal_pc_envs (\i:I. (A:beal_env))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT1 BEAL_STAP_EXTENSION_OF_SEES) THEN
  MAP_EVERY EXISTS_TAC
   [`AB:beal_env`; `proj:idx->idx`; `ee:beal_probe`;
    `beal_pc_read_tap (L:beal_series) (\i. AB) (beal_cone_up d)
       (\i:I. (v:idx->K))`;
    `beal_pc_read_bot (L:beal_series) (\i. AB)`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP_MOD; BEAL_PC_READ_TAP; BEAL_PC_READ_BOT;
               BEAL_STAP_BASIC_IN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
    EXISTS_TAC
     `\i:I. beal_cone_sector_mass (beal_cut_j c) * d *
            lib_rlog(&(CARD(IMAGE (v:idx->K) (beal_cone_env_carrier AB))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`L:beal_series`; `\i:I. (AB:beal_env)`; `beal_cut_j c`;
        `beal_cone_up d`; `vec 0:real^2`; `\i:I. (v:idx->K)`]
       BEAL_PC_READ_TAP_UB) THEN
      ASM_SIMP_TAC[BEAL_PC_READ_TAP_ZERO; BEAL_CONE_TEMP_ZERO; BEAL_CONE_TEMP_UP;
        REAL_SUB_RZERO; EVENTUALLY_TRUE; REAL_ARITH `&0 <= d ==> max d (&0) = d`;
        BEAL_CONE_SECTOR_WIDTH_CONST; REAL_MUL_ASSOC];
      UNDISCH_TAC `beal_pc_series (L:beal_series)` THEN
      REWRITE_TAC[beal_pc_series] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[BEAL_ASYM_CONST_LE] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; BEAL_CONE_SECTOR_MASS_POS]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `t:beal_val`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_BOT; BEAL_PC_WORLD_SEES_TAP; beal_pc_val] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_has_tap_mod (L:beal_series) (k:K ring) W c d 0
      (\i w. (v:idx->K) ((t:beal_val) i w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT THEN
    EXISTS_TAC `beal_cone_up d` THEN
    ASM_SIMP_TAC[BEAL_CONE_TEMP_UP; REAL_LE_REFL] THEN
    MATCH_MP_TAC BEAL_STAP_BASIC_ASSIGNS_POST THEN
    ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_MONO; BEAL_CUT_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_SEES_TAP_MOD_OF THEN
  ASM_REWRITE_TAC[beal_pc_val] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_OF_INTEGERS];
    ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_MONO; BEAL_CUT_LE; beal_cone_env_typed];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`\(i:I) (w:beal_pc_samples).
        ring_sub (k:K ring) ((f:idx->K) (proj ((t:beal_val) i w)))
          (beal_stap_box_val k (:1) n b (ixsnd (t i w)) one)`;
    `\(i:I) (w:beal_pc_samples). (v:idx->K) ((t:beal_val) i w)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC(RING_RULE
     `!r a u z:A.
        a IN ring_carrier r /\ u IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_add r (ring_sub r a u) (ring_add r u z) = ring_add r a z`) THEN
    ASM_SIMP_TAC[BEAL_RESIDUE_IN_FIELD; BEAL_STAP_BOX_VAL; IN_UNIV]]);;

(* Lemma for BEAL_PC_READ_TILE_SMALL: t * exp(--t) <= 4 / t *)
let BEAL_STAP_TILE_EXP_DECAY = prove
 (`!t. &0 < t ==> t * exp(--t) <= &4 / t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t * t <= &4 * exp t` ASSUME_TAC THENL
   [SUBGOAL_THEN `exp t = exp(t / &2) * exp(t / &2)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `t / &2` REAL_EXP_LE_X) THEN
    SPEC_TAC(`exp(t / &2)`,`y:real`) THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&1 + t / &2`; `y:real`; `&1 + t / &2`; `y:real`]
      REAL_LE_MUL2) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_EXP_NEG; real_div; REAL_EXP_POS_LT;
    REAL_LE_RDIV_EQ]);;

(* A statement about real numbers (a, n, d, D, R, e are real; p is a natural *)
(* number)                                                                   *)
let BEAL_PC_READ_TILE_SMALL = prove
 (`!(a:real) (n:real) (d:real) (D:real) (R:real) (e:real).
        &0 <= a /\ &0 <= n /\ &0 < e
        ==> eventually
             (\p:num. ?l. &0 <= l /\
                          a * (n * lib_rlog (&p + &2 * exp(R + l + l))) +
                          &2 * beal_stap_fee n d D R l <=
                          a * n * lib_rlog (&p) + e / lib_rlog (&p))
             sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `C = a * n * (&2 * exp R) + &2 * (d * n * (R + &14 + &4 * D))` THEN
  ABBREV_TAC `tt = &36 * abs C / e + &1` THEN
  SUBGOAL_THEN `&1 <= tt /\ &36 * abs C <= e * tt` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN
    SUBGOAL_THEN `&0 <= &36 * abs C / e` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `e * (&36 * abs C / e + &1) = &36 * abs C + e`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_CHOOSE_TAC `N:num` (SPEC `exp(&9 * tt) + &2` REAL_ARCH_SIMPLE) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(&9 * tt) + &2 <= &(p:num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(p:num) /\ exp(&9 * tt) <= &(p:num)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `&9 * tt` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t = log(&(p:num)) / &9` THEN
  SUBGOAL_THEN `log(&(p:num)) = &9 * t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tt <= t` ASSUME_TAC THENL
   [MP_TAC(SPECL [`exp(&9 * tt)`; `&(p:num):real`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&4 * t` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `lib_rlog(&(p:num) + &2 * exp(R + &4 * t + &4 * t)) <=
    lib_rlog(&(p:num)) + &2 * exp R * exp(--t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_STAP_LOG_LE_LOG_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `R + &4 * t + &4 * t` REAL_EXP_POS_LT) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&(p:num) = exp(&9 * t)` SUBST1_TAC THENL
     [ASM_SMT_TAC[EXP_LOG];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    REWRITE_TAC[REAL_ARITH `p + &2 * x = p + p * &2 * y * z <=> x = p * y * z`;
      GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[beal_stap_fee;
              REAL_ARITH `--(&4 * t) / &4 = --t`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "lib_rlog")) (concl th))) THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  ABBREV_TAC `LL = lib_rlog(&(p:num) + &2 * exp(R + &4 * t + &4 * t))` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `t:real` BEAL_STAP_TILE_EXP_DECAY) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = exp(--t)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `a * n * (&9 * t) + C * G` THEN CONJ_TAC THENL
   [EXPAND_TAC "C" THEN
    MP_TAC(SPECL [`a:real`; `n * LL`; `n * (&9 * t + &2 * exp R * G)`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN
  SUBGOAL_THEN `&0 < &9 * t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * &9 * (t * G)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`t:real`; `G:real`] REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`abs C - C`; `&9 * (t * G)`] REAL_LE_MUL) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C * &9 * (&4 / t)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `c * &9 * (&4 / t) = (&36 * c) / t`;
    REAL_LE_LDIV_EQ] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The tile bound.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Add an independent tile to a fixed integral signal and exact-tap the sum  *)
(* on a subsector. This costs at most the price of tapping the tile alone,   *)
(* plus o(1 / log p); universal bound, uniformly in series.                  *)
let BEAL_PC_READ_TILE_UB = prove
 (`!(k:K ring) A c (n:num) (b:num->K) (d:real) f (e:real).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        (!x. x IN beal_cone_env_carrier A
             ==> f x IN ring_carrier (ring_of_integers k)) /\
        &0 <= d /\
        beal_cone_env_typed A (beal_cut_i c) f /\
        &0 < e
        ==> eventually
             (\p:num.
                ~(p = 0)
                ==> !L:beal_series.
                       beal_pc_series L
                       ==> beal_pc_read_ub L
                             (\i. beal_cone_env_prod A
                                    (beal_cone_env_atom (beal_cut_j c)
                                       (ring_carrier
                                          (beal_stap_mod_ring k p))))
                             (beal_pc_read_tap_mod L k
                                (beal_cone_env_prod A
                                   (beal_cone_env_atom (beal_cut_j c)
                                      (ring_carrier
                                         (beal_stap_mod_ring k p))))
                                c d 0
                                (\x. ring_add k (f (ixfst x))
                                       (beal_stap_mod_rep k n b p
                                          (ixsnd x))))
                             (beal_pc_read_bot L
                                (\i. beal_cone_env_prod A
                                       (beal_cone_env_atom (beal_cut_j c)
                                          (ring_carrier
                                             (beal_stap_mod_ring k p)))))
                             (\i. beal_cone_sector_mass (beal_cut_j c) * d *
                                  &(extension_degree
                                      (subfield_generated k {},k) I) *
                                  lib_rlog (&p) +
                                  e / lib_rlog (&p)))
             sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `b:num->K`;
                 `beal_cone_env_carrier A`; `f:idx->K`]
    BEAL_STAP_EXISTS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n = extension_degree (subfield_generated (k:K ring) {},k) I`
  SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FREE; FREE_BASES_SIZE_EQ;
     NOT_TRIVIAL_INTEGER_RING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
     RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC `dg = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  MP_TAC(ISPECL
   [`beal_cone_sector_mass (beal_cut_j c) * d`; `&dg:real`; `d:real`;
    `beal_cone_sector_hi (beal_cut_i c) - beal_cone_sector_lo (beal_cut_i c)`;
    `R:real`; `e:real`] BEAL_PC_READ_TILE_SMALL) THEN
  ASM_REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; BEAL_CONE_SECTOR_MASS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `L:beal_series` THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = beal_cone_env_prod A
          (beal_cone_env_atom (beal_cut_j c)
             (ring_carrier (beal_stap_mod_ring (k:K ring) p)))` THEN
  SUBGOAL_THEN
   `beal_cone_env_carrier P =
    ixprod (beal_cone_env_carrier A)
           (ring_carrier (beal_stap_mod_ring (k:K ring) p))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `P:beal_env`; `c:beal_cut`; `dg:num`;
    `b:num->K`; `d:real`; `R:real`; `l:real`; `\x:idx. (f:idx->K) (ixfst x)`;
    `p:num`; `ixsnd`] BEAL_PC_READ_TILE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; BEAL_STAP_MOD_RING_FINITE;
      TR_BASIC_IXPROD_EQ_EMPTY; RING_CARRIER_NONEMPTY; TR_BASIC_IN_IXPROD] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      ASM_SMT_TAC[BEAL_CONE_ENV_TYPED_COMP; BEAL_CONE_ENV_LOCAL_FST];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR];
      ASM_SMT_TAC[BEAL_CONE_ENV_LOCAL_ATOM; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
        BEAL_CONE_ENV_LOCAL_SND]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_READ_UB_WEAKEN) THEN
  UNDISCH_TAC `beal_pc_series (L:beal_series)` THEN
  REWRITE_TAC[beal_pc_series] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_ASYM_CONST_LE] THEN ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
