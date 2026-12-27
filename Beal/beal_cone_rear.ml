(* ========================================================================= *)
(* The rear sites of a sector at scale r (the tail), their top temperatures  *)
(* in closed form (BEAL_CONE_PROOF_TOP_UP, _TOP_DOWN), the behaviour of flat *)
(* widths under scaling (_WIDTH_SMUL, _WIDTH_ZERO_TAIL), and the limit of    *)
(* the width increment against the rear sites as r tends to infinity: the    *)
(* sectorial width beal_cone_sector_w (_WIDTH_TAIL_SUB).                     *)
(*                                                                           *)
(*   beal_cone_proof_tail si r         the rear sites of si at scale r       *)
(*   beal_cone_proof_x u               inv(1 + max u 0)                      *)
(*   beal_cone_proof_high s u          (s - u) * x u: the top temperature of *)
(*                                     a rear side                           *)
(*   beal_cone_proof_low s u           -(s + 1) * x u + 1: that of its       *)
(*                                     reflection                            *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_geometry.ml).                            *)
(* - Finite sets of sites are S, tt, B:real^2->bool with FINITE; nonempty is *)
(*   ~(S = {}); the multiples are IMAGE (\p. r % p) S, the reflection is     *)
(*   IMAGE (\p. --p) S; the origin is vec 0; the flat width is               *)
(*   tr_tensor_flat_width; sectors are si, sj.                               *)
(* - The slope measure is the density beal_cone_slope_density: the integral  *)
(*   of f over the line is beal_cone_slope_integral (:real) f, the integral  *)
(*   over a set W is beal_cone_slope_integral W f, for almost all s is       *)
(*   beal_meas_ae beal_cone_slope_density, and W measurable is               *)
(*   real_lebesgue_measurable W.                                             *)
(* - The limits as r tends to infinity are (f ---> l) at_posinfinity;        *)
(*   antitone is written out: !a b. a <= b ==> f b <= f a.                   *)
(* Inputs: Beal/beal_cone_price.ml (beal_cone_sector_rear, _rear_side);      *)
(* Beal/beal_cone_geometry.ml (BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD,              *)
(* BEAL_CONE_INTEGRABLE_TOP_TEMP, BEAL_CONE_TOP_TEMP_INSERT, _PAIR, _MONO,   *)
(* BEAL_CONE_SLOPE_VOL_NULL_SINGLETON; through it Beal/beal_lib_meas.ml and  *)
(* Beal/beal_cone_sector.ml).                                                *)
(* On the proofs. BEAL_CONE_PROOF_TOP_UNION and _TOP_SMUL by antisymmetry    *)
(* from BEAL_CONE_TOP_TEMP_LE, BEAL_CONE_LE_TOP_TEMP and                     *)
(* BEAL_CONE_TOP_TEMP_MONO; _WIDTH_SMUL is the scaling law of the mean width *)
(* (Tensor/oai_linear_algebra_spectral_books_width.ml), the other widths go  *)
(* through BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD; the scalar lemmas by real        *)
(* arithmetic on                                                             *)
(* beal_cone_proof_x u = inv(1 + max u 0); BEAL_CONE_PROOF_TOP_UP and        *)
(* _TOP_DOWN from the two rear sides; _TOP_LIMIT by dominated convergence    *)
(* (BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY of Beal/beal_lib_meas.ml) *)
(* with the dominating function                                              *)
(* \s. abs(beal_cone_top_temp S s - beal_cone_top_temp tt s), the integrand  *)
(* being eventually constant in r at every s where beal_cone_top_temp B s is *)
(* not zero; _WIDTH_TAIL_SUB from _TOP_LIMIT for the rear sites on the       *)
(* sector and for their reflections on the empty set.                        *)
(* Auxiliary lemmas, prefix BEAL_CONE_REAR_: _TOP_ATTAINED (the top          *)
(* temperature of a finite nonempty set is the temperature of one of its     *)
(* points), _TOP_SIDE and _TOP_SIDE_NEG (the top temperature of one rear     *)
(* side and of its reflection), _SLOPE_INTEGRAL_EMPTY (the integral against  *)
(* the slope measure over the empty set is 0), _TOP_EVENTUALLY (the          *)
(* pointwise limit in BEAL_CONE_PROOF_TOP_LIMIT).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rear sites at scale r.                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_cone_proof_tail = new_definition
 `beal_cone_proof_tail (si:beal_sector) (r:real) =
    IMAGE (\p:real^2. r % p) (beal_cone_sector_rear si)`;;

(* The tail is finite *)
let BEAL_CONE_PROOF_TAIL_FINITE = prove
 (`!si r. FINITE (beal_cone_proof_tail si r)`,
  SIMP_TAC[beal_cone_proof_tail; FINITE_IMAGE; BEAL_CONE_SECTOR_REAR_FINITE]);;

let BEAL_CONE_PROOF_REAR_NE = prove
 (`!si. ~(beal_cone_sector_rear si = {})`,
  REWRITE_TAC[beal_cone_sector_rear; NOT_INSERT_EMPTY]);;

let BEAL_CONE_PROOF_TAIL_NE = prove
 (`!si r. ~(beal_cone_proof_tail si r = {})`,
  REWRITE_TAC[beal_cone_proof_tail; IMAGE_EQ_EMPTY; BEAL_CONE_PROOF_REAR_NE]);;

(* The top temperature of a finite nonempty set is attained.                 *)
let BEAL_CONE_REAR_TOP_ATTAINED = prove
 (`!S s. FINITE S /\ ~(S = {})
         ==> ?a. a IN S /\ beal_cone_top_temp S s = beal_cone_temp s a`,
  ASM_SMT_TAC[beal_cone_top_temp; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
    IN_IMAGE]);;

let BEAL_CONE_PROOF_TOP_UNION = prove
 (`!S tt s. FINITE S /\ FINITE tt /\ ~(S = {}) /\ ~(tt = {})
            ==> beal_cone_top_temp (S UNION tt) s =
                max (beal_cone_top_temp S s) (beal_cone_top_temp tt s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_LE; BEAL_CONE_LE_TOP_TEMP];
    REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THEN
    MATCH_MP_TAC BEAL_CONE_TOP_TEMP_MONO THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[]]);;

let BEAL_CONE_PROOF_TOP_SMUL = prove
 (`!S r s. FINITE S /\ &0 <= r /\ ~(S = {})
           ==> beal_cone_top_temp (IMAGE (\p. r % p) S) s =
               r * beal_cone_top_temp S s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_TOP_TEMP_LE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
      BEAL_CONE_TEMP_SMUL; REAL_LE_LMUL; BEAL_CONE_LE_TOP_TEMP];
    ASM_SMT_TAC[BEAL_CONE_REAR_TOP_ATTAINED; BEAL_CONE_TEMP_SMUL;
      BEAL_CONE_LE_TOP_TEMP; FINITE_IMAGE; IN_IMAGE]]);;

let BEAL_CONE_PROOF_NEG_TAIL = prove
 (`!si r. IMAGE (\p. --p) (beal_cone_proof_tail si r) =
          IMAGE (\p. r % p) (IMAGE (\p. --p) (beal_cone_sector_rear si))`,
  REWRITE_TAC[beal_cone_proof_tail; GSYM IMAGE_o; o_DEF; VECTOR_MUL_RNEG]);;

let BEAL_CONE_PROOF_WIDTH_SMUL = prove
 (`!S r. FINITE S /\ &0 <= r /\ ~(S = {})
         ==> tr_tensor_flat_width (IMAGE (\p. r % p) S) =
             r * tr_tensor_flat_width S`,
  ASM_SMT_TAC[tr_tensor_flat_width; IMAGE_EQ_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_SMUL]);;

let BEAL_CONE_PROOF_WIDTH_ZERO_TAIL = prove
 (`!si r. &0 <= r
          ==> tr_tensor_flat_width (vec 0 INSERT beal_cone_proof_tail si r) =
              r * tr_tensor_flat_width (vec 0 INSERT beal_cone_sector_rear si)`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_WIDTH_SMUL; FINITE_INSERT;
    BEAL_CONE_SECTOR_REAR_FINITE; NOT_INSERT_EMPTY; beal_cone_proof_tail;
    IMAGE_CLAUSES; VECTOR_MUL_RZERO]);;

(* FINITE S follows from the hypotheses *)
let BEAL_CONE_PROOF_WIDTH_MONO = prove
 (`!S tt. FINITE tt /\ ~(S = {}) /\ S SUBSET tt
          ==> tr_tensor_flat_width S <= tr_tensor_flat_width tt`,
  ASM_SMT_TAC[BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD; REAL_LE_ADD2;
    BEAL_CONE_SLOPE_INTEGRAL_MEAS; BEAL_MEAS_INTEGRAL_MONO_AE;
    BEAL_CONE_SLOPE_VOL_MEAS; BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
    BEAL_CONE_INTEGRABLE_TOP_TEMP; FINITE_IMAGE; BEAL_MEAS_AE_OF_FORALL;
    BEAL_CONE_TOP_TEMP_MONO; IMAGE_EQ_EMPTY; IMAGE_SUBSET; FINITE_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Rear support values.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_cone_proof_x = new_definition
 `beal_cone_proof_x (u:real) = inv(&1 + max u (&0))`;;

let BEAL_CONE_PROOF_XPOS = prove
 (`!u. &0 < beal_cone_proof_x u`,
  ASM_SMT_TAC[beal_cone_proof_x; REAL_LT_INV_EQ]);;

(* beal_cone_proof_x is antitone *)
let BEAL_CONE_PROOF_XANTI = prove
 (`!u v. u <= v ==> beal_cone_proof_x v <= beal_cone_proof_x u`,
  ASM_SMT_TAC[beal_cone_proof_x; REAL_LE_INV2]);;

let beal_cone_proof_high = new_definition
 `beal_cone_proof_high (s:real) (u:real) = (s - u) * beal_cone_proof_x u`;;

let beal_cone_proof_low = new_definition
 `beal_cone_proof_low (s:real) (u:real) =
    --(s + &1) * beal_cone_proof_x u + &1`;;

let BEAL_CONE_PROOF_HI_EQ = prove
 (`!s u. beal_cone_proof_high s u =
         (s + &1 + max (&0) (--u)) * beal_cone_proof_x u + -- &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_proof_high; beal_cone_proof_x] THEN
  SUBGOAL_THEN `max (&0) (--u) = max u (&0) - u` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + max u (&0)` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`max u (&0)`,`m:real`) THEN GEN_TAC THEN CONV_TAC REAL_FIELD);;

let BEAL_CONE_PROOF_X_BOUND = prove
 (`!u. beal_cone_proof_x u - &1 <= --u * beal_cone_proof_x u`,
  ASM_SMT_TAC[beal_cone_proof_x; REAL_MUL_RINV]);;

(* Antitonicity up to cutoff *)
let BEAL_CONE_PROOF_CLIPPED = prove
 (`!f u v c.
        (!a b. a <= b ==> f b <= f a) /\ u <= v
        ==> f v * beal_cone_proof_x v + c <=
            max c (f u * beal_cone_proof_x u + c)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `(f:real->real) v <= &0 \/ &0 <= f v`) THENL
   [MATCH_MP_TAC(REAL_ARITH `a <= &0 ==> a + c <= max c b`) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= --a * b ==> a * b <= &0`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_CONE_PROOF_XPOS];
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + c <= max c (b + c)`) THEN
    ASM_SMT_TAC[REAL_LE_MUL2; BEAL_CONE_PROOF_XPOS;
      BEAL_CONE_PROOF_XANTI]]);;

let BEAL_CONE_PROOF_HIGH_LE = prove
 (`!u v s. u <= v
           ==> beal_cone_proof_high s v <=
               max (-- &1) (beal_cone_proof_high s u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_CONE_PROOF_HI_EQ] THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_CLIPPED THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let BEAL_CONE_PROOF_LOW_LE = prove
 (`!u v s. u <= v
           ==> beal_cone_proof_low s v <= max (&1) (beal_cone_proof_low s u)`,
  ASM_SIMP_TAC[beal_cone_proof_low; BEAL_CONE_PROOF_CLIPPED; REAL_LE_REFL]);;

(* The top temperature of one rear side and of its reflection (for           *)
(* BEAL_CONE_PROOF_TOP_UP and BEAL_CONE_PROOF_TOP_DOWN).                     *)
let BEAL_CONE_REAR_TOP_SIDE = prove
 (`!d u s. beal_cone_top_temp (beal_cone_sector_rear_side d u) s =
           beal_cone_proof_high (d * s) u`,
  ASM_SMT_TAC[beal_cone_sector_rear_side; BEAL_CONE_TOP_TEMP_PAIR;
    beal_cone_temp; VECTOR_2; beal_cone_proof_x; beal_cone_proof_high;
    BEAL_CONE_PROOF_X_BOUND]);;

let BEAL_CONE_REAR_TOP_SIDE_NEG = prove
 (`!d u s. beal_cone_top_temp
             (IMAGE (\p. --p) (beal_cone_sector_rear_side d u)) s =
           beal_cone_proof_low (d * s) u`,
  ASM_SMT_TAC[beal_cone_sector_rear_side; IMAGE_CLAUSES;
    BEAL_CONE_TOP_TEMP_PAIR; BEAL_CONE_TEMP_NEG; beal_cone_temp; VECTOR_2;
    beal_cone_proof_x; beal_cone_proof_low; BEAL_CONE_PROOF_X_BOUND]);;

let BEAL_CONE_PROOF_TOP_UP = prove
 (`!si s. beal_cone_top_temp (beal_cone_sector_rear si) s =
          max (-- &1)
              (max (beal_cone_proof_high s (beal_cone_sector_hi si))
                   (beal_cone_proof_high (--s) (--(beal_cone_sector_lo si))))`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[beal_cone_sector_rear;
    beal_cone_sector_rear_side; FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY;
    BEAL_CONE_TOP_TEMP_INSERT; FINITE_UNION; EMPTY_UNION;
    BEAL_CONE_PROOF_TOP_UNION; BEAL_CONE_REAR_TOP_SIDE; BEAL_CONE_TEMP_UP]);;

let BEAL_CONE_PROOF_TOP_DOWN = prove
 (`!si s. beal_cone_top_temp (IMAGE (\p. --p) (beal_cone_sector_rear si)) s =
          max (&1)
              (max (beal_cone_proof_low s (beal_cone_sector_hi si))
                   (beal_cone_proof_low (--s) (--(beal_cone_sector_lo si))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_sector_rear; IMAGE_CLAUSES; IMAGE_UNION] THEN
  ASM_SIMP_TAC[BEAL_CONE_TOP_TEMP_INSERT; FINITE_UNION; EMPTY_UNION;
    BEAL_CONE_PROOF_TOP_UNION; BEAL_CONE_REAR_TOP_SIDE_NEG; BEAL_CONE_TEMP_NEG;
    BEAL_CONE_TEMP_UP; REAL_NEG_NEG; REAL_MUL_LID; REAL_MUL_LNEG;
      beal_cone_sector_rear_side; IMAGE_CLAUSES; FINITE_INSERT; FINITE_EMPTY;
      NOT_INSERT_EMPTY]);;

let BEAL_CONE_PROOF_PACKED = prove
 (`!c u u' v v'.
        u <= max c u' /\ v <= max c v'
        ==> max c (max u v) <= max c (max u' v')`,
  REAL_ARITH_TAC);;

(* Nested sectors: the larger sector's rear sites add no width to the        *)
(* smaller sector's rear sites                                               *)
let BEAL_CONE_PROOF_WIDTH_TAIL_UNION = prove
 (`!si sj r.
        &0 <= r /\ beal_cone_sector_le si sj
        ==> tr_tensor_flat_width
              (beal_cone_proof_tail si r UNION beal_cone_proof_tail sj r) =
            tr_tensor_flat_width (beal_cone_proof_tail si r)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [BEAL_CONE_SECTOR_LE_IFF]) THEN
  SIMP_TAC[BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD; FINITE_UNION;
           BEAL_CONE_PROOF_TAIL_FINITE] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `s:real` THENL
   [SIMP_TAC[BEAL_CONE_PROOF_TOP_UNION; BEAL_CONE_PROOF_TAIL_FINITE;
             BEAL_CONE_PROOF_TAIL_NE] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= a ==> max a b = a`) THEN
    ASM_SIMP_TAC[beal_cone_proof_tail; BEAL_CONE_PROOF_TOP_SMUL;
      BEAL_CONE_SECTOR_REAR_FINITE; BEAL_CONE_PROOF_REAR_NE] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; BEAL_CONE_PROOF_TOP_UP; BEAL_CONE_PROOF_PACKED;
      BEAL_CONE_PROOF_HIGH_LE];
    SIMP_TAC[IMAGE_UNION; BEAL_CONE_PROOF_TOP_UNION; FINITE_IMAGE;
      IMAGE_EQ_EMPTY; BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_PROOF_TAIL_NE] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= a ==> max a b = a`) THEN
    ASM_SIMP_TAC[BEAL_CONE_PROOF_NEG_TAIL; BEAL_CONE_PROOF_TOP_SMUL;
      FINITE_IMAGE; IMAGE_EQ_EMPTY; BEAL_CONE_SECTOR_REAR_FINITE;
      BEAL_CONE_PROOF_REAR_NE] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; BEAL_CONE_PROOF_TOP_DOWN; BEAL_CONE_PROOF_PACKED;
      BEAL_CONE_PROOF_LOW_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Width increment.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_SIGN_UP = prove
 (`!si. beal_meas_ae beal_cone_slope_density
          (\s. (s IN beal_cone_sector_set si
                ==> beal_cone_top_temp (beal_cone_sector_rear si) s < &0) /\
               (~(s IN beal_cone_sector_set si)
                ==> &0 < beal_cone_top_temp (beal_cone_sector_rear si) s))`,
  GEN_TAC THEN MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
  EXISTS_TAC `\s. ~(s = beal_cone_sector_lo si) /\
                  ~(s = beal_cone_sector_hi si)` THEN
  REWRITE_TAC[BEAL_MEAS_AE_AND; BEAL_CONE_SLOPE_VOL_NULL_SINGLETON] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_CONE_PROOF_TOP_UP; BEAL_CONE_SECTOR_MEM_IFF;
              beal_cone_proof_high] THEN
  SUBGOAL_THEN
   `!a p. &0 < p
          ==> (a < &0 ==> a * p < &0) /\ (&0 < a ==> &0 < a * p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 < --a * b ==> a * b < &0`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_XPOS]);;

(* The integral against the slope measure over the empty set, and the        *)
(* pointwise limit in the proof of BEAL_CONE_PROOF_TOP_LIMIT: where the top  *)
(* temperature c of B is not zero, the difference of the top temperatures of *)
(* S and tt joined with the multiples r B is eventually a - b (c < 0) or 0   *)
(* (c > 0).                                                                  *)
let BEAL_CONE_REAR_SLOPE_INTEGRAL_EMPTY = prove
 (`!f. beal_cone_slope_integral {} f = &0`,
  REWRITE_TAC[beal_cone_slope_integral; REAL_INTEGRAL_EMPTY; COND_ID]);;

let BEAL_CONE_REAR_TOP_EVENTUALLY = prove
 (`!S tt B s.
        FINITE S /\ FINITE tt /\ FINITE B /\
        ~(S = {}) /\ ~(tt = {}) /\ ~(B = {})
        ==> (beal_cone_top_temp B s < &0
             ==> ?b. !x. b <= x
                         ==> beal_cone_top_temp
                               (S UNION IMAGE (\p. x % p) B) s -
                             beal_cone_top_temp
                               (tt UNION IMAGE (\p. x % p) B) s =
                             beal_cone_top_temp S s -
                             beal_cone_top_temp tt s) /\
            (&0 < beal_cone_top_temp B s
             ==> ?b. !x. b <= x
                         ==> beal_cone_top_temp
                               (S UNION IMAGE (\p. x % p) B) s -
                             beal_cone_top_temp
                               (tt UNION IMAGE (\p. x % p) B) s = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. &0 <= x
        ==> beal_cone_top_temp (S UNION IMAGE (\p. x % p) B) s =
            max (beal_cone_top_temp S s) (x * beal_cone_top_temp B s) /\
            beal_cone_top_temp (tt UNION IMAGE (\p. x % p) B) s =
            max (beal_cone_top_temp tt s) (x * beal_cone_top_temp B s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_TOP_UNION; FINITE_IMAGE; IMAGE_EQ_EMPTY;
     BEAL_CONE_PROOF_TOP_SMUL];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [EXISTS_TAC `(abs(beal_cone_top_temp S s) + abs(beal_cone_top_temp tt s)) /
                --(beal_cone_top_temp B s)`;
    EXISTS_TAC `(abs(beal_cone_top_temp S s) + abs(beal_cone_top_temp tt s)) /
                beal_cone_top_temp B s`] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ]);;

(* Dominated convergence *)
let BEAL_CONE_PROOF_TOP_LIMIT = prove
 (`!S tt B W.
        FINITE S /\ FINITE tt /\ FINITE B /\
        ~(S = {}) /\ ~(tt = {}) /\ ~(B = {}) /\
        real_lebesgue_measurable W /\
        beal_meas_ae beal_cone_slope_density
          (\s. (s IN W ==> beal_cone_top_temp B s < &0) /\
               (~(s IN W) ==> &0 < beal_cone_top_temp B s))
        ==> ((\r. beal_cone_slope_integral (:real)
                    (beal_cone_top_temp (S UNION IMAGE (\p. r % p) B)) -
                  beal_cone_slope_integral (:real)
                    (beal_cone_top_temp (tt UNION IMAGE (\p. r % p) B)))
             ---> beal_cone_slope_integral W (beal_cone_top_temp S) -
                  beal_cone_slope_integral W (beal_cone_top_temp tt))
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!U. FINITE U
        ==> beal_meas_integrable_on beal_cone_slope_density (:real)
              (beal_cone_top_temp U)`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
             BEAL_CONE_INTEGRABLE_TOP_TEMP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_cone_slope_density`; `(:real)`;
    `\r s. beal_cone_top_temp (S UNION IMAGE (\p:real^2. r % p) B) s -
           beal_cone_top_temp (tt UNION IMAGE (\p:real^2. r % p) B) s`;
    `\s. if s IN W then beal_cone_top_temp S s - beal_cone_top_temp tt s
         else &0`;
    `\s. abs(beal_cone_top_temp S s - beal_cone_top_temp tt s)`]
   BEAL_MEAS_DOMINATED_CONVERGENCE_AT_POSINFINITY) THEN
  REWRITE_TAC[BEAL_CONE_SLOPE_VOL_MEAS; IN_UNIV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `&0` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_SUB; ETA_AX; FINITE_UNION;
          FINITE_IMAGE];
        ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL; BEAL_CONE_PROOF_TOP_UNION;
          FINITE_IMAGE; IMAGE_EQ_EMPTY]];
      MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_ABS THEN
      ASM_SMT_TAC[BEAL_CONE_SLOPE_VOL_MEAS; BEAL_MEAS_INTEGRABLE_SUB];
      MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
      EXISTS_TAC
       `\s. (s IN W ==> beal_cone_top_temp B s < &0) /\
            (~(s IN W) ==> &0 < beal_cone_top_temp B s)` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `s:real` THEN
      STRIP_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
      MP_TAC(SPEC_ALL BEAL_CONE_REAR_TOP_EVENTUALLY) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLOPE_INTEGRAL_MEAS;
     BEAL_MEAS_INTEGRAL_SUB; FINITE_UNION; FINITE_IMAGE];
    REWRITE_TAC[BEAL_CONE_SLOPE_INTEGRAL_MEAS; BEAL_MEAS_INTEGRAL_RESTRICT;
                INTER_UNIV] THEN
    ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_SUB; BEAL_MEAS_INTEGRABLE_SUBSET]]);;

let BEAL_CONE_PROOF_WIDTH_TAIL_SUB = prove
 (`!si S tt.
        FINITE S /\ FINITE tt /\ ~(S = {}) /\ ~(tt = {})
        ==> ((\r. tr_tensor_flat_width (S UNION beal_cone_proof_tail si r) -
                  tr_tensor_flat_width (tt UNION beal_cone_proof_tail si r))
             ---> beal_cone_sector_w si S - beal_cone_sector_w si tt)
            at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`S:real^2->bool`; `tt:real^2->bool`; `beal_cone_sector_rear si`;
    `beal_cone_sector_set si`] BEAL_CONE_PROOF_TOP_LIMIT) THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_REAR_FINITE; BEAL_CONE_PROOF_REAR_NE;
                  BEAL_CONE_SECTOR_MEASURABLE_SET;
                  BEAL_CONE_PROOF_SIGN_UP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE (\p:real^2. --p) S`; `IMAGE (\p:real^2. --p) tt`;
    `IMAGE (\p:real^2. --p) (beal_cone_sector_rear si)`;
    `{}:real->bool`] BEAL_CONE_PROOF_TOP_LIMIT) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; BEAL_CONE_SECTOR_REAR_FINITE;
               BEAL_CONE_PROOF_REAR_NE; REAL_LEBESGUE_MEASURABLE_EMPTY;
               NOT_IN_EMPTY; BEAL_CONE_REAR_SLOPE_INTEGRAL_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL; BEAL_CONE_PROOF_TOP_DOWN];
    ALL_TAC] THEN
  DISCH_THEN(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP REALLIM_ADD (CONJ th1 th2)))) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD; FINITE_UNION;
     BEAL_CONE_PROOF_TAIL_FINITE; IMAGE_UNION; BEAL_CONE_PROOF_NEG_TAIL;
     beal_cone_proof_tail];
    REWRITE_TAC[beal_cone_sector_w; beal_cone_sector_width] THEN
    REAL_ARITH_TAC]);;

type_invention_error := false;;
