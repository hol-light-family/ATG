(* ========================================================================= *)
(* The local boxes of the auxiliary rows of the neutral substitution: the    *)
(* box of a flag on a band, the loose rows at a denominator place, the local *)
(* requirements beal_ns_local and the requirements beal_ns_admits on a row,  *)
(* and the existence of an admissible row on every sufficiently narrow and   *)
(* high band by the Minkowski bound (BEAL_NS_ADMITS_ONE).                    *)
(*                                                                           *)
(*   beal_ns_finite_part S f         a function on the places supported at   *)
(*                                   the finite places in S                  *)
(*   beal_ns_prime_part k P f        a function on the places supported over *)
(*                                   the set P of primes                     *)
(*   beal_ns_flag_rate fl bd i       the coefficient budgets of a flag (in   *)
(*                                   log units)                              *)
(*   beal_ns_flag_box k fl bd        the box of a flag: its rows, with the   *)
(*                                   radii beal_ns_flag_rate                 *)
(*   beal_ns_loose k s ph v x        x is a loose row at the place v: a      *)
(*                                   local permitted row at a denominator    *)
(*                                   place                                   *)
(*   beal_ns_local k s ph S bd v x   the local requirements on an auxiliary  *)
(*                                   row x at the finite place v             *)
(*   beal_ns_admits k s ph S d bd x  the requirements on the row x, with     *)
(*                                   discount d at infinity                  *)
(*   beal_ns_den_rate k s bd         2 log p at the finite places over the   *)
(*                                   denominator primes p; its mean:         *)
(*                                   BEAL_NS_DEN_RATE_MEAN                   *)
(*   beal_ns_flag_part s S           a function supported at the places in   *)
(*                                   S, with the mean                        *)
(*                                   beal_ns_flag_total k s S                *)
(*                                   (BEAL_NS_FLAG_PART_MEAN)                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statements without an input (on beal_ns_finite_part,                *)
(*   beal_ns_prime_part and their means, BEAL_NS_FINITE_PRIMES,              *)
(*   BEAL_NS_DENOMINATORS_EVENTUALLY, beal_ns_flag_rate, beal_ns_flag_box    *)
(*   and its lemmas except BEAL_NS_FLAG_BOX_CROSS) are for a field k:K ring  *)
(*   of ANY type K, in the vocabulary of                                     *)
(*   Beal/beal_neutral_substitution_minkowski.ml: a place function is r on   *)
(*   (K->real)+(K->bool), that it has the mean m is                          *)
(*   tr_arith_gauge_has_mean k r m, the weight of a finite place v is        *)
(*   tr_arith_place_weight k (INR v), its residue prime is                   *)
(*   tr_arith_fin_place_res_prime k v. The entries of beal_ns_flag_box are   *)
(*   ring_of_int k of the entries of the flag.                               *)
(* - Everything with an input s:beal_input (Beal/beal_spectral.ml) is at the *)
(*   type complex: k:complex ring with beal_spectral_field k, the arithmetic *)
(*   of the field is complex arithmetic (in beal_ns_loose and in             *)
(*   beal_spectral_flag_cross fl x), and for such k the ring operations of   *)
(*   the boxes are the complex ones (BEAL_SPECTRAL_FIELD_CLAUSES of          *)
(*   Beal/beal_spectral_support_field.ml).                                   *)
(* - Rows are pairs; a statement for both entries is the conjunction of the  *)
(*   statements for FST and SND; the index i of beal_ns_flag_rate is a       *)
(*   number (0 or 1; every i > 0 gives the value at 1).                      *)
(* - The family of the Galois elements at the finite places is               *)
(*   ph:(complex->bool)->complex->complex with ph v in                       *)
(*   group_carrier(galois_group (subfield_generated k {},k) I) at the finite *)
(*   places, a hypothesis of the statements that use the row                 *)
(*   beal_spectral_input_l s (beal_spectral_input_slot s (ph v)).            *)
(* - A finite set of finite places is S:(complex->bool)->bool with           *)
(*   FINITE S /\ S SUBSET tr_arith_fin_place k as hypotheses where           *)
(*   finiteness is used; a finite set of primes is a finite set of prime     *)
(*   numbers.                                                                *)
(* - That Q v holds for almost all finite places v is FINITE of the set of   *)
(*   the finite places with ~Q v. That a property holds for all small g > 0  *)
(*   is eventually (\g. ..) (atreal (&0) within {g | &0 < g}).               *)
(* - beal_ns_local and beal_ns_admits are conjunctions, with the conjuncts   *)
(*   as projection theorems (BEAL_NS_LOCAL_FLAG, _INTEGRAL, _LOOSE;          *)
(*   BEAL_NS_ADMITS_IN, _SMALL, _FIN). THE TYPING OF THE ROW IS PART         *)
(*   OF beal_ns_admits: its first two conjuncts say that the entries of x    *)
(*   lie in k, so that the existence statements produce rows of the field;   *)
(*   that x is not zero is ~(x = (Cx(&0),Cx(&0))). In beal_ns_loose the      *)
(*   quantifiers over a and b are over the carrier of k. In                  *)
(*   BEAL_NS_EVENTUALLY_LOOSE_BOX the box found has beal_ns_box k B, and     *)
(*   beal_ns_box k (beal_ns_flag_box k fl bd) is BEAL_NS_FLAG_BOX.           *)
(* - log is taken at residue primes of finite places and at primes           *)
(*   (positive); the sums are over finite sets.                              *)
(* - beal_ns_prime_part takes k (for the residue primes).                    *)
(* - BEAL_NS_FLAG_BOX_DET holds in every ring k, BEAL_NS_FLAG_BOX_MONO for   *)
(*   all k and v, BEAL_NS_DEN_RATE_NONNEG for all arguments;                 *)
(*   BEAL_NS_ADMITS_RESTRICT needs no hypothesis on k, s, ph, S.             *)
(* - BEAL_NS_ONE_BOX_BOUND and BEAL_NS_ADMITS_ONE have the validity of the   *)
(*   input, beal_spectral_input k emb s for some emb.                        *)
(* Inputs: Beal/beal_neutral_substitution_minkowski.ml (boxes,               *)
(* BEAL_NS_BOX_MINKOWSKI), Beal/beal_neutral_substitution_denominators.ml    *)
(* (beal_ns_denominators, beal_ns_den_log, beal_ns_log_band),                *)
(* Beal/beal_spectral.ml and Beal/beal_spectral_support_field.ml (flags,     *)
(* inputs, the field inside the complex numbers);                            *)
(* Tensor/tr_arith_gauge_basic.ml, Tensor/tr_arith_place_product.ml.         *)
(* Proofs. BEAL_NS_PRIME_PART_MEAN from TR_ARITH_PLACE_SUM_WEIGHT_BASE,      *)
(* BEAL_NS_FINITE_PRIMES from TR_ARITH_FIN_PLACE_FINITE_RES_PRIME,           *)
(* BEAL_NS_EVENTUALLY_LOOSE_BOX from TR_ARITH_FIN_PLACE_EVENTUALLY_ONE,      *)
(* BEAL_NS_ONE_BOX_BOUND from BEAL_NS_BOX_MINKOWSKI with                     *)
(* TR_ARITH_GAUGE_HAS_MEAN_ADD, _CONST_MUL, BEAL_NS_ADMITS_ONE from          *)
(* BEAL_NS_DEN_LOG_LIMIT: the continuity argument at g = 0 is an explicit    *)
(* bound (REAL_EXP_BOUND_LEMMA) and the limit in t is taken with epsilons.   *)
(* Further lemmas: BEAL_NS_HAS_MEAN_CONG, BEAL_NS_FIN_ABV, _FIN_ABV_COMB,    *)
(* _FIN_ABV_LIN, BEAL_NS_LOOSE_COORD, BEAL_NS_EXP_TWO_LOG,                   *)
(* BEAL_NS_LOOSE_BOX_AT, BEAL_NS_ADMITS_ONE_NEAR, _ADMITS_ONE_FINAL.         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_minkowski.ml";;
needs "Beal/beal_neutral_substitution_denominators.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_spectral_support_field.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Functions on the places supported at finitely many finite places, and     *)
(* their means.                                                              *)
(* ------------------------------------------------------------------------- *)

(* A function supported at the finite places in S *)
let beal_ns_finite_part = define
 `(!(S:(K->bool)->bool) (f:(K->bool)->real) (w:K->real).
        beal_ns_finite_part S f (INL w) = &0) /\
  (!(S:(K->bool)->bool) (f:(K->bool)->real) (v:K->bool).
        beal_ns_finite_part S f (INR v) = if v IN S then f v else &0)`;;

let BEAL_NS_FINITE_PART_MEAN = prove
 (`!(k:K ring) S f.
        number_field k /\ FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> tr_arith_gauge_has_mean k (beal_ns_finite_part S f)
              (sum S (\v. tr_arith_place_weight k (INR v) * f v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_arith_gauge_has_mean] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tr_arith_gauge_light] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (INR:(K->bool)->(K->real)+(K->bool)) S` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_SUM_THM; IN_ELIM_THM;
      beal_ns_finite_part; IN_IMAGE; injectivity "sum"] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `beal_ns_finite_part (S:(K->bool)->bool) f:
                  (K->real)+(K->bool)->real`;
                 `IMAGE (INR:(K->bool)->(K->real)+(K->bool)) S`]
    TR_ARITH_GAUGE_MEAN_SUPERSET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[SUBSET; TR_ARITH_FIN_PLACE_PLACE_EQ];
      REWRITE_TAC[FORALL_SUM_THM; beal_ns_finite_part; IN_IMAGE;
                  injectivity "sum"] THEN
      MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM; beal_ns_finite_part]);;

(* A function supported over the set P of primes *)
let beal_ns_prime_part = define
 `(!(k:K ring) (P:num->bool) (f:num->real) (w:K->real).
        beal_ns_prime_part k P f (INL w) = &0) /\
  (!(k:K ring) (P:num->bool) (f:num->real) (v:K->bool).
        beal_ns_prime_part k P f (INR v) =
        if tr_arith_fin_place_res_prime k v IN P
        then f (tr_arith_fin_place_res_prime k v) else &0)`;;

(* A function with a mean may be changed outside the places *)
let BEAL_NS_HAS_MEAN_CONG = prove
 (`!(k:K ring) f g m.
        (!v. v IN tr_arith_place k ==> f v = g v) /\
        tr_arith_gauge_has_mean k g m
        ==> tr_arith_gauge_has_mean k f m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_arith_gauge_has_mean; tr_arith_gauge_light;
              tr_arith_gauge_mean] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{v | v IN tr_arith_place (k:K ring) /\
         ~((f:(K->real)+(K->bool)->real) v = &0)} =
    {v | v IN tr_arith_place k /\ ~(g v = &0)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let BEAL_NS_PRIME_PART_MEAN = prove
 (`!(k:K ring) P f.
        number_field k /\ FINITE P /\ (!p. p IN P ==> prime p)
        ==> tr_arith_gauge_has_mean k (beal_ns_prime_part k P f) (sum P f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_NS_HAS_MEAN_CONG THEN
  EXISTS_TAC
   `\v. sum P (\p. if tr_arith_place_base (k:K ring) v = SOME p
                   then (f:num->real) p else &0)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_SUM_THM; beal_ns_prime_part; tr_arith_place_base;
                distinctness "option"; injectivity "option"; SUM_0] THEN
    X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p. (if tr_arith_fin_place_res_prime (k:K ring) v = p
           then (f:num->real) p else &0) =
          (if p = tr_arith_fin_place_res_prime k v
           then f (tr_arith_fin_place_res_prime k v) else &0)`
     (fun th -> REWRITE_TAC[th; SUM_DELTA]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_arith_gauge_has_mean] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_arith_gauge_light] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[TR_ARITH_PLACE_FINITE_BASE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_arith_gauge_mean] THEN
  SUBGOAL_THEN
   `!v. tr_arith_place_weight (k:K ring) v *
        (if tr_arith_place_base k v = SOME p then (f:num->real) p else &0) =
        f p * (if tr_arith_place_base k v = SOME p
               then tr_arith_place_weight k v else &0)`
   (fun th -> REWRITE_TAC[th; SUM_LMUL]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_PLACE_SUM_WEIGHT_BASE]);;

let BEAL_NS_FINITE_PRIMES = prove
 (`!(k:K ring) P.
        number_field k /\ FINITE P /\ (!p. p IN P ==> prime p)
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        tr_arith_fin_place_res_prime k v IN P}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\p. tr_arith_p_place (k:K ring) p) P)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
               TR_ARITH_FIN_PLACE_FINITE_RES_PRIME] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE; tr_arith_p_place] THEN
  MESON_TAC[]);;

(* Large denominator places avoid any exceptional set                        *)
let BEAL_NS_DENOMINATORS_EVENTUALLY = prove
 (`!(k:K ring) bi Q.
        number_field k /\ FINITE {v | v IN tr_arith_fin_place k /\ ~Q v}
        ==> ?B. !bd. B <= beal_band_lo bd
                     ==> !v. v IN tr_arith_fin_place k /\
                             tr_arith_fin_place_res_prime k v IN
                             beal_ns_denominators bi bd
                             ==> Q v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`\v:K->bool. &(tr_arith_fin_place_res_prime (k:K ring)
    v)`] o MATCH_MP UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
  MP_TAC(SPECL [`bi:beal_band`; `a + &1`] BEAL_NS_DENOMINATORS_LARGE) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The box of a flag on a band.                                              *)
(* ------------------------------------------------------------------------- *)

(* Flag coefficient budgets (in log units) *)
let beal_ns_flag_rate = new_definition
 `beal_ns_flag_rate (fl:beal_flag) (bd:beal_band) (i:num) =
    if i = 0 then beal_band_lo bd * (beal_spectral_flag_w fl / &2)
    else --(beal_band_hi bd) * (beal_spectral_flag_w fl / &2)`;;

(* The box of a flag: its rows, with the radii beal_ns_flag_rate *)
let beal_ns_flag_box = new_definition
 `beal_ns_flag_box (k:K ring) (fl:beal_flag) (bd:beal_band) =
    ((ring_of_int k (FST(beal_spectral_flag_alpha fl)),
      ring_of_int k (SND(beal_spectral_flag_alpha fl))),
     (ring_of_int k (FST(beal_spectral_flag_beta fl)),
      ring_of_int k (SND(beal_spectral_flag_beta fl)))),
    (beal_ns_flag_rate fl bd 0,beal_ns_flag_rate fl bd 1)`;;

(* The box of a flag is a box *)
let BEAL_NS_FLAG_BOX = prove
 (`!(k:K ring) fl bd. beal_ns_box k (beal_ns_flag_box k fl bd)`,
  REWRITE_TAC[beal_ns_box; beal_ns_flag_box; beal_ns_box_b; RING_OF_INT]);;

(* The determinant of the box of a flag is 1 (in every ring) *)
let BEAL_NS_FLAG_BOX_DET = prove
 (`!(k:K ring) fl bd. beal_ns_box_det k (beal_ns_flag_box k fl bd) = ring_1 k`,
  ASM_SMT_TAC[beal_ns_box_det; beal_ns_flag_box; beal_ns_box_b; RING_OF_INT_MUL;
    RING_OF_INT_SUB; BEAL_SPECTRAL_FLAG_DET; RING_OF_INT_1]);;

let BEAL_NS_FLAG_BOX_UNIT = prove
 (`!(k:K ring) fl bd v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> beal_ns_box_unit_det k (beal_ns_flag_box k fl bd) v`,
  ASM_SMT_TAC[beal_ns_box_unit_det; BEAL_NS_FLAG_BOX_DET; TR_ARITH_FIN_PLACE_ABV;
    ABSOLUTE_VALUE_1; NUMBER_FIELD_IMP_FIELD; field]);;

let BEAL_NS_FLAG_BOX_VOL = prove
 (`!(k:K ring) fl bd.
        beal_ns_box_vol (beal_ns_flag_box k fl bd) =
        (beal_band_lo bd - beal_band_hi bd) * (beal_spectral_flag_w fl / &2)`,
  ASM_SMT_TAC[beal_ns_box_vol; beal_ns_flag_box; beal_ns_box_w; beal_ns_flag_rate]);;

let BEAL_NS_FLAG_BOX_MONO = prove
 (`!(k:K ring) fl bd bd' v x.
        beal_ns_box_contains k (beal_ns_flag_box k fl bd) v x /\
        beal_band_le bd' bd
        ==> beal_ns_box_contains k (beal_ns_flag_box k fl bd') v x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ns_box_contains; beal_ns_flag_box; beal_ns_box_b;
              beal_ns_box_w; beal_ns_flag_rate; BEAL_BAND_LE_IFF] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:K` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:K` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_W_NONNEG) THEN DISCH_TAC THEN
  CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
    `a <= b ==> b <= c ==> a <= c`)) THEN
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_RMUL]);;

(* The laws of the absolute value of a finite place, in one statement, and   *)
(* the ultrametric bound of a combination with integer coefficients          *)
let BEAL_NS_FIN_ABV = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> tr_arith_fin_place_abv k v (ring_0 k) = &0 /\
            tr_arith_fin_place_abv k v (ring_1 k) = &1 /\
            (!x. x IN ring_carrier k ==> &0 <= tr_arith_fin_place_abv k v x) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k v (ring_mul k x y) =
                       tr_arith_fin_place_abv k v x *
                       tr_arith_fin_place_abv k v y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> tr_arith_fin_place_abv k v (ring_add k x y) <=
                       max (tr_arith_fin_place_abv k v x)
                           (tr_arith_fin_place_abv k v y)) /\
            (!n. tr_arith_fin_place_abv k v (ring_of_int k n) <= &1)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_IS_NONARCHIMEDEAN;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_1;
    NUMBER_FIELD_IMP_FIELD; field; ABSOLUTE_VALUE_POS;
    ABSOLUTE_VALUE_MUL; NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT]);;

let BEAL_NS_FIN_ABV_COMB = prove
 (`!(k:K ring) v c1 c2 e1 e2 m n.
        number_field k /\ v IN tr_arith_fin_place k /\
        c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
        tr_arith_fin_place_abv k v c1 <= e1 /\
        tr_arith_fin_place_abv k v c2 <= e2
        ==> tr_arith_fin_place_abv k v
              (ring_add k (ring_mul k c1 (ring_of_int k m))
                          (ring_mul k c2 (ring_of_int k n))) <= max e1 e2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_FIN_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mul k c1 (ring_of_int (k:K ring) m)`;
    `ring_mul k c2 (ring_of_int (k:K ring) n)`] o
    check (can (find_term (fun t -> t = `max:real->real->real`))
                         o concl)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT] THEN
  SUBGOAL_THEN
   `tr_arith_fin_place_abv k v c1 *
    tr_arith_fin_place_abv k v (ring_of_int (k:K ring) m) <=
    tr_arith_fin_place_abv k v c1 * &1 /\
    tr_arith_fin_place_abv k v c2 *
    tr_arith_fin_place_abv k v (ring_of_int (k:K ring) n) <=
    tr_arith_fin_place_abv k v c2 * &1`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
    ASM_REAL_ARITH_TAC]);;

let BEAL_NS_FLAG_BOX_BOUND = prove
 (`!(k:K ring) fl bd v x.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_ns_box_contains k (beal_ns_flag_box k fl bd) v x
        ==> tr_arith_fin_place_abv k v (FST x) <=
            exp(beal_band_lo bd * (beal_spectral_flag_w fl / &2)) /\
            tr_arith_fin_place_abv k v (SND x) <=
            exp(beal_band_lo bd * (beal_spectral_flag_w fl / &2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ns_box_contains; beal_ns_flag_box; beal_ns_box_b;
              beal_ns_box_w; beal_ns_flag_rate] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `exp(--beal_band_hi bd * beal_spectral_flag_w fl / &2) <=
    exp(beal_band_lo bd * beal_spectral_flag_w fl / &2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_SMT_TAC[REAL_LE_MUL; BEAL_BAND_HI_POS; BEAL_BAND_POS;
      BEAL_SPECTRAL_FLAG_W_NONNEG];
    ALL_TAC] THEN
  CONJ_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `max (exp(beal_band_lo bd * beal_spectral_flag_w fl / &2))
        (exp(--beal_band_hi bd * beal_spectral_flag_w fl / &2))` THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC BEAL_NS_FIN_ABV_COMB THEN ASM_REWRITE_TAC[];
     ASM_REAL_ARITH_TAC]));;

(* The bound for beal_spectral_flag_cross (the field inside the complex      *)
(* numbers)                                                                  *)
let BEAL_NS_FLAG_BOX_CROSS = prove
 (`!k fl bd v x.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        beal_ns_box_contains k (beal_ns_flag_box k fl bd) v x
        ==> tr_arith_fin_place_abv k v (beal_spectral_flag_cross fl x) <=
            exp(--(beal_band_hi bd) * (beal_spectral_flag_w fl / &2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_ns_box_contains; beal_ns_flag_box; beal_ns_box_b;
              beal_ns_box_w; beal_ns_flag_rate] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_pair o rand o concl)) THEN
  ASM_REWRITE_TAC[beal_spectral_flag_cross] THEN
  SUBGOAL_THEN
   `Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) *
    Cx(real_of_int(SND(beal_spectral_flag_beta fl))) -
    Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) *
    Cx(real_of_int(FST(beal_spectral_flag_beta fl))) = Cx(&1)`
  MP_TAC THENL
   [ASM_SMT_TAC[CX_MUL; CX_SUB; BEAL_SPECTRAL_FLAG_DET];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) *
      (c1 * Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) +
       c2 * Cx(real_of_int(SND(beal_spectral_flag_beta fl)))) -
      Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) *
      (c1 * Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) +
       c2 * Cx(real_of_int(FST(beal_spectral_flag_beta fl)))) = c2`
    SUBST1_TAC THENL [MP_TAC th THEN CONV_TAC COMPLEX_RING; ALL_TAC]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Loose rows at a denominator place.                                        *)
(* ------------------------------------------------------------------------- *)

(* A loose row: a local permitted row at a denominator place *)
let beal_ns_loose = new_definition
 `beal_ns_loose (k:complex ring) (s:beal_input)
                (ph:(complex->bool)->complex->complex)
                (v:complex->bool) (x:complex#complex) <=>
    ?a b. a IN ring_carrier k /\
          FST b IN ring_carrier k /\ SND b IN ring_carrier k /\
          tr_arith_fin_place_abv k v a <=
          exp(&2 * log(&(tr_arith_fin_place_res_prime k v))) /\
          tr_arith_fin_place_abv k v (FST b) <= &1 /\
          tr_arith_fin_place_abv k v (SND b) <= &1 /\
          x = (a * FST(beal_spectral_input_l s
                         (beal_spectral_input_slot s (ph v))) + FST b,
               a * SND(beal_spectral_input_l s
                         (beal_spectral_input_slot s (ph v))) + SND b)`;;

let BEAL_NS_LOOSE_OF_INTEGRAL = prove
 (`!k s ph v x.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
        tr_arith_fin_place_abv k v (FST x) <= &1 /\
        tr_arith_fin_place_abv k v (SND x) <= &1
        ==> beal_ns_loose k s ph v x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_ns_loose] THEN
  MAP_EVERY EXISTS_TAC [`Cx(&0)`; `x:complex#complex`] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; BEAL_SPECTRAL_FIELD_NUMBER_FIELD;
    BEAL_SPECTRAL_FIELD_CLOSED; BEAL_NS_FIN_ABV; BEAL_SPECTRAL_FIELD_CLAUSES;
    REAL_EXP_POS_LE]);;

(* The ultrametric bound of a l + b for l integral at the place *)
let BEAL_NS_FIN_ABV_LIN = prove
 (`!(k:K ring) v a l b E.
        number_field k /\ v IN tr_arith_fin_place k /\
        a IN ring_carrier k /\ l IN ring_carrier k /\ b IN ring_carrier k /\
        tr_arith_fin_place_abv k v l <= &1 /\
        tr_arith_fin_place_abv k v a <= E /\
        tr_arith_fin_place_abv k v b <= &1 /\ &1 <= E
        ==> tr_arith_fin_place_abv k v (ring_add k (ring_mul k a l) b) <= E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_FIN_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_mul k a l:K`; `b:K`] o
    check (can (find_term (fun t -> t = `max:real->real->real`))
                         o concl)) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `tr_arith_fin_place_abv (k:K ring) v a * tr_arith_fin_place_abv k v l <=
    tr_arith_fin_place_abv k v a * &1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC]);;

let BEAL_NS_LOOSE_COORD = prove
 (`!k v a l b E.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        a IN ring_carrier k /\ l IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier k /\
        tr_arith_fin_place_abv k v a <= E /\
        tr_arith_fin_place_abv k v b <= &1 /\ &1 <= E
        ==> tr_arith_fin_place_abv k v (a * l + b) <= E`,
  ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; BEAL_NS_FIN_ABV_LIN;
    BEAL_SPECTRAL_FIELD_CLAUSES; RING_OF_INTEGERS_SUBSET;
      TR_ARITH_FIN_PLACE_ABV_LE_ONE]);;

let BEAL_NS_LOOSE_BOUND = prove
 (`!k emb s ph v x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        ph v IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        beal_ns_loose k s ph v x
        ==> tr_arith_fin_place_abv k v (FST x) <=
            exp(&2 * log(&(tr_arith_fin_place_res_prime k v))) /\
            tr_arith_fin_place_abv k v (SND x) <=
            exp(&2 * log(&(tr_arith_fin_place_res_prime k v)))`,
  ASM_SMT_TAC[beal_ns_loose; BEAL_SPECTRAL_INPUT_SLOT_LT; BEAL_SPECTRAL_INPUT_L_INT;
    BEAL_SPECTRAL_FIELD_NUMBER_FIELD; REAL_EXP_LE_X; BEAL_NS_PRIME_LOG_POS;
    TR_ARITH_FIN_PLACE_RES_PRIME; BEAL_NS_LOOSE_COORD]);;

(* The box of the loose rows at a place where one entry of the row l is a    *)
(* unit: the rows l and a unit vector, the radii 2 log p and 0               *)
let BEAL_NS_EXP_TWO_LOG = prove
 (`!p. prime p ==> exp(&2 * log(&p)) = &p pow 2`,
  ASM_SMT_TAC[REAL_EXP_N; EXP_LOG; BEAL_NS_PRIME_POS]);;

let BEAL_NS_LOOSE_BOX_AT = prove
 (`!k v l0 l1.
        beal_spectral_field k /\ v IN tr_arith_fin_place k /\
        l0 IN ring_carrier k /\ l1 IN ring_carrier k /\
        (tr_arith_fin_place_abv k v l0 = &1 \/
         tr_arith_fin_place_abv k v l1 = &1)
        ==> ?B. beal_ns_box k B /\
                beal_ns_box_unit_det k B v /\
                beal_ns_box_exact k B v /\
                beal_ns_box_vol B =
                &2 * log(&(tr_arith_fin_place_res_prime k v)) /\
                !x. beal_ns_box_contains k B v x
                    ==> ?a b. a IN ring_carrier k /\
                              FST b IN ring_carrier k /\
                              SND b IN ring_carrier k /\
                              tr_arith_fin_place_abv k v a <=
                              exp(&2 * log(&(tr_arith_fin_place_res_prime
                                               k v))) /\
                              tr_arith_fin_place_abv k v (FST b) <= &1 /\
                              tr_arith_fin_place_abv k v (SND b) <= &1 /\
                              x = (a * l0 + FST b,a * l1 + SND b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_CLOSED) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SPEC `0` (CONJUNCT1 th)) THEN
    ASSUME_TAC(SPEC `1` (CONJUNCT1 th)) THEN
    ASSUME_TAC(SPEC `tr_arith_fin_place_res_prime k (v:complex->bool)`
                (CONJUNCT1 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT2 th)) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_ABV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 5 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 7 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_ABV_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:complex ring`; `v:complex->bool`]
    TR_ARITH_FIN_PLACE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime k (v:complex->bool)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_NS_PRIME_POS) THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier (k:complex ring) /\
        tr_arith_fin_place_abv k v a = exp(&2 * log(&p))`
  ASSUME_TAC THENL
   [EXISTS_TAC `inv(Cx(&p)) pow 2` THEN
    ASM_SIMP_TAC[BEAL_NS_EXP_TWO_LOG; REAL_INV_INV];
    ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [EXISTS_TAC `((l0:complex,l1:complex),(Cx(&0),Cx(&1))),
                (&2 * log(&p),&0)`;
    EXISTS_TAC `((l0:complex,l1:complex),(Cx(&1),Cx(&0))),
                (&2 * log(&p),&0)`] THEN
  ASM_SIMP_TAC[beal_ns_box; beal_ns_box_unit_det; beal_ns_box_exact; beal_ns_box_vol;
    beal_ns_box_det; beal_ns_box_contains; beal_ns_box_b; beal_ns_box_w;
    REAL_ADD_RID; REAL_EXP_0; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID; COMPLEX_SUB_RZERO;
    COMPLEX_SUB_LZERO; COMPLEX_ADD_RID] THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  X_GEN_TAC `x:complex#complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:complex` (X_CHOOSE_THEN `c2:complex`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `c1:complex` THENL
   [EXISTS_TAC `(Cx(&0),c2:complex)`; EXISTS_TAC `(c2:complex,Cx(&0))`] THEN
  ASM_SMT_TAC[COMPLEX_ADD_RID]);;

let BEAL_NS_EVENTUALLY_LOOSE_BOX = prove
 (`!k emb s ph.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!v. v IN tr_arith_fin_place k
             ==> ph v IN
                 group_carrier(galois_group (subfield_generated k {},k) I))
        ==> FINITE
             {v | v IN tr_arith_fin_place k /\
                  ~(?B. beal_ns_box k B /\
                        beal_ns_box_unit_det k B v /\
                        beal_ns_box_exact k B v /\
                        beal_ns_box_vol B =
                        &2 * log(&(tr_arith_fin_place_res_prime k v)) /\
                        !x. beal_ns_box_contains k B v x
                            ==> beal_ns_loose k s ph v x)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_X_INT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_INPUT_X_NE_ZERO) THEN
  ABBREV_TAC `x0 = beal_spectral_input_x s` THEN
  SUBGOAL_THEN
   `?c. c IN ring_carrier k /\ ~(c = Cx(&0)) /\
        (c = FST(x0:complex#complex) \/ c = SND x0)`
   (X_CHOOSE_THEN `c:complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\ta. {v | v IN tr_arith_fin_place k /\
                            ~(tr_arith_fin_place_abv k v (ta (c:complex)) =
                              &1)})
                  (group_carrier
                     (galois_group (subfield_generated k {},k) I)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[FINITE_IMAGE;
     FINITE_GALOIS_GROUP; number_field; BEAL_SPECTRAL_GAL_HOM;
     BEAL_SPECTRAL_FIELD_HOM_CLAUSES; TR_ARITH_FIN_PLACE_EVENTUALLY_ONE;
     BEAL_SPECTRAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN
  X_GEN_TAC `v:complex->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `(ph:(complex->bool)->complex->complex) v` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `s:beal_input`; `(ph:(complex->bool)->complex->complex) v`]
    BEAL_SPECTRAL_INPUT_SLOT_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SMT_TAC[BEAL_SPECTRAL_GAL_HOM; BEAL_NS_LOOSE_BOX_AT; beal_ns_loose;
    RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The local requirements and the requirements on an auxiliary row.          *)
(* ------------------------------------------------------------------------- *)

(* The local requirements on an auxiliary row at a finite place              *)
let beal_ns_local = new_definition
 `beal_ns_local (k:complex ring) (s:beal_input)
                (ph:(complex->bool)->complex->complex)
                (S:(complex->bool)->bool) (bd:beal_band)
                (v:complex->bool) (x:complex#complex) <=>
    (v IN S
     ==> beal_ns_box_contains k
           (beal_ns_flag_box k (beal_spectral_input_flag s v) bd) v x) /\
    (~(v IN S) /\
     ~(tr_arith_fin_place_res_prime k v IN
       beal_ns_denominators (beal_spectral_input_band s) bd)
     ==> tr_arith_fin_place_abv k v (FST x) <= &1 /\
         tr_arith_fin_place_abv k v (SND x) <= &1) /\
    (~(v IN S) ==> beal_ns_loose k s ph v x)`;;

let BEAL_NS_LOCAL_FLAG = prove
 (`!k s ph S bd v x.
        beal_ns_local k s ph S bd v x /\ v IN S
        ==> beal_ns_box_contains k
              (beal_ns_flag_box k (beal_spectral_input_flag s v) bd) v x`,
  SIMP_TAC[beal_ns_local]);;

let BEAL_NS_LOCAL_INTEGRAL = prove
 (`!k s ph S bd v x.
        beal_ns_local k s ph S bd v x /\ ~(v IN S) /\
        ~(tr_arith_fin_place_res_prime k v IN
          beal_ns_denominators (beal_spectral_input_band s) bd)
        ==> tr_arith_fin_place_abv k v (FST x) <= &1 /\
            tr_arith_fin_place_abv k v (SND x) <= &1`,
  SIMP_TAC[beal_ns_local]);;

let BEAL_NS_LOCAL_LOOSE = prove
 (`!k s ph S bd v x.
        beal_ns_local k s ph S bd v x /\ ~(v IN S)
        ==> beal_ns_loose k s ph v x`,
  SIMP_TAC[beal_ns_local]);;

(* The requirements on a row, with discount d at infinity. The first two     *)
(* conjuncts are the typing of the row.                                      *)
let beal_ns_admits = new_definition
 `beal_ns_admits (k:complex ring) (s:beal_input)
                 (ph:(complex->bool)->complex->complex)
                 (S:(complex->bool)->bool) (d:real) (bd:beal_band)
                 (x:complex#complex) <=>
    FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
    ~(x = (Cx(&0),Cx(&0))) /\
    (!v. v IN infinite_places k
         ==> v (FST x) <= exp(--(beal_band_hi bd) * d) /\
             v (SND x) <= exp(--(beal_band_hi bd) * d)) /\
    (!v. v IN tr_arith_fin_place k ==> beal_ns_local k s ph S bd v x)`;;

(* The typing of an admissible row *)
let BEAL_NS_ADMITS_IN = prove
 (`!k s ph S d bd x.
        beal_ns_admits k s ph S d bd x
        ==> FST x IN ring_carrier k /\ SND x IN ring_carrier k`,
  SIMP_TAC[beal_ns_admits]);;

let BEAL_NS_ADMITS_SMALL = prove
 (`!k s ph S d bd x v.
        beal_ns_admits k s ph S d bd x /\ v IN infinite_places k
        ==> v (FST x) <= exp(--(beal_band_hi bd) * d) /\
            v (SND x) <= exp(--(beal_band_hi bd) * d)`,
  SIMP_TAC[beal_ns_admits]);;

let BEAL_NS_ADMITS_FIN = prove
 (`!k s ph S d bd x v.
        beal_ns_admits k s ph S d bd x /\ v IN tr_arith_fin_place k
        ==> beal_ns_local k s ph S bd v x`,
  SIMP_TAC[beal_ns_admits]);;

let BEAL_NS_ADMITS_RESTRICT = prove
 (`!k s ph S d bd bd' x.
        beal_ns_admits k s ph S d bd x /\ &0 <= d /\ beal_band_le bd' bd
        ==> beal_ns_admits k s ph S d bd' x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_admits] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_BAND_LE_IFF]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:complex->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:complex->real`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `e <= e' ==> a <= e /\ b <= e ==> a <= e' /\ b <= e'`) THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_RMUL];
    X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:complex->bool`) THEN
    ASM_REWRITE_TAC[beal_ns_local] THEN ASM_SMT_TAC[BEAL_NS_FLAG_BOX_MONO;
      BEAL_NS_DENOMINATORS_ANTI]]);;

(* 2 log p at the finite places over the denominator primes p *)
let beal_ns_den_rate = new_definition
 `beal_ns_den_rate (k:complex ring) (s:beal_input) (bd:beal_band) =
    beal_ns_prime_part k
      (beal_ns_denominators (beal_spectral_input_band s) bd)
      (\p. &2 * log(&p))`;;

let BEAL_NS_DEN_RATE_MEAN = prove
 (`!k s bd.
        number_field k
        ==> tr_arith_gauge_has_mean k (beal_ns_den_rate k s bd)
              (&2 * beal_ns_den_log (beal_spectral_input_band s) bd)`,
  ASM_SMT_TAC[beal_ns_den_rate; beal_ns_den_log; SUM_LMUL; BEAL_NS_PRIME_PART_MEAN;
    BEAL_NS_DENOMINATORS_FINITE; BEAL_NS_DENOMINATORS_PRIME]);;

(* beal_ns_den_rate is nonnegative, for all arguments *)
let BEAL_NS_DEN_RATE_NONNEG = prove
 (`!k s bd v. &0 <= beal_ns_den_rate k s bd (INR v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_ns_den_rate; beal_ns_prime_part] THEN
  ASM_SMT_TAC[BEAL_NS_DENOMINATORS_PRIME; BEAL_NS_PRIME_LOG_POS]);;

let BEAL_NS_LOCAL_BOUND = prove
 (`!k emb s ph S bd v x.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        ph v IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        beal_ns_local k s ph S bd v x /\ ~(v IN S)
        ==> tr_arith_fin_place_abv k v (FST x) <=
            exp(beal_ns_den_rate k s bd (INR v)) /\
            tr_arith_fin_place_abv k v (SND x) <=
            exp(beal_ns_den_rate k s bd (INR v))`,
  ASM_SMT_TAC[beal_ns_den_rate; beal_ns_prime_part; BEAL_NS_LOOSE_BOUND;
    BEAL_NS_LOCAL_LOOSE; REAL_EXP_0; BEAL_NS_LOCAL_INTEGRAL]);;

let beal_ns_flag_total = new_definition
 `beal_ns_flag_total (k:complex ring) (s:beal_input)
                     (S:(complex->bool)->bool) =
    sum S (\v. tr_arith_place_weight k (INR v) *
               (beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))`;;

let beal_ns_flag_part = new_definition
 `beal_ns_flag_part (s:beal_input) (S:(complex->bool)->bool) =
    beal_ns_finite_part S
      (\v. beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)`;;

let BEAL_NS_FLAG_PART_MEAN = prove
 (`!k s S.
        number_field k /\ FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> tr_arith_gauge_has_mean k (beal_ns_flag_part s S)
                                      (beal_ns_flag_total k s S)`,
  ASM_SMT_TAC[beal_ns_flag_part; beal_ns_flag_total; BEAL_NS_FINITE_PART_MEAN]);;

(* ------------------------------------------------------------------------- *)
(* Existence of admissible rows.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_ONE_BOX_BOUND = prove
 (`!k emb s ph S.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!v. v IN tr_arith_fin_place k
             ==> ph v IN
                 group_carrier(galois_group (subfield_generated k {},k) I)) /\
        FINITE S /\ S SUBSET tr_arith_fin_place k
        ==> ?C B. !bd. B <= beal_band_lo bd
                       ==> !d. C - (&2 * beal_ns_den_log
                                           (beal_spectral_input_band s) bd +
                                    (beal_band_lo bd - beal_band_hi bd) *
                                    beal_ns_flag_total k s S) / &2 <=
                               --(beal_band_hi bd) * d
                               ==> ?x. beal_ns_admits k s ph S d bd x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL [`k:complex ring`; `S:(complex->bool)->bool`]
    BEAL_NS_BOX_MINKOWSKI) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  DISCH_THEN(LABEL_TAC "mink") THEN
  ABBREV_TAC
   `PB = \(v:complex->bool) (B:((complex#complex)#(complex#complex))#(real#real)).
           beal_ns_box k B /\
           beal_ns_box_unit_det k B v /\
           beal_ns_box_exact k B v /\
           beal_ns_box_vol B =
           &2 * log(&(tr_arith_fin_place_res_prime k v)) /\
           !x. beal_ns_box_contains k B v x ==> beal_ns_loose k s ph v x` THEN
  MP_TAC(ISPECL [`k:complex ring`; `beal_spectral_input_band s`;
                 `\v:complex->bool. ~(v IN (S:(complex->bool)->bool)) /\
                     ?B:((complex#complex)#(complex#complex))#(real#real).
                        (PB:(complex->bool)->
                            ((complex#complex)#(complex#complex))#(real#real)
                            ->bool) v B`]
    BEAL_NS_DENOMINATORS_EVENTUALLY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(S:(complex->bool)->bool) UNION
      {v | v IN tr_arith_fin_place (k:complex ring) /\
           ~(?B:((complex#complex)#(complex#complex))#(real#real).
                (PB:(complex->bool)->
                    ((complex#complex)#(complex#complex))#(real#real)->bool)
                v B)}` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION] THEN EXPAND_TAC "PB" THEN
      ASM_SIMP_TAC[BEAL_NS_EVENTUALLY_LOOSE_BOX];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B0:real` THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  X_GEN_TAC `bd:beal_band` THEN DISCH_TAC THEN X_GEN_TAC `d:real` THEN
  DISCH_TAC THEN
  REMOVE_THEN "ev" (MP_TAC o SPEC `bd:beal_band`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  ABBREV_TAC `dn = beal_ns_denominators (beal_spectral_input_band s) bd` THEN
  ABBREV_TAC
   `ff = \v:complex->bool.
            if tr_arith_fin_place_res_prime (k:complex ring) v IN dn
            then (@B:((complex#complex)#(complex#complex))#(real#real).
                     (PB:(complex->bool)->
                         ((complex#complex)#(complex#complex))#(real#real)
                         ->bool) v B)
            else if v IN (S:(complex->bool)->bool)
                 then beal_ns_flag_box k (beal_spectral_input_flag s v) bd
                 else beal_ns_box_std k` THEN
  SUBGOAL_THEN
   `!v. v IN tr_arith_fin_place k
        ==> beal_ns_box k (ff v) /\ beal_ns_box_unit_det k (ff v) v /\
            (~(v IN S) ==> beal_ns_box_exact k (ff v) v) /\
            beal_ns_den_rate k s bd (INR v) +
            (beal_band_lo bd - beal_band_hi bd) *
            beal_ns_flag_part s S (INR v) <= beal_ns_box_vol (ff v) /\
            (~(v IN S) /\ ~(tr_arith_fin_place_res_prime k v IN dn)
             ==> ff v = beal_ns_box_std k) /\
            (!x. beal_ns_box_contains k (ff v) v x
                 ==> beal_ns_local k s ph S bd v x)`
  (LABEL_TAC "ff") THENL
   [X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "ff" THEN
    ASM_REWRITE_TAC[beal_ns_den_rate; beal_ns_prime_part; beal_ns_flag_part;
                    beal_ns_finite_part; beal_ns_local] THEN
    ASM_SMT_TAC[BEAL_NS_FLAG_BOX; BEAL_NS_FLAG_BOX_UNIT; BEAL_NS_FLAG_BOX_VOL;
      BEAL_NS_BOX_STD; BEAL_NS_BOX_UNIT_DET_STD; BEAL_NS_BOX_EXACT_STD;
      BEAL_NS_BOX_VOL_STD; BEAL_NS_BOX_CONTAINS_STD; BEAL_NS_LOOSE_OF_INTEGRAL];
    ALL_TAC] THEN
  REMOVE_THEN "mink" (MP_TAC o SPECL
   [`ff:(complex->bool)->((complex#complex)#(complex#complex))#(real#real)`;
    `\v. beal_ns_den_rate k s bd v +
         (beal_band_lo bd - beal_band_hi bd) * beal_ns_flag_part s S v`;
    `&2 * beal_ns_den_log (beal_spectral_input_band s) bd +
     (beal_band_lo bd - beal_band_hi bd) * beal_ns_flag_total k s S`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `(S:(complex->bool)->bool) UNION
        {v | v IN tr_arith_fin_place (k:complex ring) /\
             tr_arith_fin_place_res_prime k v IN (dn:num->bool)}` THEN
      ASM_SMT_TAC[FINITE_UNION; BEAL_NS_FINITE_PRIMES; BEAL_NS_DENOMINATORS_FINITE;
        BEAL_NS_DENOMINATORS_PRIME];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[TR_ARITH_GAUGE_HAS_MEAN_ADD; BEAL_NS_DEN_RATE_MEAN; ETA_AX;
        TR_ARITH_GAUGE_HAS_MEAN_CONST_MUL; BEAL_NS_FLAG_PART_MEAN];
      ASM_SMT_TAC[];
      REWRITE_TAC[beal_ns_den_rate; beal_ns_prime_part; beal_ns_flag_part;
                  beal_ns_finite_part] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:complex#complex` THEN
  STRIP_TAC THEN REWRITE_TAC[beal_ns_admits] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
    [MATCH_MP BEAL_SPECTRAL_FIELD_CLAUSES th])) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex->real`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `e <= e' ==> a <= e /\ b <= e ==> a <= e' /\ b <= e'`) THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE];
    ASM_SMT_TAC[]]);;

(* Two real lemmas for BEAL_NS_ADMITS_ONE: the discounts near 0 and the      *)
(* inequality of BEAL_NS_ONE_BOX_BOUND from the limit of the denominator     *)
(* sums                                                                      *)
let BEAL_NS_ADMITS_ONE_NEAR = prove
 (`!lo hi ft d.
        &0 < lo /\ lo < hi /\ d < &1 / lo - &1 / hi
        ==> ?dl. &0 < dl /\
                 !g. &0 < g /\ g < dl
                     ==> exp g * (&1 / hi + ft / &2 + d) <
                         &1 / lo + ft / &2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = &1 / hi + ft / &2 + d` THEN
  ABBREV_TAC `M = &1 / lo + ft / &2` THEN
  EXISTS_TAC `min (inv(&2)) ((M - K) / (&2 * (abs K + &1)))` THEN
  SUBGOAL_THEN `&0 < &2 * (abs K + &1)` ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  X_GEN_TAC `g:real` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:real` REAL_EXP_BOUND_LEMMA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `g:real` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= g * abs K` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `exp g * K <= K + &2 * g * abs K` MP_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `&0 <= K \/ &0 <= --K`) THENL
     [SUBGOAL_THEN `exp g * K <= (&1 + &2 * g) * K` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= K ==> abs K = K`] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= (exp g - &1) * --K` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let BEAL_NS_ADMITS_ONE_FINAL = prove
 (`!C DL E G ft d lo hi mu.
        &0 < E /\ &0 < mu /\
        mu = (&1 / lo + ft / &2) - G * (&1 / hi + ft / &2 + d) /\
        abs C < (mu / &2) * E /\
        abs(DL / E - (&1 / lo - G / hi)) < mu / &2
        ==> C - (&2 * DL + (E - G * E) * ft) / &2 <= --(G * E) * d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&1 / lo - G / hi - mu / &2) * E < DL` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* For any discount strictly below the width, there is an auxiliary row on   *)
(* every sufficiently narrow and high band                                   *)
let BEAL_NS_ADMITS_ONE = prove
 (`!k emb s ph S d.
          beal_spectral_field k /\ beal_spectral_input k emb s /\
          (!v. v IN tr_arith_fin_place k
               ==> ph v IN
                   group_carrier(galois_group (subfield_generated k {},k) I)) /\
          FINITE S /\ S SUBSET tr_arith_fin_place k /\
          d < beal_band_width (beal_spectral_input_band s)
          ==> eventually
               (\g. &0 < g
                    ==> eventually
                         (\t. ?x. beal_ns_admits k s ph S d
                                    (beal_ns_log_band g t) x)
                         at_posinfinity)
               (atreal (&0) within {g | &0 < g})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_ONE_BOX_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `B0:real`
    (LABEL_TAC "box"))) THEN
  ABBREV_TAC `bi = beal_spectral_input_band s` THEN
  ABBREV_TAC `ft = beal_ns_flag_total k s S` THEN
  MP_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_LT) THEN
  MP_TAC(SPEC_ALL BEAL_BAND_LEN_POS) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`beal_band_lo bi`; `beal_band_hi bi`; `ft:real`; `d:real`]
    BEAL_NS_ADMITS_ONE_NEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM beal_band_width]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  EXISTS_TAC `min dl (beal_band_len bi)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `g:real` THEN STRIP_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC
   `mu = (&1 / beal_band_lo bi + ft / &2) -
         exp g * (&1 / beal_band_hi bi + ft / &2 + d)` THEN
  SUBGOAL_THEN `&0 < mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_NS_DEN_LOG_LIMIT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(MP_TAC o SPEC `mu / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `max b1 (max (&2 * abs C / mu) B0)` THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:real` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` REAL_EXP_POS_LT) THEN DISCH_TAC THEN
  REMOVE_THEN "box" (MP_TAC o SPEC `beal_ns_log_band g t`) THEN
  ASM_SIMP_TAC[BEAL_NS_LOG_BAND] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_NS_ADMITS_ONE_FINAL THEN
  MAP_EVERY EXISTS_TAC [`beal_band_lo bi`; `beal_band_hi bi`; `mu:real`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&2 * abs C < mu * exp t` MP_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `mu * t:real` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `&2 * abs C = (&2 * abs C / mu) * mu` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < mu` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      ASM_SMT_TAC[REAL_LE_RMUL];
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

type_invention_error := false;;
