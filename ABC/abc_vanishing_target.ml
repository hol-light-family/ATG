(* ========================================================================= *)
(* Simultaneous vanishing with a target (section 3.4):                       *)
(* ABC_VANISHING_TARGET_OF_AUX_BAD deduces the target lemma from the         *)
(* counting result (ABC_COUNT_AUX_BOUND) and the one-variable zero estimate  *)
(* (ABC_ZERO_BAD_BOUND). Get a nonzero f0 with strong directional vanishing  *)
(* by counting; one slice survives on the chart (T,1); the zero estimate     *)
(* bounds the bad bases of ratios; at the other targets a scaled derivative  *)
(* of small weight is nonzero, at a controlled cost in both directional      *)
(* orders; powers give the larger T. abc_vanishing_dir_good and              *)
(* abc_vanishing_target_good are stable under powers                         *)
(* (ABC_VANISHING_DIR_GOOD_POW, ABC_VANISHING_TARGET_GOOD_POW).              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_vanishing_statement.ml,                            *)
(*   ABC/abc_vanishing_bounds.ml and ABC/abc_zero_statement.ml.              *)
(*   ABC_VANISHING_TARGET_OF_AUX_BAD has no hypothesis for the counting      *)
(*   result and the zero estimate: its proof cites the theorems              *)
(*   ABC_COUNT_AUX_BOUND and ABC_ZERO_BAD_BOUND (the file also needs         *)
(*   ABC/abc_count_main.ml and ABC/abc_zero_main.ml); it states the target   *)
(*   lemma itself (no constant names it). The theorem is polymorphic in the  *)
(*   type variables I and K, with the finite sets iota:I->bool outside the   *)
(*   threshold and the rings k:K ring inside (the threshold is uniform in    *)
(*   k): there is P0 with the property for all p >= P0. The field is k with  *)
(*   perfect_field k and ring_char k = p; the multiple of T0 is Tn; the      *)
(*   logarithm of s is log(&s) (2 <= s is a hypothesis); the ratio of the    *)
(*   base components is ring_div k (x 0) (y 0); the bad set is a finite      *)
(*   S SUBSET ring_carrier k. It is cited at I = num, K = int                *)
(*   (ABC/abc_rational_selection.ml).                                        *)
(* - ABC_VANISHING_DIR_GOOD_POW and ABC_VANISHING_TARGET_GOOD_POW: the power *)
(*   is poly_pow r f n and the bound &n * D; f is in the slot ring and the   *)
(*   matrices c i have their entries for indices below 2 in the carrier of   *)
(*   abc_witt_w p s r; both have the hypothesis ~(p = 2) of the Witt ring    *)
(*   (ABC/abc_witt_vec.ml).                                                  *)
(* - Lemmas (prefix ABC_VANISHING_TARGET_): _CORE is the part after the zero *)
(*   estimate (a low-weight monomial m of the shifted chart polynomial, the  *)
(*   scaled derivative abc_vanishing_scaled_diff and its powers);            *)
(*   _WAEVAL_POLY, _WAEVAL_IN, _AFFINE_WP, _SLOT_WP and _SLOT_POLY are       *)
(*   carrier facts (local copies, independent of the lemmas of               *)
(*   ABC/abc_vanishing_extract.ml). The threshold P0 of                      *)
(*   ABC_VANISHING_TARGET_OF_AUX_BAD is the threshold of the zero estimate   *)
(*   plus 3, so that p is odd (the counting result and the Witt ring assume  *)
(*   ~(p = 2)).                                                              *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_vanishing_statement.ml";;
needs "ABC/abc_zero_statement.ml";;
needs "ABC/abc_vanishing_bounds.ml";;
needs "ABC/abc_witt_bounds.ml";;
needs "ABC/abc_count_main.ml";;
needs "ABC/abc_zero_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: slot polynomials.                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_TARGET_SLOT_POLY = prove
 (`!(r:A ring) s f.
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> ring_polynomial r f`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_DIR_GOOD_POW = prove
 (`!p s (r:A ring) eps D f n.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_vanishing_dir_good p s r eps D f
        ==> abc_vanishing_dir_good p s r eps (&n * D) (poly_pow r f n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_vanishing_dir_good] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `abc_count_x_wt p`;
                   `(&1 / &2 - eps) * D:real`; `f:(num#num->num)->A`; `n:num`]
           ABC_WITT_LOW_POW) THEN
    ASM_SMT_TAC[ABC_VANISHING_TARGET_SLOT_POLY];
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_POW_X_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:(num#num->num)->A`; `n:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `abc_count_x_base`;
                 `((&e - &1) / &2 - &3 / &2 * eps * &e) * D:real`;
                 `abc_count_pow_x p s (r:A ring) e f`; `n:num`]
         ABC_WITT_LOW_POW) THEN
  ASM_SMT_TAC[ABC_VANISHING_TARGET_SLOT_POLY; ABC_COUNT_POW_X_SLOT]);;

let ABC_VANISHING_TARGET_GOOD_POW = prove
 (`!p s (r:A ring) eps D (iota:I->bool) c f n.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        (!i a b. i IN iota /\ a < 2 /\ b < 2
                 ==> c i a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_vanishing_target_good p s r eps D iota c f
        ==> abc_vanishing_target_good p s r eps (&n * D) iota c
              (poly_pow r f n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_vanishing_target_good] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_DEG_POW; ABC_VANISHING_TARGET_SLOT_POLY];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
                 `(c:I->num->num->num->A) i`] ABC_COUNT_PULL_HOMOMORPHISM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; POLY_RING_CLAUSES;
    ABC_VANISHING_DIR_GOOD_POW; ABC_COUNT_PULL_SLOT]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: carriers, and the core after the zero estimate.          *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_TARGET_AFFINE_WP = prove
 (`!p s (r:A ring) f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_vanishing_affine p s r f IN ring_carrier(abc_witt_wp r s)`,
  MATCH_ACCEPT_TAC ABC_VANISHING_AFFINE_WP);;

let ABC_VANISHING_TARGET_SLOT_WP = prove
 (`!(r:A ring) s f.
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> f IN ring_carrier(abc_witt_wp r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_wp] THEN
  MATCH_MP_TAC POLY_RING_MONO THEN
  EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[abc_count_slot; SUBSET;
    IN_ELIM_THM] THEN MESON_TAC[]);;

let ABC_VANISHING_TARGET_CORE = prove
 (`!p s T0 eps (iota:I->bool) (k:K ring) (c:I->num->num->num->K) f x y v m.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ field k /\ ring_char k = p /\
        &2 * &s <= eps * &T0 /\
        (!i a b. i IN iota /\ a < 2 /\ b < 2
                 ==> c i a b IN ring_carrier(abc_witt_w p s k)) /\
        (!i. i IN iota
             ==> ?d. (!a b. a < 2 /\ b < 2
                            ==> d a b IN ring_carrier(abc_witt_w p s k)) /\
                     rmatrix_mul (abc_witt_w p s k) {j | j < 2} {j | j < 2}
                                 {j | j < 2} (c i) d =
                     rmatrix_1 (abc_witt_w p s k) {j | j < 2}) /\
        f IN ring_carrier(poly_ring k (abc_count_slot s)) /\
        abc_witt_deg k (abc_witt_wt p) (&T0 * &p pow (s - 1)) f /\
        (!i. i IN iota
             ==> abc_vanishing_with_loss p s k eps (&T0 * &p pow (s - 1)) (&0)
                   (abc_count_pull p s k (c i) f)) /\
        x IN ring_carrier(abc_witt_w p s k) /\
        y IN ring_carrier(abc_witt_w p s k) /\
        v IN ring_carrier(abc_witt_w p s k) /\
        ring_mul (abc_witt_w p s k) v y = ring_1 (abc_witt_w p s k) /\
        ~(abc_witt_shift p s k (\i:1. ring_mul (abc_witt_w p s k) v x)
            (abc_vanishing_affine p s k f) m = ring_0 k) /\
        abc_witt_weight (abc_witt_wt p) m < &p pow (s - 1)
        ==> !Tn. T0 divides Tn
                 ==> ?g. g IN ring_carrier(poly_ring k (abc_count_slot s)) /\
                         abc_vanishing_target_good p s k eps
                           (&Tn * &p pow (s - 1)) iota c g /\
                         ~(abc_witt_waeval (k,k) I (abc_count_vec2 x y) g =
                           ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:1#num->num))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`;
      `\i:1. ring_add (abc_witt_w p s (poly_ring k (:1#num)))
               (poly_const k o ring_mul (abc_witt_w p s k) v x)
               (abc_witt_wx (k:K ring) s i)`;
      `abc_vanishing_affine p s (k:K ring) f`]
      ABC_VANISHING_STABILITY_WAEVAL_POLY) THEN
    REWRITE_TAC[ring_polynomial; ring_powerseries] THEN
    UNDISCH_TAC
     `~(abc_witt_shift p s k (\i:1. ring_mul (abc_witt_w p s k) v x)
          (abc_vanishing_affine p s k f) m = ring_0 (k:K ring))` THEN
    REWRITE_TAC[abc_witt_shift] THEN SMT_TAC[INFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_vanishing_scaled_diff p s k v m f IN
    ring_carrier(poly_ring (k:K ring) (abc_count_slot s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_vanishing_scaled_diff; ABC_VANISHING_EXTRACT_SLOT;
      ABC_COUNT_PULL_CONST_W; abc_count_vec2; RING_0;
      ABC_WITT_WX_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_deg k (abc_witt_wt p) (&T0 * &p pow (s - 1))
      (abc_vanishing_scaled_diff p s (k:K ring) v m f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_vanishing_scaled_diff; ABC_VANISHING_DEG_EXTRACT;
      ABC_VANISHING_TARGET_SLOT_WP; ABC_COUNT_PULL_CONST_W;
      abc_count_vec2; RING_0; ABC_WITT_WX_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= abc_witt_weight (abc_witt_wt p) (m:1#num->num)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_WEIGHT_NONNEG; abc_witt_wt; REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_vanishing_target_good p s k eps (&T0 * &p pow (s - 1))
      (iota:I->bool) (c:I->num->num->num->K)
      (abc_vanishing_scaled_diff p s (k:K ring) v m f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[abc_vanishing_target_good] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_VANISHING_END_LOSS THEN
    EXISTS_TAC `abc_witt_weight (abc_witt_wt p) (m:1#num->num)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_VANISHING_LOSS_PULL_SCALED_DIFF];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(eps * &T0) * abc_witt_weight (abc_witt_wt p)
      (m:1#num->num)` THEN
    ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL];
    ALL_TAC] THEN
  X_GEN_TAC `Tn:num` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  EXISTS_TAC
   `poly_pow k (abc_vanishing_scaled_diff p s (k:K ring) v m f) q` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM(ISPECL [`k:K ring`;
      `abc_count_slot s`] (el 7 (CONJUNCTS POLY_RING_CLAUSES))); RING_POW];
    SUBGOAL_THEN `&(T0 * q) * &p pow (s - 1) =
                  &q * &T0 * &p pow (s - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ABC_VANISHING_TARGET_GOOD_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `k:K ring`; `I:K->K`;
                 `abc_count_vec2 (x:num->K) y`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_RING_HOMOMORPHISM_WAEVAL)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_I; abc_count_vec2] THEN
    ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`abc_vanishing_scaled_diff p s (k:K ring) v m f`; `q:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_POW_ALT; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; ABC_WITT_WAEVAL_IN_CARRIER;
    ABC_VANISHING_WAEVAL_SCALED_DIFF]);;

(* ------------------------------------------------------------------------- *)
(* The target lemma from the auxiliary polynomial and the zero estimate.     *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_TARGET_OF_AUX_BAD = prove
 (`!s T0 eps (iota:I->bool).
   ~(s = 0) /\ FINITE iota /\
   &12 + &8 * &(CARD iota) <= eps * log(&s) /\ 2 <= s /\
   s EXP 6 <= T0 /\ &0 < eps /\ eps <= &1 / &100 /\
   &2 * &s <= eps * &T0
   ==> ?P0. !p. P0 <= p
       ==> !(k:K ring) (c:I->num->num->num->K).
            prime p /\ perfect_field k /\ ring_char k = p /\
            (!i a b. i IN iota /\ a < 2 /\ b < 2
                     ==> c i a b IN ring_carrier(abc_witt_w p s k)) /\
            (!i. i IN iota
                 ==> ?d. (!a b. a < 2 /\ b < 2
                                ==> d a b IN ring_carrier(abc_witt_w p s k)) /\
                         rmatrix_mul (abc_witt_w p s k) {j | j < 2} {j | j < 2}
                                     {j | j < 2} (c i) d =
                         rmatrix_1 (abc_witt_w p s k) {j | j < 2})
            ==> ?S. FINITE S /\ S SUBSET ring_carrier k /\
                    CARD S <= abc_vanishing_z_bad s T0 /\
                    !x y. x IN ring_carrier(abc_witt_w p s k) /\
                          y IN ring_carrier(abc_witt_w p s k) /\
                          ~(y 0 = ring_0 k) /\
                          ~(ring_div k (x 0) (y 0) IN S)
                          ==> !Tn. T0 divides Tn
                              ==> ?f. f IN ring_carrier
                                        (poly_ring k (abc_count_slot s)) /\
                                      abc_vanishing_target_good p s k eps
                                        (&Tn * &p pow (s - 1)) iota c f /\
                                      ~(abc_witt_waeval (k,k) I
                                          (abc_count_vec2 x y) f =
                                        ring_0 k)`,
  LABEL_TAC "aux" ABC_COUNT_AUX_BOUND THEN
  LABEL_TAC "bad" ABC_ZERO_BAD_BOUND THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REMOVE_THEN "bad" (MP_TAC o SPECL [`s:num`; `T0:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:num` (LABEL_TAC "bad")) THEN
  EXISTS_TAC `P1 + 3` THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERFECT_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REMOVE_THEN "aux" (MP_TAC o SPECL
   [`p:num`; `s:num`; `T0:num`; `k:K ring`; `iota:I->bool`; `eps:real`;
    `&T0 * &p pow (s - 1)`; `c:I->num->num->num->K`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:(num#num->num)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`; `f0:(num#num->num)->K`]
    ABC_VANISHING_EXISTS_SLICE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:1#num->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `abc_vanishing_slice p s k n f0 IN
    ring_carrier(poly_ring (k:K ring) (abc_count_slot s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_vanishing_slice; ABC_VANISHING_EXTRACT_SLOT;
      ABC_WITT_WX_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_deg k (abc_witt_wt p) (&T0 * &p pow (s - 1))
      (abc_vanishing_slice p s (k:K ring) n f0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_vanishing_slice; ABC_VANISHING_DEG_EXTRACT;
      ABC_VANISHING_TARGET_SLOT_WP; ABC_WITT_HOMOG_DEG;
      ABC_WITT_WX_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN iota
        ==> abc_vanishing_with_loss p s k eps (&T0 * &p pow (s - 1)) (&0)
              (abc_count_pull p s k ((c:I->num->num->num->K) i)
                 (abc_vanishing_slice p s (k:K ring) n f0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_VANISHING_PULL_SLICE; ABC_VANISHING_LOSS_SLICE;
     ABC_COUNT_PULL_SLOT; ABC_VANISHING_START_LOSS];
    ALL_TAC] THEN
  REMOVE_THEN "bad" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:K ring`;
    `abc_vanishing_affine p s k
       (abc_vanishing_slice p s (k:K ring) n f0)`]) THEN
  ASM_SIMP_TAC[ABC_VANISHING_TARGET_AFFINE_WP; ABC_VANISHING_DEG_AFFINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:K->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `S:K->bool` THEN ASM_REWRITE_TAC[abc_vanishing_z_bad] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?v. v IN ring_carrier(abc_witt_w p s k) /\
        ring_mul (abc_witt_w p s k) v y = ring_1 (abc_witt_w p s (k:K ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_IS_UNIT_IFF; FIELD_UNIT; ABC_WITT_W_SLOT_IN_CARRIER;
     ring_unit; RING_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `k:K ring`] ABC_WITT_W_BASE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (abc_witt_w p s (k:K ring)) v x 0 =
    ring_div k ((x:num->K) 0) (y 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_inv k ((y:num->K) 0) = (v:num->K) 0` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_LINV_UNIQUE THEN
      ASM_SIMP_TAC[ABC_WITT_W_SLOT_IN_CARRIER] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`v:num->K`; `y:num->K`] o
        MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[ABC_WITT_W_SLOT_ONE];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_MUL_SYM; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(abc_witt_low k (abc_witt_wt p) (&p pow (s - 1))
       (abc_witt_shift p s k
          (\i:1. ring_mul (abc_witt_w p s (k:K ring)) v x)
          (abc_vanishing_affine p s k (abc_vanishing_slice p s k n f0))))`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_low; abc_witt_on_supp; NOT_FORALL_THM; NOT_IMP;
              REAL_NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:1#num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ABC_VANISHING_TARGET_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`abc_vanishing_slice p s (k:K ring) n f0`; `v:num->K`; `m:1#num->num`] THEN
  ASM_REWRITE_TAC[]);;
