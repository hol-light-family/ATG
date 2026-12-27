(* ========================================================================= *)
(* Nilpotence on a Witt jet: a polynomial vanishing at the point has a power *)
(* with zero jet. With it the finite geometric series in a ring (1 - h^n is  *)
(* a multiple of 1 - h) and the operations of the full polynomial ring as    *)
(* poly_sub, poly_mul and poly_1.                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_jet_basic.ml and ABC/abc_witt_bounds.ml; the  *)
(*   polynomial is in abc_witt_wp r s.                                       *)
(* - The representative and the inverse are found in the slot variables of   *)
(*   any set vs of variables in which the polynomial lies                    *)
(*   (ABC_RATIONAL_SPLIT_JET_REP_SUB, _JET_INVERSE_SUB, by the translation   *)
(*   lemma ABC_RATIONAL_SPLIT_SHIFT_SUB of ABC/abc_witt_eval.ml).            *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ABC/abc_witt_jet_basic.ml";;
needs "ABC/abc_witt_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_SPLIT_SUB_WP = prove
 (`!(r:A ring) (vs:V->bool) s f.
        f IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})
        ==> f IN ring_carrier(abc_witt_wp r s)`,
  ASM_SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET]);;

let ABC_RATIONAL_SPLIT_JET_REP_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) (z:V->num->A) d f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})
        ==> ?g. g IN ring_carrier(poly_ring r
                       {v:V#num | FST v IN vs /\ SND v < s}) /\
                abc_witt_deg r (abc_witt_wt p) d g /\
                abc_witt_jet p s r z d g f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = abc_witt_keep r (\m. abc_witt_weight (abc_witt_wt p) m <= d)
                    (abc_witt_shift p s r (z:V->num->A) f)` THEN
  EXISTS_TAC `abc_witt_shift p s r
                (\i. ring_neg (abc_witt_w p s r) ((z:V->num->A) i)) K` THEN
  SUBGOAL_THEN
   `K IN ring_carrier(poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_KEEP_POLYNOMIAL; ABC_RATIONAL_SPLIT_SHIFT_SUB];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_SPLIT_SHIFT_SUB THEN ASM_SIMP_TAC[RING_NEG];
    ASM_SMT_TAC[ABC_WITT_DEG_SHIFT; abc_witt_deg; ABC_WITT_ON_SUPP_KEEP; RING_NEG;
      ABC_RATIONAL_SPLIT_SUB_WP];
    ASM_SIMP_TAC[ABC_WITT_JET_IFF_COEFF; ABC_WITT_SHIFT_WP;
                 ABC_WITT_SHIFT_SHIFT_NEG; RING_NEG; ABC_RATIONAL_SPLIT_SUB_WP] THEN
    EXPAND_TAC "K" THEN SIMP_TAC[ABC_WITT_COEFF_KEEP]]);;

let ABC_WITT_JET_POW_ZERO = prove
 (`!p s (r:A ring) (z:V->num->A) d f n.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_waeval (r,r) I z f = ring_0 r /\ d < &n
        ==> abc_witt_jet p s r z d (poly_pow r f n) (poly_0 r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_jet] THEN
  SUBGOAL_THEN `poly_sub r (poly_pow r f n) (poly_0 r) =
                poly_pow r (f:(V#num->num)->A) n` SUBST1_TAC THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN ASM_SIMP_TAC[RING_SUB_RZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_witt_shift p s r z (poly_pow r f n) =
                poly_pow r (abc_witt_shift p s r (z:V->num->A) f) n`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_SHIFT; ABC_WITT_WP_OPS; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial r (abc_witt_shift p s r (z:V->num->A) f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_WP_RING_POLYNOMIAL; ABC_WITT_SHIFT_WP];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_LOW_HIGH THEN EXISTS_TAC `&n` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&n = &n * &1` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_LOW_POW THEN ASM_REWRITE_TAC[abc_witt_low; abc_witt_on_supp] THEN
  X_GEN_TAC `m:V#num->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(m = (monomial_1:V#num->num))` MP_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_CONSTANT_COEFF_SHIFT];
    ALL_TAC] THEN
  REWRITE_TAC[monomial_1; FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:V#num`) THEN
  TRANS_TAC REAL_LE_TRANS `&((m:V#num->num) v) * abc_witt_wt p v` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SMT_TAC[ABC_WITT_ONE_LE_WT];
    ASM_SMT_TAC[ABC_WITT_NSMUL_LE_WEIGHT; ABC_WITT_WT_NONNEG; ring_polynomial; ring_powerseries;
      INFINITE]]);;
let ABC_WITT_GEOM_STEP = prove
 (`!(R:A ring) h P Q.
        h IN ring_carrier R /\ P IN ring_carrier R /\ Q IN ring_carrier R /\
        ring_sub R (ring_1 R) P = ring_mul R (ring_sub R (ring_1 R) h) Q
        ==> ring_sub R (ring_1 R) (ring_mul R h P) =
            ring_mul R (ring_sub R (ring_1 R) h)
                       (ring_add R (ring_1 R) (ring_mul R h Q))`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `ring_add R (ring_sub R (ring_1 R) h) (ring_mul R h
    (ring_sub R (ring_1 R) P)):A` THEN
  CONJ_TAC THENL
   [RING_TAC;
    ASM_REWRITE_TAC[] THEN
    RING_TAC]);;

let ABC_WITT_GEOM = prove
 (`!(R:A ring) h n.
        h IN ring_carrier R
        ==> ?Q. Q IN ring_carrier R /\
                ring_sub R (ring_1 R) (ring_pow R h n) =
                ring_mul R (ring_sub R (ring_1 R) h) Q`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [EXISTS_TAC `ring_0 R:A` THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_REFL; RING_1; RING_MUL_RZERO; RING_SUB];
    FIRST_X_ASSUM(X_CHOOSE_THEN `Q:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_add R (ring_1 R) (ring_mul R h Q):A` THEN
    ASM_SMT_TAC[RING_ADD; RING_1; RING_MUL; ABC_WITT_GEOM_STEP; RING_POW]]);;

let ABC_WITT_FULL_OPS = prove
 (`!(r:A ring).
        poly_sub r = ring_sub(poly_ring r (:V)) /\
        poly_mul r = ring_mul(poly_ring r (:V)) /\
        poly_1 r = ring_1(poly_ring r (:V))`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_RATIONAL_SPLIT_JET_INVERSE_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) (z:V->num->A) d f.
        prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        ring_unit r (abc_witt_waeval (r,r) I z f)
        ==> ?g. g IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
                abc_witt_deg r (abc_witt_wt p) d g /\
                abc_witt_jet p s r z d (poly_mul r f g) (poly_1 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:(V#num->num)->A) IN ring_carrier(abc_witt_wp r s)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_SUB_WP];
    ALL_TAC] THEN
  ABBREV_TAC `u = abc_witt_waeval (r,r) I (z:V->num->A) f` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring r (:V#num),r)
                  (abc_witt_waeval (r,r) I (z:V->num->A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_I; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ABC_WITT_WAEVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(poly_const r (ring_inv r u):(V#num->num)->A) IN
                ring_carrier(abc_witt_wp r s:((V#num->num)->A)ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_WITT_WP_CONST THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `h = poly_sub r (poly_1 r)
                    (poly_mul r (poly_const r (ring_inv r u))
                                (f:(V#num->num)->A))` THEN
  SUBGOAL_THEN `h IN ring_carrier(abc_witt_wp r s:((V#num->num)->A)ring)` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[ABC_WITT_WP_OPS] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_witt_waeval (r,r) I (z:V->num->A) h = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    SUBGOAL_THEN `(f:(V#num->num)->A) IN ring_carrier(poly_ring r (:V#num))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `f IN ring_carrier(abc_witt_wp r s:((V#num->num)->A)ring)` THEN
      SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[ABC_WITT_FULL_OPS] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_1; RING_MUL;
      POLY_CONST; RING_INV; ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_I; I_THM; RING_MUL_LINV;
      RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `h IN ring_carrier(poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s})`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    SUBGOAL_THEN
     `poly_sub (r:A ring) = ring_sub (poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
      poly_mul (r:A ring) = ring_mul (poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
      poly_1 (r:A ring) = ring_1 (poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUB; RING_1; RING_MUL; POLY_CONST; RING_INV];
    ALL_TAC] THEN
  X_CHOOSE_TAC `n:num` (SPEC `d:real` REAL_ARCH_LT) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s}`;
                 `h:(V#num->num)->A`; `n:num`] ABC_WITT_GEOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(V#num->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o REWRITE_RULE[SPEC_ALL ABC_WITT_WP_OPS] o
     REWRITE_RULE[POLY_RING_CLAUSES]))) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `vs:V->bool`; `z:V->num->A`; `d:real`;
                 `poly_mul r (poly_const r (ring_inv r u)) (Q:(V#num->num)->A)`]
    ABC_RATIONAL_SPLIT_JET_REP_SUB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `poly_mul (r:A ring) = ring_mul (poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[POLY_CONST; RING_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(V#num->num)->A` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ABC_WITT_JET_TRANS THEN
  EXISTS_TAC `poly_mul r f (poly_mul r (poly_const r (ring_inv r u))
                                     (Q:(V#num->num)->A))` THEN
  ASM_SIMP_TAC[ABC_WITT_WP_CLOSED; ABC_WITT_JET_MUL_LEFT; ABC_RATIONAL_SPLIT_SUB_WP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul r f (poly_mul r (poly_const r (ring_inv r u)) Q) =
    poly_sub r (poly_1 r) (poly_pow r h n):(V#num->num)->A`
  SUBST1_TAC THENL
   [REWRITE_TAC[ABC_WITT_WP_OPS] THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[ABC_WITT_WP_OPS] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r f (ring_mul r c q) =
      ring_mul r (ring_sub r (ring_1 r) (ring_sub r (ring_1 r) (ring_mul r c f)))
                 q:A`) THEN
    ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_SUB_WP];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_WP_OPS; RING_SUB_RZERO; RING_1; ABC_WITT_JET_SUB; RING_0; RING_POW;
    ABC_WITT_JET_REFL; ABC_WITT_JET_POW_ZERO]);;
