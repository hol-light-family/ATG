(* ========================================================================= *)
(* The interpolation bound. Over a field with a nonarchimedean absolute      *)
(* value v, if a combination of distinct monomials of the same degree d is   *)
(* bounded by exp b on all tuples of units of absolute value 1 taken from a  *)
(* subring S of the valuation ring that contains an element of absolute      *)
(* value exp(-a), a > 0, then each coefficient is bounded by                 *)
(* exp (b + 2 a d) (BEAL_DEG_INTERPOLATE). The proof builds well spread      *)
(* finite sets of nodes in S (beal_deg_spread, BEAL_DEG_TIGHTEN,             *)
(* BEAL_DEG_TREE) and extracts a coefficient by Lagrange weights             *)
(* (BEAL_DEG_EXTRACT1).                                                      *)
(*                                                                           *)
(*   beal_deg_spread k v q s           s is well spread: for every x in s    *)
(*                                     the product of v (x - y) over the     *)
(*                                     other y in s is at least q            *)
(* Theorems: BEAL_DEG_SPREAD_UNION, BEAL_DEG_TIGHTEN, BEAL_DEG_NORM_ONE,     *)
(* BEAL_DEG_TREE, BEAL_DEG_EXTRACT1, BEAL_DEG_INTERPOLATE.                   *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_singular_values.ml).                   *)
(* - The field with its absolute value is k:A ring with field k and          *)
(*   v:A->real with absolute_value k v; nonarchimedean is                    *)
(*   nonarchimedean_absolute_value k v (it contains absolute_value k v).     *)
(* - The subring is a set S:A->bool with S subring_of k.                     *)
(* - A set of nodes is a set s:A->bool; FINITE s and the typing              *)
(*   s SUBSET ring_carrier k are hypotheses of the statements and are not    *)
(*   part of beal_deg_spread; the sets bound by the existential statements   *)
(*   carry FINITE and membership of S. The number of nodes is                *)
(*   CARD s = d + 1.                                                         *)
(* - The uniformizer is w.                                                   *)
(* - BEAL_DEG_EXTRACT1: the weights are wt:A->A with wt x in the carrier for *)
(*   x IN s; the sum over the nodes is ring_sum k s.                         *)
(* - BEAL_DEG_INTERPOLATE: the index sets of the variables and of the        *)
(*   monomials are finite sets u:I->bool and ms:M->bool of ANY types         *)
(*   (Beal/beal_degree_span.ml takes the product u CROSS {j | j < n} and the *)
(*   set beal_deg_keys n u d of codes); the exponents are nu:M->I->num; that *)
(*   the monomials are distinct is injectivity on ms of the restriction of   *)
(*   nu to u; the degree is nsum u (nu m); the tuples are x:I->A,            *)
(*   constrained on u only; the sums and products are ring_sum k ms and      *)
(*   ring_product k u.                                                       *)
(* - The typing is explicit: s, t SUBSET ring_carrier k in                   *)
(*   BEAL_DEG_SPREAD_UNION, x IN ring_carrier k in BEAL_DEG_NORM_ONE,        *)
(*   c m IN ring_carrier k in BEAL_DEG_INTERPOLATE, wt x IN ring_carrier k   *)
(*   in the conclusion of BEAL_DEG_EXTRACT1.                                 *)
(* Inputs: Beal/beal_degree_singular_values.ml (BEAL_DEG_AV_SUM_LE, for      *)
(* ring_sum over any finite set; that file needs Library/rmatrix_smith.ml);  *)
(* Beal/beal_degree_support_lagrange.ml (BEAL_DEG_LAGRANGE_POW_SUM,          *)
(* the Lagrange identity for the powers x^m, m <= d, on d + 1 nodes, which   *)
(* BEAL_DEG_EXTRACT1 uses); ANT/dedekind_absolute.ml (absolute values)       *)
(* through the prelude.                                                      *)
(* Proofs. BEAL_DEG_TIGHTEN by the image of the nodes under x |-> z + w x;   *)
(* BEAL_DEG_TREE by num_WF and two uses of BEAL_DEG_TIGHTEN;                 *)
(* BEAL_DEG_INTERPOLATE by the test identity over cartesian_product u s      *)
(* (RING_SUM_PRODUCT_CARTESIAN_PRODUCT of Library/ring_det.ml),              *)
(* RING_SUM_SWAP, RING_SUM_DELTA and BEAL_DEG_AV_SUM_LE.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_singular_values.ml";;
needs "Beal/beal_degree_support_lagrange.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Well spread sets of nodes.                                                *)
(* ------------------------------------------------------------------------- *)

let beal_deg_spread = new_definition
 `beal_deg_spread (k:A ring) (v:A->real) (q:real) (s:A->bool) <=>
    !x. x IN s ==> q <= product (s DELETE x) (\y. v (ring_sub k x y))`;;

let BEAL_DEG_SPREAD_UNION = prove
 (`!(k:A ring) v q s t.
        field k /\ absolute_value k v /\ FINITE s /\ FINITE t /\
        s SUBSET ring_carrier k /\ t SUBSET ring_carrier k /\
        beal_deg_spread k v q s /\ beal_deg_spread k v q t /\
        DISJOINT s t /\
        (!x y. x IN s /\ y IN t ==> v (ring_sub k x y) = &1)
        ==> beal_deg_spread k v q (s UNION t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_deg_spread] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. (s UNION t) DELETE (x:A) = (s DELETE x) UNION (t DELETE x) /\
        DISJOINT (s DELETE x) (t DELETE x)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[PRODUCT_UNION; FINITE_DELETE; PRODUCT_EQ_1;
    ABSOLUTE_VALUE_SUB]);;

let BEAL_DEG_TIGHTEN = prove
 (`!(k:A ring) v S w d z m.
        field k /\ absolute_value k v /\ S subring_of k /\
        (!x. x IN S ==> v x <= &1) /\
        w IN S /\ &0 < v w /\ v w < &1 /\
        (?s. FINITE s /\ CARD s = d + 1 /\ (!x. x IN s ==> x IN S) /\
             beal_deg_spread k v (v w pow d) s) /\
        z IN S /\ d + d <= m
        ==> ?t. FINITE t /\ CARD t = d + 1 /\ (!x. x IN t ==> x IN S) /\
                beal_deg_spread k v (v w pow m) t /\
                (!x. x IN t ==> v (ring_sub k x z) < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN
   `(w:A) IN ring_carrier k /\ z IN ring_carrier k /\
    (!x. x IN s ==> x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = \x:A. ring_add k z (ring_mul k w x)` THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
            ==> ring_sub k (e x) (e y) = ring_mul k w (ring_sub k x y) /\
                ring_sub k (e x) z = ring_mul k w x`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REPEAT STRIP_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN s /\ y IN s /\ (e:A->A) x = e y ==> x = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN;
     RING_ADD_LCANCEL; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (e:A->A) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    EXPAND_TAC "e" THEN ASM_SIMP_TAC[];
    REWRITE_TAC[beal_deg_spread; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `IMAGE (e:A->A) s DELETE e x = IMAGE e (s DELETE x)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `product (s DELETE x) (\x':A. (v:A->real) (ring_sub k (e x) (e x'))) =
      product (s DELETE x) (\x'. v w * v (ring_sub k x x'))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[PRODUCT_EQ; ABSOLUTE_VALUE_MUL; RING_SUB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST; FINITE_DELETE; CARD_DELETE;
                 ADD_SUB] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_POW_MONO_INV; REAL_POW_ADD;
      REAL_LE_LMUL; REAL_POW_LE; beal_deg_spread];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `w:A`; `x:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    TRANS_TAC REAL_LET_TRANS `(v:A->real) w * &1` THEN
    ASM_SMT_TAC[REAL_LE_LMUL]]);;

let BEAL_DEG_NORM_ONE = prove
 (`!(k:A ring) v x.
        field k /\ nonarchimedean_absolute_value k v /\
        x IN ring_carrier k /\ v (ring_sub k x (ring_1 k)) < &1
        ==> v x = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN `(v:A->real) (ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; field]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `ring_1 k:A`; `ring_sub k x (ring_1 k):A`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_1; RING_SUB] THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) (ring_sub k x (ring_1 k)) = x:A`
  SUBST1_TAC THENL
   [RING_TAC; REWRITE_TAC[]]);;

let BEAL_DEG_TREE = prove
 (`!(k:A ring) v S w d.
        field k /\ nonarchimedean_absolute_value k v /\ S subring_of k /\
        (!x. x IN S ==> v x <= &1) /\
        w IN S /\ &0 < v w /\ v w < &1
        ==> ?s. FINITE s /\ CARD s = d + 1 /\ (!x. x IN s ==> x IN S) /\
                beal_deg_spread k v (v w pow d) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SPEC_TAC(`d:num`,`d:num`) THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `d = 0` THENL
   [EXISTS_TAC `{ring_0 k:A}` THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING; ADD_CLAUSES; IN_SING;
      beal_deg_spread; FORALL_UNWIND_THM2; SET_RULE `{a:A} DELETE a = {}`;
      PRODUCT_CLAUSES; real_pow; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `S:A->bool`; `w:A`; `d DIV 2`; `ring_1 k:A`;
    `d:num`] BEAL_DEG_TIGHTEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `S:A->bool`; `w:A`; `(d - 1) DIV 2`;
    `ring_0 k:A`; `d:num`] BEAL_DEG_TIGHTEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `DISJOINT (s1:A->bool) s0` ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[BEAL_DEG_NORM_ONE; RING_SUB_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `(s1:A->bool) UNION s0` THEN
  ASM_SMT_TAC[FINITE_UNION; CARD_UNION; DISJOINT;
    BEAL_DEG_SPREAD_UNION; NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_STRICT;
      BEAL_DEG_NORM_ONE; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Extraction of one coefficient, and the interpolation bound.               *)
(* ------------------------------------------------------------------------- *)

let BEAL_DEG_EXTRACT1 = prove
 (`!(k:A ring) v S a d.
        field k /\ nonarchimedean_absolute_value k v /\ S subring_of k /\
        (!x. x IN S ==> v x <= &1) /\
        &0 < a /\ (?w. w IN S /\ v w = exp(--a))
        ==> ?s wt.
                FINITE s /\
                (!x. x IN s ==> x IN S /\ v x = &1) /\
                (!x. x IN s
                     ==> wt x IN ring_carrier k /\
                         v (wt x) <= exp(&2 * a * &d)) /\
                (!m. m <= d
                     ==> ring_sum k s
                           (\x. ring_mul k (ring_pow k x m) (wt x)) =
                         if m = d then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  SUBGOAL_THEN `&0 < (v:A->real) w /\ v w < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_0; REAL_EXP_MONO_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `S:A->bool`; `w:A`; `d:num`; `ring_1 k:A`;
    `d + d:num`] BEAL_DEG_TIGHTEN) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_TREE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `t:A->bool` THEN
  EXISTS_TAC
   `\x:A. ring_inv k (ring_product k (t DELETE x) (\y. ring_sub k x y))` THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_NORM_ONE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_INV; RING_PRODUCT; ABSOLUTE_VALUE_INV] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `\y:A. ring_sub k (x:A) y`;
      `(t:A->bool) DELETE x`] ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ASM_SMT_TAC[FINITE_DELETE; RING_SUB; REAL_LE_INV2; REAL_POW_LT;
      beal_deg_spread; REAL_EXP_N; REAL_EXP_NEG;
      REAL_OF_NUM_ADD; field];
    ASM_SIMP_TAC[BEAL_DEG_LAGRANGE_POW_SUM]]);;

(* The interpolation bound, for a sum of monomials homogeneous of degree d   *)
let BEAL_DEG_INTERPOLATE = prove
 (`!(k:A ring) v S a (u:I->bool) (ms:M->bool) nu d c b m.
        field k /\ nonarchimedean_absolute_value k v /\ S subring_of k /\
        (!x. x IN S ==> v x <= &1) /\
        &0 < a /\ (?w. w IN S /\ v w = exp(--a)) /\
        FINITE u /\ FINITE ms /\
        (!m m'. m IN ms /\ m' IN ms /\ (!i. i IN u ==> nu m i = nu m' i)
                ==> m = m') /\
        (!m. m IN ms ==> nsum u (nu m) = d) /\
        (!m. m IN ms ==> c m IN ring_carrier k) /\
        (!x. (!i. i IN u ==> x i IN S /\ v (x i) = &1)
             ==> v (ring_sum k ms
                      (\m. ring_mul k (c m)
                             (ring_product k u
                                (\i. ring_pow k (x i) (nu m i))))) <=
                 exp b) /\
        m IN ms
        ==> v (c m) <= exp(b + &2 * a * &d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `(S:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  MP_TAC(GEN `i:I` (ISPECL
   [`k:A ring`; `v:A->real`; `S:A->bool`; `a:real`; `(nu:M->I->num) m i`]
   BEAL_DEG_EXTRACT1)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?w:A. w IN S /\ v w = exp(--a)`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:I->A->bool`
   (X_CHOOSE_THEN `wt:I->A->A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `P = cartesian_product (u:I->bool) (s:I->A->bool)` THEN
  SUBGOAL_THEN `FINITE (P:(I->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[FINITE_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:I->A) i. x IN P /\ i IN u
                 ==> x i IN ring_carrier k /\ x i IN S /\ v (x i) = &1 /\
                     wt i (x i) IN ring_carrier k /\
                     v (wt i (x i)) <= exp(&2 * a * &((nu:M->I->num) m i))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l:M. l IN ms
          ==> ring_sum k P
                (\x:I->A. ring_mul k
                    (ring_product k u (\i. ring_pow k (x i) (nu l i)))
                    (ring_product k u (\i. wt i (x i)))) =
              if l = m then ring_1 k else ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:M` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k P
        (\x:I->A. ring_product k u
            (\i. (\i y. ring_mul k (ring_pow k y ((nu:M->I->num) l i))
                                   (wt i y)) i (x i)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_PRODUCT_MUL; RING_POW];
      ALL_TAC] THEN
    EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_CARTESIAN_PRODUCT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?i:I. i IN u /\ (nu:M->I->num) l i < nu m i`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; NOT_LT]) THEN
      SUBGOAL_THEN `!i:I. i IN u ==> (nu:M->I->num) l i = nu m i`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
        MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`(nu:M->I->num) m`; `(nu:M->I->num) l`; `u:I->bool`]
          NSUM_LT) THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    EXISTS_TAC `i:I` THEN ASM_SIMP_TAC[LT_IMP_LE; LT_IMP_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k P
      (\x:I->A. ring_mul k
          (ring_sum k ms
             (\l:M. ring_mul k (c l)
                      (ring_product k u (\i. ring_pow k (x i) (nu l i)))))
          (ring_product k u (\i. wt i (x i)))) = c m`
   (SUBST1_TAC o SYM)
  THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k P
        (\x:I->A. ring_sum k ms
           (\l:M. ring_mul k (c l)
                    (ring_mul k
                       (ring_product k u (\i. ring_pow k (x i) (nu l i)))
                       (ring_product k u (\i. wt i (x i))))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_PRODUCT; RING_MUL;
       RING_MUL_ASSOC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL; RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k ms (\l:M. if l = m then (c:M->A) m else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:M` THEN
     ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_PRODUCT; RING_MUL_RID;
       RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  MATCH_MP_TAC BEAL_DEG_AV_SUM_LE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_MUL; RING_SUM; RING_PRODUCT];
    SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:I->A` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL o lhand o snd) THEN
  ASM_REWRITE_TAC[RING_SUM; RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_SUM];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_PRODUCT];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_RING_PRODUCT o
    lhand o snd) THEN
  ASM_SMT_TAC[PRODUCT_LE; ABSOLUTE_VALUE_POS; REAL_EXP_SUM;
    SUM_LMUL; REAL_OF_NUM_SUM]);;

type_invention_error := false;;
