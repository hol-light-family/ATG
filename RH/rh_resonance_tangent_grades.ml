(* ========================================================================= *)
(* Graded congruence. rh_resonance_tangent_deep p has n x f says that all    *)
(* lanes of the formal vector x have depth f (in units of c);                *)
(* rh_resonance_tangent_high p has n x S is depth at least B^4 on S;         *)
(* rh_resonance_tangent_tight p l has i n x S is depth at least the affine   *)
(* bound of the tangent l in degree i, plus the precision zeta off S.        *)
(* Congruence rh_resonance_tangent_cong r p l has i n x y (in the graded     *)
(* component modulo negligible vectors) is tracked without quotient rings or *)
(* spectra.                                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A depth model is the data (r, iota, has) with the polymorphic          *)
(*    predicate rh_probes_depth q Es r iota has                              *)
(*    (RH/rh_reflection_probes_depth.ml): r:A ring, the label set            *)
(*    Es:E->bool.                                                            *)
(*  - The formal vectors with n lanes form the ring of vectors               *)
(*    rh_resonance_tangent_vec r n = product_ring (lanes a < n) (\a. r);     *)
(*    its elements are functions num->A (EXTENSIONAL on the lanes). 0,       *)
(*    x + y, x - y, -x, products and finite sums of vectors are the ring     *)
(*    operations of that ring (ring_sum over a FINITE set of any type).      *)
(*  - Pulse parameters p:num#real (rh_resonance_params q p; the scales c, B, *)
(*    zeta are rh_resonance_params_c, _b, _zeta); a tangent l is a triple    *)
(*    l:real#real#real with the affine bound rh_resonance_tangent_aff p l i  *)
(*    (RH/rh_resonance_tangent_locate.ml).                                   *)
(*  - High and tight are deep with the depths rh_resonance_tangent_cap p S   *)
(*    (an indicator: B^4 on S, 0 off S) and                                  *)
(*    rh_resonance_tangent_ask p l i S; rh_resonance_tangent_cong has two    *)
(*    conjuncts: x is tight on (:real^2), and the difference of x and y is   *)
(*    tight on the empty set.                                                *)
(*  - Vectors are in the carrier of the ring of vectors and depth models     *)
(*    satisfy rh_probes_depth (hypotheses of the theorems); the lemmas do    *)
(*    not need the tangent validity of l (rh_resonance_tangent_aff is        *)
(*    additive for every triple, RH_RESONANCE_TANGENT_AFF_ADD), and assume   *)
(*    rh_resonance_params q p where c > 0 or zeta > 0 is used.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_locate.ml";;
needs "RH/rh_reflection_probes_depth.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Apply an implication whose first hypothesis is one of the assumptions.    *)

let RH_RESONANCE_TANGENT_ASM_TAC th =
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th));;

(* ------------------------------------------------------------------------- *)
(* Formal vectors and depth on every lane.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_vec = new_definition
 `rh_resonance_tangent_vec (r:A ring) (n:num) =
    product_ring {a:num | a < n} (\a. r)`;;

let rh_resonance_tangent_deep = new_definition
 `rh_resonance_tangent_deep (p:num#real) (has:A->(real^2->real)->bool)
                            (n:num) (x:num->A) (f:real^2->real) <=>
    !a. a < n ==> has (x a) (\P. rh_resonance_params_c p * f P)`;;

let RH_RESONANCE_TANGENT_VEC_LANE = prove
 (`!(r:A ring) n.
        (!x. x IN ring_carrier (rh_resonance_tangent_vec r n)
             ==> !a. a < n ==> x a IN ring_carrier r) /\
        (!a. a < n ==> ring_0 (rh_resonance_tangent_vec r n) a = ring_0 r) /\
        (!x a. a < n
               ==> ring_neg (rh_resonance_tangent_vec r n) x a =
                   ring_neg r (x a)) /\
        (!x y a. a < n
                 ==> ring_add (rh_resonance_tangent_vec r n) x y a =
                     ring_add r (x a) (y a)) /\
        (!x y a. a < n
                 ==> ring_sub (rh_resonance_tangent_vec r n) x y a =
                     ring_sub r (x a) (y a)) /\
        (!x y a. a < n
                 ==> ring_mul (rh_resonance_tangent_vec r n) x y a =
                     ring_mul r (x a) (y a))`,
  ASM_SIMP_TAC[rh_resonance_tangent_vec; PRODUCT_RING; ring_sub; cartesian_product;
    IN_ELIM_THM; RESTRICTION]);;

let RH_RESONANCE_TANGENT_VEC_SUM_LANE = prove
 (`!(r:A ring) n (s:I->bool) x a.
        FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier (rh_resonance_tangent_vec r n)) /\
        a < n
        ==> ring_sum (rh_resonance_tangent_vec r n) s x a =
            ring_sum r s (\i. x i a)`,
  SIMP_TAC[rh_resonance_tangent_vec; RING_SUM_PRODUCT_RING; RESTRICTION;
    IN_ELIM_THM]);;

let RH_RESONANCE_TANGENT_DEPTH_AXIOMS = prove
 (`!q (Es:E->bool) (r:A ring) iota has.
        rh_probes_depth q Es r iota has
        ==> (!f. has (ring_0 r) f) /\
            (!x. x IN ring_carrier r ==> has x (\P. &0))`,
  REWRITE_TAC[rh_probes_depth] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let RH_RESONANCE_TANGENT_DEEP_ZERO = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n f.
        rh_probes_depth q Es r iota has
        ==> rh_resonance_tangent_deep p has n
              (ring_0 (rh_resonance_tangent_vec r n)) f`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_LANE;
              RH_RESONANCE_TANGENT_DEPTH_AXIOMS]);;

let RH_RESONANCE_TANGENT_DEEP_BOT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> rh_resonance_tangent_deep p has n x (\P. &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_deep; REAL_MUL_RZERO] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEPTH_AXIOMS; RH_RESONANCE_TANGENT_VEC_LANE]);;

let RH_RESONANCE_TANGENT_DEEP_MONO = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x f g.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\ (!P. g P <= f P)
        ==> rh_resonance_tangent_deep p has n x g`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_PROBES_DEPTH_HAS_MONO;
              RH_RESONANCE_TANGENT_VEC_LANE; REAL_LE_LMUL;
                RH_RESONANCE_PARAMS_C_POS]);;

let RH_RESONANCE_TANGENT_DEEP_SUP = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x f g.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\
        rh_resonance_tangent_deep p has n x g
        ==> rh_resonance_tangent_deep p has n x (\P. max (f P) (g P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_tangent_deep] THEN
  STRIP_TAC THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `(x:num->A) a`;
                 `\P:real^2. rh_resonance_params_c p * f P`;
                 `\P:real^2. rh_resonance_params_c p * g P`]
                RH_PROBES_DEPTH_HAS_SUP) THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_VEC_LANE] THEN
  SUBGOAL_THEN `&0 <= rh_resonance_params_c p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_C_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_IS_PL_MUL_MAX]);;

let RH_RESONANCE_TANGENT_DEEP_NEG = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x f.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f
        ==> rh_resonance_tangent_deep p has n
              (ring_neg (rh_resonance_tangent_vec r n) x) f`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_LANE;
              RH_PROBES_DEPTH_HAS_NEG]);;

let RH_RESONANCE_TANGENT_DEEP_ADD = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x y f.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\
        rh_resonance_tangent_deep p has n y f
        ==> rh_resonance_tangent_deep p has n
              (ring_add (rh_resonance_tangent_vec r n) x y) f`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_LANE;
              RH_PROBES_DEPTH_HAS_ADD_SAME]);;

let RH_RESONANCE_TANGENT_DEEP_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x y f.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\
        rh_resonance_tangent_deep p has n y f
        ==> rh_resonance_tangent_deep p has n
              (ring_sub (rh_resonance_tangent_vec r n) x y) f`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_LANE;
              RH_PROBES_DEPTH_HAS_SUB_SAME]);;

let RH_RESONANCE_TANGENT_DEEP_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n (s:I->bool) x f.
        rh_probes_depth q Es r iota has /\ FINITE s /\
        (!i. i IN s
             ==> x i IN ring_carrier (rh_resonance_tangent_vec r n) /\
                 rh_resonance_tangent_deep p has n (x i) f)
        ==> rh_resonance_tangent_deep p has n
              (ring_sum (rh_resonance_tangent_vec r n) s x) f`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_SUM_LANE;
    RH_PROBES_DEPTH_SUM; RH_RESONANCE_TANGENT_VEC_LANE]);;

let RH_RESONANCE_TANGENT_DEEP_CONV = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x y f g e.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\
        rh_resonance_tangent_deep p has n y g /\
        (!P Q. e (P + Q) <= f P + g Q)
        ==> rh_resonance_tangent_deep p has n
              (ring_mul (rh_resonance_tangent_vec r n) x y) e`,
  ASM_SMT_TAC[rh_resonance_tangent_deep; RH_RESONANCE_TANGENT_VEC_LANE;
    RH_PROBES_DEPTH_HAS_MUL; RH_RESONANCE_PARAMS_C_POS; REAL_ADD_LDISTRIB;
      REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* High depth.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_cap = new_definition
 `rh_resonance_tangent_cap (p:num#real) (S:real^2->bool) =
    \P. if P IN S then rh_resonance_params_b p pow 4 else &0`;;

let rh_resonance_tangent_high = new_definition
 `rh_resonance_tangent_high (p:num#real) (has:A->(real^2->real)->bool)
                            (n:num) (x:num->A) (S:real^2->bool) <=>
    rh_resonance_tangent_deep p has n x (rh_resonance_tangent_cap p S)`;;

let RH_RESONANCE_TANGENT_CAP_ON = prove
 (`!p S (P:real^2).
        P IN S
        ==> rh_resonance_tangent_cap p S P = rh_resonance_params_b p pow 4`,
  SIMP_TAC[rh_resonance_tangent_cap]);;

let RH_RESONANCE_TANGENT_CAP_OFF = prove
 (`!p S (P:real^2). ~(P IN S) ==> rh_resonance_tangent_cap p S P = &0`,
  SIMP_TAC[rh_resonance_tangent_cap]);;

let RH_RESONANCE_TANGENT_CAP_NONNEG = prove
 (`!p S (P:real^2). &0 <= rh_resonance_tangent_cap p S P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_tangent_cap] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL;
    REAL_RING `x pow 4 = (x pow 2) pow 2`; REAL_LE_POW_2]);;

let RH_RESONANCE_TANGENT_DEEP_HIGH = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x f S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f /\
        (!P. P IN S ==> rh_resonance_params_b p pow 4 <= f P)
        ==> rh_resonance_tangent_high p has n x S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_high] THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_MONO; RH_RESONANCE_TANGENT_DEEP_SUP;
    RH_RESONANCE_TANGENT_DEEP_BOT; rh_resonance_tangent_cap]);;

let RH_RESONANCE_TANGENT_HIGH_RESTRICT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x S T.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_high p has n x S /\ T SUBSET S
        ==> rh_resonance_tangent_high p has n x T`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_HIGH; rh_resonance_tangent_high;
    RH_RESONANCE_TANGENT_CAP_ON]);;

let RH_RESONANCE_TANGENT_HIGH_UNION = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x S T.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_high p has n x S /\
        rh_resonance_tangent_high p has n x T
        ==> rh_resonance_tangent_high p has n x (S UNION T)`,
  MAP_EVERY X_GEN_TAC [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
    `has:A->(real^2->real)->bool`; `p:num#real`; `n:num`; `x:num->A`;
    `S:real^2->bool`; `Tt:real^2->bool`] THEN
  STRIP_TAC THEN RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
                 ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_SUP;
                   rh_resonance_tangent_high; rh_resonance_tangent_cap]);;

let RH_RESONANCE_TANGENT_HIGH_MUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x y S T U.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_high p has n x S /\
        rh_resonance_tangent_high p has n y T /\
        (!P Q. P + Q IN U ==> P IN S \/ Q IN T)
        ==> rh_resonance_tangent_high p has n
              (ring_mul (rh_resonance_tangent_vec r n) x y) U`,
  MAP_EVERY X_GEN_TAC [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
    `has:A->(real^2->real)->bool`; `p:num#real`; `n:num`; `x:num->A`;
    `y:num->A`; `S:real^2->bool`; `Tt:real^2->bool`; `U:real^2->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_CONV THEN
  ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_CAP_NONNEG;
    rh_resonance_tangent_cap]);;

(* ------------------------------------------------------------------------- *)
(* Tight depth along a tangent.                                              *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_ask = new_definition
 `rh_resonance_tangent_ask (p:num#real) (l:real#real#real) (i:num)
                           (S:real^2->bool) =
    \P. if P IN S then rh_resonance_tangent_aff p l i P
        else rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p`;;

let rh_resonance_tangent_tight = new_definition
 `rh_resonance_tangent_tight (p:num#real) (l:real#real#real)
                             (has:A->(real^2->real)->bool) (i:num) (n:num)
                             (x:num->A) (S:real^2->bool) <=>
    rh_resonance_tangent_deep p has n x (rh_resonance_tangent_ask p l i S)`;;

let RH_RESONANCE_TANGENT_ASK_ON = prove
 (`!p l i S (P:real^2).
        P IN S
        ==> rh_resonance_tangent_ask p l i S P =
            rh_resonance_tangent_aff p l i P`,
  SIMP_TAC[rh_resonance_tangent_ask]);;

let RH_RESONANCE_TANGENT_ASK_OFF = prove
 (`!p l i S (P:real^2).
        ~(P IN S)
        ==> rh_resonance_tangent_ask p l i S P =
            rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p`,
  SIMP_TAC[rh_resonance_tangent_ask]);;

let RH_RESONANCE_TANGENT_ASK_LE = prove
 (`!q p l i S (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_tangent_ask p l i S P <=
            rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p`,
  ASM_SMT_TAC[RH_RESONANCE_PARAMS_ZETA_POS; rh_resonance_tangent_ask]);;

let RH_RESONANCE_TANGENT_TIGHT_ENLARGE = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S T.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\ S SUBSET T
        ==> rh_resonance_tangent_tight p l has i n x T`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[rh_resonance_tangent_tight;
    RH_RESONANCE_TANGENT_DEEP_MONO; RH_RESONANCE_PARAMS_ZETA_POS;
    rh_resonance_tangent_ask]);;

let RH_RESONANCE_TANGENT_TIGHT_UNIV = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S
        ==> rh_resonance_tangent_tight p l has i n x (:real^2)`,
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_ENLARGE; SUBSET_UNIV]);;

let RH_RESONANCE_TANGENT_TIGHT_INTER = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S T.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_tight p l has i n x T
        ==> rh_resonance_tangent_tight p l has i n x (S INTER T)`,
  MAP_EVERY X_GEN_TAC [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
    `has:A->(real^2->real)->bool`; `p:num#real`; `l:real#real#real`;
    `i:num`; `n:num`; `x:num->A`; `S:real^2->bool`; `Tt:real^2->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_tight] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_MONO THEN
  EXISTS_TAC `\P:real^2. max (rh_resonance_tangent_ask p l i S P)
                    (rh_resonance_tangent_ask p l i Tt P)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_tangent_tight]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_DEEP_SUP; ETA_AX];
    ASM_SMT_TAC[rh_resonance_tangent_ask]]);;

let RH_RESONANCE_TANGENT_TIGHT_ADD = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y S.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_tight p l has i n y S
        ==> rh_resonance_tangent_tight p l has i n
              (ring_add (rh_resonance_tangent_vec r n) x y) S`,
  ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_ADD]);;

let RH_RESONANCE_TANGENT_TIGHT_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y S.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_tight p l has i n y S
        ==> rh_resonance_tangent_tight p l has i n
              (ring_sub (rh_resonance_tangent_vec r n) x y) S`,
  ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_SUB]);;

let RH_RESONANCE_TANGENT_TIGHT_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n (s:I->bool) x S.
        rh_probes_depth q Es r iota has /\ FINITE s /\
        (!a. a IN s
             ==> x a IN ring_carrier (rh_resonance_tangent_vec r n) /\
                 rh_resonance_tangent_tight p l has i n (x a) S)
        ==> rh_resonance_tangent_tight p l has i n
              (ring_sum (rh_resonance_tangent_vec r n) s x) S`,
  ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_SUM]);;

let RH_RESONANCE_TANGENT_TIGHT_MUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i j n x y S T U.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_tight p l has j n y T /\
        (!P Q. P IN S /\ Q IN T ==> P + Q IN U)
        ==> rh_resonance_tangent_tight p l has (i + j) n
              (ring_mul (rh_resonance_tangent_vec r n) x y) U`,
  MAP_EVERY X_GEN_TAC [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
    `has:A->(real^2->real)->bool`; `p:num#real`; `l:real#real#real`;
    `i:num`; `j:num`; `n:num`; `x:num->A`; `y:num->A`; `S:real^2->bool`;
    `Tt:real^2->bool`; `U:real^2->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_tight] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_CONV THEN
  ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_PARAMS_ZETA_POS;
    rh_resonance_tangent_ask; RH_RESONANCE_TANGENT_AFF_ADD]);;

let RH_RESONANCE_TANGENT_TIGHT_CUT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S T U.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_high p has n x T /\
        (!P. P IN S /\ ~(P IN U)
             ==> P IN T /\
                 rh_resonance_tangent_aff p l i P +
                 rh_resonance_params_zeta p <= rh_resonance_params_b p pow 4)
        ==> rh_resonance_tangent_tight p l has i n x U`,
  MAP_EVERY X_GEN_TAC [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
    `has:A->(real^2->real)->bool`; `p:num#real`; `l:real#real#real`;
    `i:num`; `n:num`; `x:num->A`; `S:real^2->bool`; `Tt:real^2->bool`;
    `U:real^2->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_tight] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_MONO THEN
  EXISTS_TAC `\P:real^2. max (rh_resonance_tangent_ask p l i S P)
                    (rh_resonance_tangent_cap p Tt P)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_tangent_tight;
                              rh_resonance_tangent_high]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_DEEP_SUP; ETA_AX];
    ASM_SMT_TAC[RH_RESONANCE_PARAMS_ZETA_POS; rh_resonance_tangent_ask;
      rh_resonance_tangent_cap]]);;

(* ------------------------------------------------------------------------- *)
(* Congruence in the graded component.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_cong = new_definition
 `rh_resonance_tangent_cong (r:A ring) (p:num#real) (l:real#real#real)
                            (has:A->(real^2->real)->bool) (i:num) (n:num)
                            (x:num->A) (y:num->A) <=>
    rh_resonance_tangent_tight p l has i n x (:real^2) /\
    rh_resonance_tangent_tight p l has i n
      (ring_sub (rh_resonance_tangent_vec r n) x y) {}`;;

let RH_RESONANCE_TANGENT_VEC_RING = prove
 (`!(r:A ring) n x y.
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> ring_sub (rh_resonance_tangent_vec r n) x y IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            ring_add (rh_resonance_tangent_vec r n) x y IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            ring_mul (rh_resonance_tangent_vec r n) x y IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            ring_neg (rh_resonance_tangent_vec r n) x IN
            ring_carrier (rh_resonance_tangent_vec r n)`,
  SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_NEG]);;

let RH_RESONANCE_TANGENT_TIGHT_REFL_CONG = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S
        ==> rh_resonance_tangent_cong r p l has i n x x`,
  ASM_SMT_TAC[rh_resonance_tangent_cong; RH_RESONANCE_TANGENT_TIGHT_UNIV;
    RING_SUB_REFL; rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_ZERO]);;

let RH_RESONANCE_TANGENT_TIGHT_PATCH = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_tight p l has i n x S /\
        rh_resonance_tangent_tight p l has i n y S /\
        (!P. P IN S
             ==> rh_resonance_tangent_aff p l i P +
                 rh_resonance_params_zeta p <= rh_resonance_params_b p pow 4) /\
        rh_resonance_tangent_high p has n
          (ring_sub (rh_resonance_tangent_vec r n) x y) S
        ==> rh_resonance_tangent_cong r p l has i n x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_tangent_cong] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_UNIV];
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_CUT THEN
    MAP_EVERY EXISTS_TAC [`S:real^2->bool`; `S:real^2->bool`] THEN
    ASM_SIMP_TAC[RING_SUB; RH_RESONANCE_TANGENT_TIGHT_SUB]]);;

let RH_RESONANCE_TANGENT_CONG_TIGHT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x y /\
        rh_resonance_tangent_tight p l has i n x S
        ==> rh_resonance_tangent_tight p l has i n y S`,
  REWRITE_TAC[rh_resonance_tangent_cong] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `y = ring_sub (rh_resonance_tangent_vec r n) x
          (ring_sub (rh_resonance_tangent_vec r n) x (y:num->A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `x:num->A`;
                   `y:num->A`]
     (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                           ==> y = ring_sub r x (ring_sub r x y)`)) THEN
    ASM_REWRITE_TAC[];
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_SUB THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_ENLARGE THEN
    EXISTS_TAC `{}:real^2->bool` THEN
    ASM_SIMP_TAC[RING_SUB; EMPTY_SUBSET]]);;

let RH_RESONANCE_TANGENT_CONG_SYMM = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x y
        ==> rh_resonance_tangent_cong r p l has i n y x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_cong] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_TIGHT; rh_resonance_tangent_cong];
    SUBGOAL_THEN
     `ring_sub (rh_resonance_tangent_vec r n) y (x:num->A) =
      ring_neg (rh_resonance_tangent_vec r n)
        (ring_sub (rh_resonance_tangent_vec r n) x y)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `x:num->A`;
                     `y:num->A`]
       (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                             ==> ring_sub r y x =
                                 ring_neg r (ring_sub r x y)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[rh_resonance_tangent_tight; RH_RESONANCE_TANGENT_DEEP_NEG; RING_SUB;
                rh_resonance_tangent_cong]]);;

let RH_RESONANCE_TANGENT_CONG_TRANS = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y z.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        z IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x y /\
        rh_resonance_tangent_cong r p l has i n y z
        ==> rh_resonance_tangent_cong r p l has i n x z`,
  REWRITE_TAC[rh_resonance_tangent_cong] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (rh_resonance_tangent_vec r n) x (z:num->A) =
    ring_add (rh_resonance_tangent_vec r n)
      (ring_sub (rh_resonance_tangent_vec r n) x y)
      (ring_sub (rh_resonance_tangent_vec r n) y z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `x:num->A`;
                   `y:num->A`; `z:num->A`]
     (RING_RULE `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                             z IN ring_carrier r
                             ==> ring_sub r x z =
                                 ring_add r (ring_sub r x y) (ring_sub r y z)`)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_ADD; RING_SUB]]);;

let RH_RESONANCE_TANGENT_CONG_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x x' y y'.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        x' IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y' IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x x' /\
        rh_resonance_tangent_cong r p l has i n y y'
        ==> rh_resonance_tangent_cong r p l has i n
              (ring_sub (rh_resonance_tangent_vec r n) x y)
              (ring_sub (rh_resonance_tangent_vec r n) x' y')`,
  REWRITE_TAC[rh_resonance_tangent_cong] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_SUB];
    SUBGOAL_THEN
     `ring_sub (rh_resonance_tangent_vec r n)
        (ring_sub (rh_resonance_tangent_vec r n) x y)
        (ring_sub (rh_resonance_tangent_vec r n) x' (y':num->A)) =
      ring_sub (rh_resonance_tangent_vec r n)
        (ring_sub (rh_resonance_tangent_vec r n) x x')
        (ring_sub (rh_resonance_tangent_vec r n) y y')`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `x:num->A`;
                     `x':num->A`; `y:num->A`; `y':num->A`]
       (RING_RULE `!r x x' y y':A.
           x IN ring_carrier r /\ x' IN ring_carrier r /\
           y IN ring_carrier r /\ y' IN ring_carrier r
           ==> ring_sub r (ring_sub r x y) (ring_sub r x' y') =
               ring_sub r (ring_sub r x x') (ring_sub r y y')`)) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_SUB; RING_SUB]]]);;

let RH_RESONANCE_TANGENT_CONG_MUL = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i j n x x' y y'.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        x' IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y' IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_cong r p l has i n x x' /\
        rh_resonance_tangent_cong r p l has j n y y'
        ==> rh_resonance_tangent_cong r p l has (i + j) n
              (ring_mul (rh_resonance_tangent_vec r n) x y)
              (ring_mul (rh_resonance_tangent_vec r n) x' y')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_tight p l (has:A->(real^2->real)->bool) i n
      (x':num->A) (:real^2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_CONG_TIGHT; rh_resonance_tangent_cong];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_tangent_cong]) THEN
  REWRITE_TAC[rh_resonance_tangent_cong] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_MUL; IN_UNIV];
    SUBGOAL_THEN
     `ring_sub (rh_resonance_tangent_vec r n)
        (ring_mul (rh_resonance_tangent_vec r n) x y)
        (ring_mul (rh_resonance_tangent_vec r n) x' (y':num->A)) =
      ring_add (rh_resonance_tangent_vec r n)
        (ring_mul (rh_resonance_tangent_vec r n)
           (ring_sub (rh_resonance_tangent_vec r n) x x') y)
        (ring_mul (rh_resonance_tangent_vec r n) x'
           (ring_sub (rh_resonance_tangent_vec r n) y y'))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `x:num->A`;
                     `x':num->A`; `y:num->A`; `y':num->A`]
       (RING_RULE `!r x x' y y':A.
           x IN ring_carrier r /\ x' IN ring_carrier r /\
           y IN ring_carrier r /\ y' IN ring_carrier r
           ==> ring_sub r (ring_mul r x y) (ring_mul r x' y') =
               ring_add r (ring_mul r (ring_sub r x x') y)
                          (ring_mul r x' (ring_sub r y y'))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_TIGHT_ADD; RING_SUB; RING_MUL;
      RH_RESONANCE_TANGENT_TIGHT_MUL]]);;

let RH_RESONANCE_TANGENT_CONG_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n (s:I->bool) x y.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        FINITE s /\
        (!a. a IN s
             ==> x a IN ring_carrier (rh_resonance_tangent_vec r n) /\
                 y a IN ring_carrier (rh_resonance_tangent_vec r n) /\
                 rh_resonance_tangent_cong r p l has i n (x a) (y a))
        ==> rh_resonance_tangent_cong r p l has i n
              (ring_sum (rh_resonance_tangent_vec r n) s x)
              (ring_sum (rh_resonance_tangent_vec r n) s y)`,
  ASM_SMT_TAC[rh_resonance_tangent_cong; RH_RESONANCE_TANGENT_TIGHT_SUM;
    RING_SUM_SUB; RING_SUB]);;
