(* ========================================================================= *)
(* Sharing a variable on the vertices of a polygon at half the perimeter     *)
(* times its size in bits, by a wire degeneration (intercept-slope labels,   *)
(* a telescoping energy penalty and the specialization of a Laurent          *)
(* weighting); the resulting theorems on widths (polygons, triangles,        *)
(* quadrilaterals, triple tensors, the price bound of any tensor on a        *)
(* format).                                                                  *)
(*                                                                           *)
(*   tr_tensor_sharing_cycle_at_time u i, _valid n x, _energy n x,           *)
(*   _path d n f                          the intercept-slope construction   *)
(*   tr_tensor_sharing_cycle_label q, _num c, _decode n x   labels as a      *)
(*                                        format, decoding of scenes         *)
(*   tr_tensor_semi_perim d n f           half the perimeter of a polygon    *)
(*   tr_tensor_pseudometric d             d is a pseudometric                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml).                      *)
(* - The distance is an explicit d:S#S->real; the theorems whose proofs use  *)
(*   metric facts assume tr_tensor_pseudometric d (d(x,x) = 0, symmetry,     *)
(*   triangle inequality; nonnegativity follows). At the plane,              *)
(*   TR_TENSOR_PSEUDOMETRIC_DIST discharges it for dist.                     *)
(* - The index sets of shared layouts are finite sets J of any type, with f  *)
(*   a function on them and IMAGE f J its range; alphabets X, Y are finite   *)
(*   sets of idx (formats); the families of m members of X are ixpow X m;    *)
(*   an embedding of X in Y is a map injective on X with values in Y.        *)
(* - The vertices of a polygon are the f i with i <= n; consecutive          *)
(*   vertices are f i and f (i + 1) with i < n; the last one is f n.         *)
(* - TR_TENSOR_TP_INITIAL: the integer powers are complex_zpow z (e x).      *)
(* - The intercept-slope construction: the labels are the format             *)
(*   tr_tensor_sharing_cycle_label q (codes ixpair (Ixn a) (Ixn b)); a       *)
(*   scene is a point x of the format of the shared layout and               *)
(*   tr_tensor_sharing_cycle_decode n x : num -> num#num gives its labels;   *)
(*   tr_tensor_sharing_cycle_at_time, _valid, _energy and the combinatorial  *)
(*   lemmas are stated for any x : num -> num#num (the bounds on the labels  *)
(*   play no role there). The numbers compared along the path are the        *)
(*   tr_tensor_sharing_cycle_at_time u (i + 1); for labels below q they are  *)
(*   below (n + 2) * q, and their range only occurs through its bits, the    *)
(*   bits of ixnums ((n + 2) * q).                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 73 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_dual_symmetric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sharing restrictions.                                                     *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_PRICE_WIDTH_IXAPP_CONST = prove
 (`!(J:B->bool) X x i.
        FINITE J /\ x IN ixpi J (\i. X) /\ i IN J ==> ixapp J x i IN X`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_PRICE_WIDTH_SHARED_RES = prove
 (`!(J:B->bool) (J':C->bool) (f:B->S) g j X.
        FINITE J /\ FINITE J' /\ ~(J' = {}) /\ FINITE X /\
        (!k. k IN J' ==> j k IN J /\ f (j k) = g k)
        ==> tr_tensor_layout_res complex_ring (tr_tensor_layout_shared J f X)
              (tr_tensor_shared complex_ring J)
              (tr_tensor_layout_shared J' g X) (tr_tensor_shared complex_ring J')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(J:B->bool = {})` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC `\p. if ixsnd p = ixfun J' (\k. ixapp J (ixfst p) ((j:C->B) k))
                  then ring_1 complex_ring else ring_0 complex_ring` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
    EXISTS_TAC `tr_tensor_layout_shared (J':C->bool) (g:C->S) X` THEN
    ASM_SMT_TAC[tr_tensor_layout_local;
      TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXAPP_IXFUN; TR_TENSOR_PRICE_WIDTH_IXAPP_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL; COMPLEX_RING_CLAUSES; IN_UNIV;
    TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `!a. ixfun J' (\k. ixapp J (ixfun J (\i:B. a)) ((j:C->B) k)) =
                    ixfun J' (\k:C. a)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ixpi (J':C->bool) (\i. X)`;
                 `tr_tensor_shared complex_ring (J':C->bool)`; `y:idx`]
         TR_TENSOR_VSUM_DELTA_LEMMA) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`complex_ring`; `J':C->bool`; `X:idx->bool`;
                 `\z:idx. if (y:idx) = z then ring_1 complex_ring else ring_0 complex_ring`]
         TR_TENSOR_LAYOUT_SUM_SHARED_MUL) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; TR_BASIC_FINITE_IXPI; COMPLEX_RING_SUM]);;

let TR_TENSOR_PRICE_WIDTH_CPRODUCT_IND = prove
 (`!(s:B->bool) P.
        FINITE s
        ==> cproduct s (\i. if P i then Cx(&1) else Cx(&0)) =
            if (!i. i IN s ==> P i) then Cx(&1) else Cx(&0)`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_CPRODUCT_IND);;

let TR_TENSOR_PRICE_WIDTH_SHARED_EMPTY = prove
 (`tr_tensor_shared complex_ring ({}:B->bool) = \x. Cx(&1)`,
  REWRITE_TAC[FUN_EQ_THM; TR_TENSOR_SHARED_APPLY; NOT_IN_EMPTY;
              COMPLEX_RING_CLAUSES]);;

let TR_TENSOR_TP_SHARED_OF_SUBSET = prove
 (`!(d:S#S->real) (J:B->bool) (J':C->bool) f g X p.
        FINITE J /\ FINITE J' /\ ~(J' = {}) /\ FINITE X /\
        tr_tensor_tp d (tr_tensor_layout_shared J f X)
          (tr_tensor_shared complex_ring J) p /\
        IMAGE g J' SUBSET IMAGE f J
        ==> tr_tensor_tp d (tr_tensor_layout_shared J' g X)
              (tr_tensor_shared complex_ring J') p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_RES THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_shared (J:B->bool) (f:B->S) X`;
    `tr_tensor_shared complex_ring (J:B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?j. !k. k IN J' ==> (j:C->B) k IN J /\ f (j k) = (g:C->S) k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_IMAGE]) THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC TR_TENSOR_PRICE_WIDTH_SHARED_RES THEN
    EXISTS_TAC `j:C->B` THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_TP_SHARED_OF_INJECTIVE = prove
 (`!(d:S#S->real) (J:B->bool) f X Y e p.
        FINITE J /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> e x IN Y) /\
        (!x y. x IN X /\ y IN X /\ e x = e y ==> x = y) /\
        tr_tensor_tp d (tr_tensor_layout_shared J f Y)
          (tr_tensor_shared complex_ring J) p
        ==> tr_tensor_tp d (tr_tensor_layout_shared J f X)
              (tr_tensor_shared complex_ring J) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_shared (J:B->bool) (f:B->S) Y`;
    `tr_tensor_shared complex_ring (J:B->bool)`;
    `\x. ixfun (J:B->bool) (\i. (e:idx->idx) (ixapp J x i))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXAPP_IXFUN; TR_TENSOR_PRICE_WIDTH_IXAPP_CONST];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_SHARED_APPLY]]);;

let TR_TENSOR_TP_SHARED_OF_BLOCK = prove
 (`!(d:S#S->real) (J:B->bool) f X p m.
        FINITE J /\ FINITE X /\ 0 < m /\
        tr_tensor_tp d (tr_tensor_layout_shared J f (ixpow X m))
          (tr_tensor_shared complex_ring J) (&m * p)
        ==> tr_tensor_tp d (tr_tensor_layout_shared J f X)
              (tr_tensor_shared complex_ring J) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_OF_TPOW THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE (ixpow X m) /\ FINITE {j:num | j < m}` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_shared (J:B->bool) (f:B->S) (ixpow X m)`;
    `tr_tensor_shared complex_ring (J:B->bool)`;
    `\x. ixfun (J:B->bool) (\i. ixfun {j:num | j < m}
           (\j. ixapp J (ixapp {j:num | j < m} x j) i))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_POW;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
      TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW; TR_BASIC_IXFUN_EQ; IN_ELIM_THM;
      TR_TENSOR_PRICE_WIDTH_IXAPP_CONST];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_SHARED] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TENSORS_COMPLEX] THEN
    SIMP_TAC[FINITE_NUMSEG_LT; TR_TENSOR_PRICE_WIDTH_CPRODUCT_IND] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ]]);;

let TR_TENSOR_WIDTH_RANGE = prove
 (`!(d:S#S->real) (J:B->bool) f p.
        FINITE J /\ &0 <= p /\
        (!X. FINITE X
             ==> tr_tensor_tp d (tr_tensor_layout_shared J f X)
                   (tr_tensor_shared complex_ring J) (p * tr_tensor_bits X))
        ==> tr_tensor_width d (IMAGE f J) p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_width] THEN
  MAP_EVERY X_GEN_TAC [`J0:idx->bool`; `g:idx->S`; `X:idx->bool`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `J0:idx->bool = {}` THENL
   [ASM_REWRITE_TAC[TR_TENSOR_PRICE_WIDTH_SHARED_EMPTY] THEN
    ASM_SMT_TAC[TR_TENSOR_TP_MONO; TR_TENSOR_TP_CONST; REAL_LE_MUL; TR_TENSOR_BITS_NONNEG];
    MATCH_MP_TAC TR_TENSOR_TP_SHARED_OF_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`J:B->bool`; `f:B->S`] THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Specializing a Laurent weighting.                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_PRICE_WIDTH_INFINITE_COMPLEX = prove
 (`INFINITE(ring_carrier complex_ring)`,
  REWRITE_TAC[COMPLEX_RING_CLAUSES; INFINITE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Cx`; `(:complex)`] FINITE_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[CX_INJ; IN_UNIV] THEN
  MP_TAC real_INFINITE THEN REWRITE_TAC[INFINITE] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN AP_TERM_TAC THEN
  SET_TAC[]);;

let TR_TENSOR_TP_INITIAL = prove
 (`!(d:S#S->real) L TT (e:idx->int) p.
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = Cx(&0)) ==> &0 <= e x) /\
        (!z. ~(z = Cx(&0))
             ==> tr_tensor_tp d L (\x. TT x * complex_zpow z (e x)) p)
        ==> tr_tensor_tp d L (\x. if e x = &0 then TT x else Cx(&0)) p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \x:idx. poly_mul complex_ring
                     (poly_const complex_ring ((TT:idx->complex) x))
                     (poly_pow complex_ring (poly_var complex_ring one)
                        (num_of_int((e:idx->int) x)))` THEN
  SUBGOAL_THEN
   `!x:idx. c x IN ring_carrier(poly_ring complex_ring (:1)) /\
            !t. poly_eval complex_ring (c x) t =
                (TT:idx->complex) x * t pow (num_of_int ((e:idx->int) x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW;
      RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; POLY_EVAL_MUL; POLY_EVAL_POW;
      POLY_EVAL_CONST; POLY_EVAL_VAR; COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x:idx. poly_eval complex_ring (c x) (ring_0 complex_ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_OF_MEM_ZCL THEN
    EXISTS_TAC `{U | tr_tensor_tp (d:S#S->real) L U p}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC TR_POLYNOMIAL_CURVE_ZERO_MEM_ZCL THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; TR_TENSOR_PRICE_WIDTH_INFINITE_COMPLEX;
                    IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ASM_SMT_TAC[TR_TENSOR_TP_CONGR; COMPLEX_MUL_LZERO; complex_zpow];
    ASM_SMT_TAC[COMPLEX_RING_CLAUSES; COMPLEX_POW_ZERO;
      COMPLEX_MUL_RID;
      COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The intercept-slope construction.                                         *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_sharing_cycle_at_time = new_definition
 `tr_tensor_sharing_cycle_at_time (u:num#num) (i:num) = FST u + i * SND u`;;

let tr_tensor_sharing_cycle_valid = new_definition
 `tr_tensor_sharing_cycle_valid n (x:num->num#num) <=>
    SND (x n) = SND (x 0) /\
    !i. i < n ==> tr_tensor_sharing_cycle_at_time (x i) (i + 1) =
                  tr_tensor_sharing_cycle_at_time (x (i + 1)) (i + 1)`;;

let TR_TENSOR_SHARING_CYCLE_VALID_SUM = prove
 (`!n (x:num->num#num).
        tr_tensor_sharing_cycle_valid n x
        ==> isum {i:num | i <= n} (\i. &(SND (x i))) =
            &(tr_tensor_sharing_cycle_at_time (x n) (n + 1)) -
            &(tr_tensor_sharing_cycle_at_time (x 0) 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_sharing_cycle_valid] THEN
  STRIP_TAC THEN REWRITE_TAC[NUMSEG_LE] THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> isum(0..m) (\i. &(SND ((x:num->num#num) i))) =
            &(tr_tensor_sharing_cycle_at_time (x m) (m + 1)) -
            &(tr_tensor_sharing_cycle_at_time (x 0) 0)`
   (fun th -> SIMP_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[tr_tensor_sharing_cycle_at_time; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE `SUC m <= n ==> m <= n`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    REWRITE_TAC[tr_tensor_sharing_cycle_at_time; ADD1; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC]);;

let tr_tensor_sharing_cycle_energy = new_definition
 `tr_tensor_sharing_cycle_energy n (x:num->num#num) =
    isum {i:num | i <= n} (\i. &(SND (x i)) pow 2) +
    ((&2:int) * &(SND (x 0)) * &(tr_tensor_sharing_cycle_at_time (x 0) 0) +
     &(n + 1) * &(SND (x 0)) pow 2) +
    (--(&2:int) * &(SND (x n)) *
     &(tr_tensor_sharing_cycle_at_time (x n) (n + 1)))`;;

let TR_TENSOR_SHARING_CYCLE_VALID_ENERGY_EQ = prove
 (`!n (x:num->num#num).
        tr_tensor_sharing_cycle_valid n x
        ==> tr_tensor_sharing_cycle_energy n x =
            isum {i:num | i <= n} (\i. (&(SND (x i)) - &(SND (x 0))) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_SHARING_CYCLE_VALID_SUM) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_sharing_cycle_valid]) THEN
  REWRITE_TAC[tr_tensor_sharing_cycle_energy; INT_ARITH `(a - b:int) pow 2 = (a pow 2 - &2 *
    b * a) + b pow 2`] THEN
  SIMP_TAC[ISUM_SUB; ISUM_ADD; ISUM_LMUL; ISUM_CONST; FINITE_NUMSEG_LE;
           CARD_NUMSEG_LE] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_SHARING_CYCLE_VALID_NONNEG = prove
 (`!n (x:num->num#num).
        tr_tensor_sharing_cycle_valid n x
        ==> &0 <= tr_tensor_sharing_cycle_energy n x`,
  ASM_SMT_TAC[TR_TENSOR_SHARING_CYCLE_VALID_ENERGY_EQ; ISUM_POS_LE; INT_LE_POW_2]);;

let TR_TENSOR_SHARING_CYCLE_ZERO_IFF = prove
 (`!n (x:num->num#num).
        tr_tensor_sharing_cycle_energy n x = &0 /\
        tr_tensor_sharing_cycle_valid n x <=>
        !i j. i <= n /\ j <= n ==> x i = x j`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `!i. i <= n ==> SND((x:num->num#num) i) = SND(x 0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`\i. (&(SND ((x:num->num#num) i)) - &(SND (x 0)):int) pow 2`;
        `{i:num | i <= n}`] ISUM_POS_EQ_0) THEN
      ASM_SIMP_TAC[GSYM TR_TENSOR_SHARING_CYCLE_VALID_ENERGY_EQ; FINITE_NUMSEG_LE;
        INT_LE_POW_2; IN_ELIM_THM; INT_POW_EQ_0; INT_SUB_0; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i <= n ==> (x:num->num#num) i = x 0` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SMT_TAC[tr_tensor_sharing_cycle_valid;
        tr_tensor_sharing_cycle_at_time];
      ASM_MESON_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `tr_tensor_sharing_cycle_valid n (x:num->num#num)`
    ASSUME_TAC THENL
     [REWRITE_TAC[tr_tensor_sharing_cycle_valid] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[TR_TENSOR_SHARING_CYCLE_VALID_ENERGY_EQ; ISUM_EQ_0]]]);;

let tr_tensor_sharing_cycle_label = new_definition
 `tr_tensor_sharing_cycle_label q = ixprod (ixnums q) (ixnums q)`;;

let tr_tensor_sharing_cycle_num = new_definition
 `tr_tensor_sharing_cycle_num (c:idx) = @a. c = Ixn a`;;

let tr_tensor_sharing_cycle_decode = new_definition
 `tr_tensor_sharing_cycle_decode (n:num) (x:idx) =
    \i:num. (tr_tensor_sharing_cycle_num (ixfst (ixapp {j:num | j <= n} x i)),
             tr_tensor_sharing_cycle_num (ixsnd (ixapp {j:num | j <= n} x i)))`;;

let TR_TENSOR_PRICE_WIDTH_FINITE_LABEL = prove
 (`!q. FINITE (tr_tensor_sharing_cycle_label q)`,
  SIMP_TAC[tr_tensor_sharing_cycle_label; TR_BASIC_FINITE_IXPROD;
           TR_BASIC_FINITE_IXNUMS]);;

let TR_TENSOR_PRICE_WIDTH_NUM_IXN = prove
 (`!a. tr_tensor_sharing_cycle_num (Ixn a) = a`,
  REWRITE_TAC[tr_tensor_sharing_cycle_num; TR_BASIC_IDX_INJ] THEN
  MESON_TAC[]);;

let TR_TENSOR_PRICE_WIDTH_DECODE = prove
 (`!n q x i.
        x IN ixpi {j:num | j <= n} (\j. tr_tensor_sharing_cycle_label q) /\
        i <= n
        ==> ?u v. u < q /\ v < q /\
                  ixapp {j:num | j <= n} x i = ixpair (Ixn u) (Ixn v) /\
                  tr_tensor_sharing_cycle_decode n x i = (u,v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j <= n}`; `\j:num. tr_tensor_sharing_cycle_label q`;
                 `x:idx`; `i:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LE; tr_tensor_sharing_cycle_label;
    TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`i':num`; `i'':num`] THEN
  ASM_REWRITE_TAC[tr_tensor_sharing_cycle_decode; TR_BASIC_IXPAIR;
                  TR_TENSOR_PRICE_WIDTH_NUM_IXN]);;

let TR_TENSOR_PRICE_WIDTH_AT_DECODE = prove
 (`!n q (f:num->S) i (g:num#num->B).
        i <= n
        ==> tr_tensor_layout_at
              (tr_tensor_layout_shared {j:num | j <= n} f
                 (tr_tensor_sharing_cycle_label q))
              (f i) (\x. g (tr_tensor_sharing_cycle_decode n x i))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_SHARED; FINITE_NUMSEG_LE;
           TR_TENSOR_PRICE_WIDTH_FINITE_LABEL] THEN
  ASM_SMT_TAC[tr_tensor_sharing_cycle_decode]);;

let TR_TENSOR_PRICE_WIDTH_BIJ_INVERSE = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE);;

let TR_TENSOR_PRICE_WIDTH_TP_EQ = prove
 (`!(d:S#S->real) L (A:B->bool) (u:idx->B) v s t.
        FINITE A /\
        (!x. x IN tr_tensor_layout_fmt L ==> u x IN A /\ v x IN A) /\
        tr_tensor_layout_at L s u /\ tr_tensor_layout_at L t v
        ==> tr_tensor_tp d L (\x. if u x = v x then Cx(&1) else Cx(&0))
              (d(s,t) * tr_tensor_bits A)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->B` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':B->idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_PRICE_WIDTH_BIJ_INVERSE) THEN
  SUBGOAL_THEN `tr_tensor_bits (A:B->bool) = tr_tensor_bits (ixnums (CARD A))`
  SUBST1_TAC THENL [ASM_MESON_TAC[TR_TENSOR_BITS_CONGR]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_wire (s:S) t (ixnums (CARD (A:B->bool)))`;
    `tr_tensor_wire complex_ring`;
    `\x. ixpair ((e':B->idx) ((u:idx->B) x)) (e' ((v:idx->B) x))`] THEN
  SIMP_TAC[TR_TENSOR_TP_WIRE; TR_BASIC_FINITE_IXNUMS] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_LOCAL_ATOM; TR_BASIC_FINITE_IXNUMS;
      TR_TENSOR_LAYOUT_AT_THEN_APPLY];
    ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; COMPLEX_RING_CLAUSES]]);;

let TR_TENSOR_SHARING_CYCLE_SITE = prove
 (`!(d:S#S->real) n q f (a:num#num->complex) i.
        i <= n
        ==> tr_tensor_tp d
              (tr_tensor_layout_shared {j:num | j <= n} f
                 (tr_tensor_sharing_cycle_label q))
              (\x. a (tr_tensor_sharing_cycle_decode n x i)) (&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_TP THEN
  EXISTS_TAC `(f:num->S) i` THEN
  ASM_SIMP_TAC[TR_TENSOR_PRICE_WIDTH_AT_DECODE]);;

let TR_TENSOR_SHARING_CYCLE_EDGE = prove
 (`!(d:S#S->real) n q f (A:B->bool) (a:num#num->B) i j.
        FINITE A /\ (!u v. u < q /\ v < q ==> a (u,v) IN A) /\
        i <= n /\ j <= n
        ==> tr_tensor_tp d
              (tr_tensor_layout_shared {k:num | k <= n} f
                 (tr_tensor_sharing_cycle_label q))
              (\x. if a (tr_tensor_sharing_cycle_decode n x i) =
                      a (tr_tensor_sharing_cycle_decode n x j)
                   then Cx(&1) else Cx(&0))
              (d(f i,f j) * tr_tensor_bits A)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_PRICE_WIDTH_TP_EQ THEN
  ASM_SIMP_TAC[TR_TENSOR_PRICE_WIDTH_AT_DECODE; TR_TENSOR_LAYOUT_REL_SHARED;
    FINITE_NUMSEG_LE; TR_TENSOR_PRICE_WIDTH_FINITE_LABEL] THEN
  ASM_SMT_TAC[TR_TENSOR_PRICE_WIDTH_DECODE]);;

let tr_tensor_sharing_cycle_path = new_definition
 `tr_tensor_sharing_cycle_path (d:S#S->real) n (f:num->S) =
    sum {i:num | i < n} (\i. d(f i,f (i + 1)))`;;

let TR_TENSOR_SHARING_CYCLE_PRICE_MASK = prove
 (`!(d:S#S->real) n q f.
        tr_tensor_tp d
          (tr_tensor_layout_shared {j:num | j <= n} f
             (tr_tensor_sharing_cycle_label q))
          (\x. if tr_tensor_sharing_cycle_valid n
                    (tr_tensor_sharing_cycle_decode n x)
               then Cx(&1) else Cx(&0))
          (d(f n,f 0) * tr_tensor_bits (ixnums q) +
           tr_tensor_sharing_cycle_path d n f *
           tr_tensor_bits (ixnums ((n + 2) * q)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_sharing_cycle_path; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC
   `\x. (if (\u:num#num. Ixn (SND u)) (tr_tensor_sharing_cycle_decode n x n) =
            (\u:num#num. Ixn (SND u)) (tr_tensor_sharing_cycle_decode n x 0)
         then Cx(&1) else Cx(&0)) *
        cproduct {i:num | i < n}
          (\i. if (\u. Ixn (tr_tensor_sharing_cycle_at_time u (i + 1)))
                    (tr_tensor_sharing_cycle_decode n x i) =
                  (\u. Ixn (tr_tensor_sharing_cycle_at_time u (i + 1)))
                    (tr_tensor_sharing_cycle_decode n x (i + 1))
               then Cx(&1) else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_SHARING_CYCLE_EDGE THEN
      REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS; LE_REFL; LE_0] THEN
      MESON_TAC[];
      MATCH_MP_TAC TR_TENSOR_TP_PROD THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_TENSOR_SHARING_CYCLE_EDGE THEN
      REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[TR_BASIC_IDX_INJ; tr_tensor_sharing_cycle_at_time] THEN
      SUBGOAL_THEN `(i + 1) * v <= (n + 1) * q` MP_TAC THENL
       [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN SIMP_TAC[TR_TENSOR_PRICE_WIDTH_CPRODUCT_IND;
      FINITE_NUMSEG_LT; TR_BASIC_IDX_INJ; tr_tensor_sharing_cycle_valid; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]]);;

let TR_TENSOR_PRICE_WIDTH_ZPOW_ISUM = prove
 (`!z (s:B->bool) g.
        ~(z = Cx(&0)) /\ FINITE s
        ==> complex_zpow z (isum s g) = cproduct s (\i. complex_zpow z (g i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; CPRODUCT_CLAUSES; COMPLEX_ZPOW_0; COMPLEX_ZPOW_ADD]);;

let TR_TENSOR_SHARING_CYCLE_PRICE_WEIGHT = prove
 (`!(d:S#S->real) n q f z.
        ~(z = Cx(&0))
        ==> tr_tensor_tp d
              (tr_tensor_layout_shared {j:num | j <= n} f
                 (tr_tensor_sharing_cycle_label q))
              (\x. complex_zpow z
                     (tr_tensor_sharing_cycle_energy n
                        (tr_tensor_sharing_cycle_decode n x)))
              (&0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = tr_tensor_layout_shared {j:num | j <= n} (f:num->S)
                    (tr_tensor_sharing_cycle_label q)` THEN
  SUBGOAL_THEN
   `!a i. i <= n
          ==> tr_tensor_tp (d:S#S->real) L
                (\x. (a:num#num->complex) (tr_tensor_sharing_cycle_decode n x i))
                (&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN SIMP_TAC[TR_TENSOR_SHARING_CYCLE_SITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_tp (d:S#S->real) L
      (\x. cproduct {i:num | i <= n}
             (\i. complex_zpow z
                    (&(SND (tr_tensor_sharing_cycle_decode n x i)) pow 2)))
      (&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`d:S#S->real`; `L:(S)layout`; `{i:num | i <= n}`;
      `\i x. complex_zpow z
               (&(SND (tr_tensor_sharing_cycle_decode n x i)) pow 2)`;
      `\i:num. &0`] TR_TENSOR_TP_PROD) THEN
    REWRITE_TAC[SUM_0; FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\u:num#num. complex_zpow z (&(SND u) pow 2)`; `i:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`\u:num#num. complex_zpow z
       (&2 * &(SND u) * &(tr_tensor_sharing_cycle_at_time u 0) +
        &(n + 1) * &(SND u) pow 2)`; `0`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\u:num#num. complex_zpow z
       (--(&2) * &(SND u) * &(tr_tensor_sharing_cycle_at_time u (n + 1)))`;
    `n:num`]) THEN
  REWRITE_TAC[LE_0; LE_REFL] THEN
  DISCH_THEN(fun thn -> DISCH_THEN(fun th0 ->
    MP_TAC(MATCH_MP TR_TENSOR_TP_MUL (CONJ th0 thn)))) THEN
  FIRST_X_ASSUM(fun thc ->
    DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_TP_MUL o CONJ thc)) THEN
  ASM_SIMP_TAC[REAL_ADD_LID; tr_tensor_sharing_cycle_energy;
    COMPLEX_ZPOW_ADD; TR_TENSOR_PRICE_WIDTH_ZPOW_ISUM; FINITE_NUMSEG_LE]);;

let TR_TENSOR_PRICE_WIDTH_DECODE_EQ = prove
 (`!n q x i j.
        x IN ixpi {j:num | j <= n} (\j. tr_tensor_sharing_cycle_label q) /\
        i <= n /\ j <= n
        ==> (tr_tensor_sharing_cycle_decode n x i =
             tr_tensor_sharing_cycle_decode n x j <=>
             ixapp {j:num | j <= n} x i = ixapp {j:num | j <= n} x j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_PRICE_WIDTH_DECODE) THEN
  MP_TAC(ISPECL [`n:num`; `q:num`; `x:idx`; `j:num`]
    TR_TENSOR_PRICE_WIDTH_DECODE) THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

let TR_TENSOR_SHARING_CYCLE_PRICE = prove
 (`!(d:S#S->real) n q f.
        tr_tensor_tp d
          (tr_tensor_layout_shared {j:num | j <= n} f
             (tr_tensor_sharing_cycle_label q))
          (tr_tensor_shared complex_ring {j:num | j <= n})
          (d(f n,f 0) * tr_tensor_bits (ixnums q) +
           tr_tensor_sharing_cycle_path d n f *
           tr_tensor_bits (ixnums ((n + 2) * q)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`d:S#S->real`;
    `tr_tensor_layout_shared {j:num | j <= n} (f:num->S)
       (tr_tensor_sharing_cycle_label q)`;
    `\x. if tr_tensor_sharing_cycle_valid n (tr_tensor_sharing_cycle_decode n x)
         then Cx(&1) else Cx(&0)`;
    `\x. tr_tensor_sharing_cycle_energy n (tr_tensor_sharing_cycle_decode n x)`;
    `(d:S#S->real)(f n,f 0) * tr_tensor_bits (ixnums q) +
     tr_tensor_sharing_cycle_path d n f *
     tr_tensor_bits (ixnums ((n + 2) * q))`] TR_TENSOR_TP_INITIAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_SHARING_CYCLE_VALID_NONNEG];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP TR_TENSOR_TP_MUL
       (CONJ (SPEC_ALL TR_TENSOR_SHARING_CYCLE_PRICE_MASK)
             (MP (SPEC_ALL TR_TENSOR_SHARING_CYCLE_PRICE_WEIGHT)
                 (ASSUME `~(z = Cx(&0))`)))) THEN
      REWRITE_TAC[REAL_ADD_RID]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_CONGR)) THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; FINITE_NUMSEG_LE;
           TR_TENSOR_PRICE_WIDTH_FINITE_LABEL] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_SHARED_APPLY; COMPLEX_RING_CLAUSES; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(!i j. i <= n /\ j <= n
           ==> ixapp {j:num | j <= n} x i = ixapp {j:num | j <= n} x j) <=>
    tr_tensor_sharing_cycle_energy n (tr_tensor_sharing_cycle_decode n x) = &0 /\
    tr_tensor_sharing_cycle_valid n (tr_tensor_sharing_cycle_decode n x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_SHARING_CYCLE_ZERO_IFF; TR_TENSOR_PRICE_WIDTH_DECODE_EQ];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Pseudometrics (for an explicit distance).                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_pseudometric = new_definition
 `tr_tensor_pseudometric (d:S#S->real) <=>
    (!x. d(x,x) = &0) /\ (!x y. d(x,y) = d(y,x)) /\
    (!x y z. d(x,z) <= d(x,y) + d(y,z))`;;

let TR_TENSOR_PSEUDOMETRIC_DIST = prove
 (`tr_tensor_pseudometric (dist:real^N#real^N->real)`,
  REWRITE_TAC[tr_tensor_pseudometric; DIST_REFL; DIST_TRIANGLE; DIST_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Amplification: polygons.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_semi_perim = new_definition
 `tr_tensor_semi_perim (d:S#S->real) n (f:num->S) =
    (sum {i:num | i < n} (\i. d(f i,f (i + 1))) + d(f n,f 0)) / &2`;;

let TR_TENSOR_PRICE_WIDTH_PSEUDO_NONNEG = prove
 (`!(d:S#S->real) x y. tr_tensor_pseudometric d ==> &0 <= d(x,y)`,
  ASM_SMT_TAC[tr_tensor_pseudometric]);;

let TR_TENSOR_SEMI_PERIM_NONNEG = prove
 (`!(d:S#S->real) n f.
        tr_tensor_pseudometric d ==> &0 <= tr_tensor_semi_perim d n f`,
  ASM_SMT_TAC[tr_tensor_semi_perim; REAL_LE_ADD;
    TR_TENSOR_PRICE_WIDTH_PSEUDO_NONNEG; SUM_POS_LE]);;

let TR_TENSOR_PRICE_WIDTH_BITS_CARD = prove
 (`!(X:A->bool) (Y:B->bool).
        FINITE X /\ FINITE Y /\ CARD X = CARD Y
        ==> tr_tensor_bits X = tr_tensor_bits Y`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_BITS_CARD);;

let TR_TENSOR_PRICE_WIDTH_IXNUMS_EMPTY = prove
 (`!m. ixnums m = {} <=> m = 0`,
  MATCH_ACCEPT_TAC TR_BASIC_IXNUMS_EQ_EMPTY);;

let TR_TENSOR_WIDTH_POLYGON = prove
 (`!(d:S#S->real) n f.
        tr_tensor_pseudometric d
        ==> tr_tensor_width d (IMAGE f {i:num | i <= n})
              (tr_tensor_semi_perim d n f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_WIDTH_RANGE THEN
  ASM_SIMP_TAC[TR_TENSOR_SEMI_PERIM_NONNEG; FINITE_NUMSEG_LE] THEN
  X_GEN_TAC `X:idx->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `X:idx->bool = {}` THENL
   [MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN EXISTS_TAC `\x:idx. Cx(&0)` THEN
    ASM_SIMP_TAC[TR_TENSOR_TP_ZERO; TR_TENSOR_LAYOUT_REL_SHARED; FINITE_NUMSEG_LE;
      TR_BASIC_IN_IXPI; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[LE_0];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_OF_FORALL_LT THEN
  X_GEN_TAC `p:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?k. 0 < k /\
        tr_tensor_sharing_cycle_path d n (f:num->S) *
        tr_tensor_bits (ixnums (n + 2)) <=
        &k * (&2 * (p - tr_tensor_semi_perim d n f *
                        tr_tensor_bits (X:idx->bool)))`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `D = tr_tensor_sharing_cycle_path d n (f:num->S) *
                    tr_tensor_bits (ixnums (n + 2))` THEN
    ABBREV_TAC `e = p - tr_tensor_semi_perim d n (f:num->S) *
                        tr_tensor_bits (X:idx->bool)` THEN
    MP_TAC(SPEC `D / (&2 * e)` REAL_ARCH_SIMPLE) THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (X:idx->bool) EXP k = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[CARD_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_bits (ixnums (CARD (X:idx->bool) EXP k)) = &k * tr_tensor_bits X`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_WIDTH_BITS_CARD; TR_BASIC_FINITE_IXNUMS;
     TR_BASIC_FINITE_IXPOW; TR_BASIC_CARD_IXNUMS; TR_BASIC_CARD_IXPOW; TR_TENSOR_BITS_FUN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_bits (ixnums ((n + 2) * CARD (X:idx->bool) EXP k)) =
    tr_tensor_bits (ixnums (n + 2)) + &k * tr_tensor_bits X`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_WIDTH_BITS_CARD; TR_BASIC_FINITE_IXNUMS;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_CARD_IXPROD; TR_BASIC_CARD_IXNUMS; TR_TENSOR_BITS_PROD;
     TR_TENSOR_PRICE_WIDTH_IXNUMS_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_SHARED_OF_BLOCK THEN EXISTS_TAC `k + k:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LE; ARITH_RULE `0 < k + k <=> 0 < k`] THEN
  MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
  EXISTS_TAC
   `(d:S#S->real)(f n,f 0) * tr_tensor_bits (ixnums (CARD (X:idx->bool) EXP k)) +
    tr_tensor_sharing_cycle_path d n f *
    tr_tensor_bits (ixnums ((n + 2) * CARD (X:idx->bool) EXP k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TP_SHARED_OF_INJECTIVE THEN
    MP_TAC(ISPECL [`d:S#S->real`; `n:num`; `CARD (X:idx->bool) EXP k`;
                   `f:num->S`] TR_TENSOR_SHARING_CYCLE_PRICE) THEN
    MP_TAC(ISPECL [`ixpow (X:idx->bool) (k + k)`;
                   `tr_tensor_sharing_cycle_label (CARD (X:idx->bool) EXP k)`]
      CARD_EQ_BIJECTION) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_PRICE_WIDTH_FINITE_LABEL] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_CARD_IXPOW; tr_tensor_sharing_cycle_label;
                   TR_BASIC_CARD_IXPROD; TR_BASIC_FINITE_IXNUMS;
                   TR_BASIC_CARD_IXNUMS; EXP_ADD];
      ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LE; TR_TENSOR_PRICE_WIDTH_FINITE_LABEL];
    ASM_SMT_TAC[tr_tensor_semi_perim; tr_tensor_sharing_cycle_path]]);;

(* ------------------------------------------------------------------------- *)
(* Short polygons.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_PRICE_WIDTH_SUM_LT_SMALL = prove
 (`!g. sum {i:num | i < 1} g = g 0 /\
       sum {i:num | i < 2} g = g 0 + g 1 /\
       sum {i:num | i < 3} g = g 0 + g 1 + g 2`,
  ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT]);;

let TR_TENSOR_PRICE_WIDTH_POLYGON_LEMMA = prove
 (`!(d:S#S->real) n f A w.
        tr_tensor_pseudometric d /\ A SUBSET IMAGE f {i:num | i <= n} /\
        tr_tensor_semi_perim d n f <= w
        ==> tr_tensor_width d A w`,
  MESON_TAC[TR_TENSOR_WIDTH_MONO; TR_TENSOR_WIDTH_SUBSET; TR_TENSOR_WIDTH_POLYGON]);;

let TR_TENSOR_WIDTH_TRIANGLE = prove
 (`!(d:S#S->real) a b c.
        tr_tensor_pseudometric d
        ==> tr_tensor_width d {a,b,c} (tr_tensor_perim3 d a b c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_PRICE_WIDTH_POLYGON_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`2`; `\i:num. if i = 0 then (a:S) else if i = 1 then b else c`] THEN
  ASM_REWRITE_TAC[tr_tensor_semi_perim; tr_tensor_perim3; SUBSET;
                  TR_TENSOR_PRICE_WIDTH_SUM_LT_SMALL; FORALL_IN_INSERT; NOT_IN_EMPTY;
                  IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_WIDTH_QUAD = prove
 (`!(d:S#S->real) a b c e.
        tr_tensor_pseudometric d
        ==> tr_tensor_width d {a,b,c,e}
              ((d(a,b) + d(b,c) + d(c,e) + d(e,a)) / &2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_PRICE_WIDTH_POLYGON_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`3`; `\i:num. if i = 0 then (a:S) else if i = 1 then b
                  else if i = 2 then c else e`] THEN
  ASM_REWRITE_TAC[tr_tensor_semi_perim; TR_TENSOR_PRICE_WIDTH_SUM_LT_SMALL; SUBSET;
                  FORALL_IN_INSERT; NOT_IN_EMPTY; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TP_TRIPLE = prove
 (`!(d:S#S->real) a b c X.
        tr_tensor_pseudometric d /\ FINITE X
        ==> tr_tensor_tp d (tr_tensor_layout_triple a b c X)
              (tr_tensor_triple complex_ring)
              (tr_tensor_perim3 d a b c * tr_tensor_bits X)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f = \i:num. if i = 0 then (a:S) else if i = 1 then b else c` THEN
  MATCH_MP_TAC TR_TENSOR_TP_PULL_CONGR THEN MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_shared {0,1,2} (f:num->S) X`;
    `tr_tensor_shared complex_ring ({0,1,2}:num->bool)`;
    `\p. ixfun {0,1,2} (\i:num. if i = 0 then ixfst p
                               else if i = 1 then ixfst (ixsnd p)
                               else ixsnd (ixsnd p))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIDTH_TP; TR_TENSOR_WIDTH_TRIANGLE; FINITE_INSERT; FINITE_EMPTY];
    ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_triple; tr_tensor_layout_wire;
     TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_SHARED;
     FINITE_INSERT; FINITE_EMPTY; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_layout_triple; tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  SIMP_TAC[TR_TENSOR_SHARED_APPLY; FINITE_INSERT; FINITE_EMPTY;
           COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_TRIPLE_APPLY;
              COMPLEX_RING_CLAUSES] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_SHORT_SUPPLY_TP = prove
 (`!(d:S#S->real) L TT p q w.
        tr_tensor_short_supply d L TT p q /\
        tr_tensor_width d (tr_tensor_layout_supp L) w
        ==> tr_tensor_tp d L TT (p + w * q)`,
  REWRITE_TAC[tr_tensor_short_supply] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `J:idx->bool = {}` THENL
   [ASM_SMT_TAC[TR_TENSOR_TP_CONGR; TR_TENSOR_TP_ZERO; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x. vsum J (\i. (U:idx->idx->complex) i x)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_TP_MONO THEN
  EXISTS_TAC `p + w * tr_tensor_bits (J:idx->bool)` THEN ASM_SIMP_TAC[TR_TENSOR_TP_SUM;
    TR_TENSOR_SUPPLY_TP; REAL_LE_LADD; REAL_LE_LMUL; TR_TENSOR_WIDTH_NONNEG;
    TR_TENSOR_BITS_LE_IFF]);;

let TR_TENSOR_TP_FORMAT = prove
 (`!(d:S#S->real) L w TT.
        tr_tensor_width d (tr_tensor_layout_supp L) w
        ==> tr_tensor_tp d L TT (w * tr_tensor_bits (tr_tensor_layout_fmt L))`,
  ASM_SMT_TAC[TR_TENSOR_SHORT_SUPPLY_TP; TR_TENSOR_SHORT_SUPPLY_FORMAT]);;
