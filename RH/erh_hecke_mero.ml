(* ========================================================================= *)
(* Meromorphic normal forms and meromorphic orders at a point, for the       *)
(* Hecke L-functions of RH/erh_hecke_l.ml and the continuations of           *)
(* RH/erh_dedekind_zeta.ml.                                                  *)
(*                                                                           *)
(* Definitions.                                                              *)
(*  - erh_hecke_mero_nf f z: f vanishes on a ball around z, or f w is        *)
(*    complex_zpow (w - z) n times h w on a ball around z (w = z             *)
(*    included), for an integer n and an h analytic at z with h z not 0.     *)
(*    For n < 0 this forces f z = 0 (complex_zpow of 0 at a negative         *)
(*    exponent is inv 0 = 0): the value at a pole is 0.                      *)
(*  - erh_hecke_mero_order f z: the integer n with f w equal to              *)
(*    complex_zpow (w - z) n times h w on a punctured neighbourhood of z     *)
(*    (eventually at z), h analytic at z with h z not 0; 0 if there is no    *)
(*    such n (a function vanishing near z, and the non-meromorphic case).    *)
(*                                                                           *)
(* There is no general theory of meromorphic functions; the theorems         *)
(* below are what the later files use. Identity theorems for meromorphic     *)
(* functions on connected sets are not stated: Hecke L-functions are         *)
(* identified with each other and with the Dedekind zeta continuation by     *)
(* ERH_HECKE_IS_L_UNIQUE (RH/erh_hecke_l.ml) and                             *)
(* ERH_HECKE_CONTINUATION_EQ_L (RH/erh_hecke_zeta.ml) directly. Two          *)
(* normal forms at z that agree on a punctured neighbourhood of z agree      *)
(* at z (ERH_HECKE_MERO_NF_EVAL).                                            *)
(*                                                                           *)
(* Auxiliary lemmas usable by later files: ERH_HECKE_MERO_EVENTUALLY_BALL,   *)
(* ERH_HECKE_MERO_CONTINUOUS_EVENTUALLY_EQ,                                  *)
(* ERH_HECKE_MERO_EVENTUALLY_CANCEL, ERH_HECKE_MERO_ANALYTIC_CONTINUOUS,     *)
(* ERH_HECKE_MERO_NF_FACTOR (a normal form not vanishing near z factors      *)
(* with its order as exponent) and ERH_HECKE_MERO_NF_EVENTUALLY_ZERO.        *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/cauchy.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Normal form at a point.                                                   *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_mero_nf = new_definition
 `erh_hecke_mero_nf (f:complex->complex) (z:complex) <=>
        (?r:real. &0 < r /\ !w. w IN ball(z,r) ==> f w = Cx(&0)) \/
        (?(n:int) (h:complex->complex) (r:real).
             h analytic_on {z} /\ ~(h z = Cx(&0)) /\ &0 < r /\
             !w. w IN ball(z,r) ==> f w = complex_zpow (w - z) n * h w)`;;

(* ------------------------------------------------------------------------- *)
(* The order at a point.                                                     *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_mero_order = new_definition
 `erh_hecke_mero_order (f:complex->complex) (z:complex) =
        if ?(n:int) (h:complex->complex).
              h analytic_on {z} /\ ~(h z = Cx(&0)) /\
              eventually (\w. f w = complex_zpow (w - z) n * h w) (at z)
        then @n:int. ?h:complex->complex.
              h analytic_on {z} /\ ~(h z = Cx(&0)) /\
              eventually (\w. f w = complex_zpow (w - z) n * h w) (at z)
        else &0`;;

(* ------------------------------------------------------------------------- *)
(* The order depends only on the punctured germ.                             *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MERO_ORDER_EVENTUALLY_EQ = prove
 (`!(f:complex->complex) g z.
        eventually (\w. f w = g w) (at z)
        ==> erh_hecke_mero_order f z = erh_hecke_mero_order g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_mero_order] THEN
  SUBGOAL_THEN
   `!(n:int) (h:complex->complex).
        eventually (\w. f w = complex_zpow (w - z) n * h w) (at z) <=>
        eventually (\w. g w = complex_zpow (w - z) n * h w) (at z)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the exponent, and the basic evaluations.                    *)
(* ------------------------------------------------------------------------- *)

(* Internal: two factorizations at z with exponents m < n cannot agree on a  *)
(* punctured neighbourhood when the first cofactor does not vanish at z.     *)

let ERH_HECKE_MERO_EXPONENT_LT = prove
 (`!(h1:complex->complex) h2 z (m:int) n.
        h1 analytic_on {z} /\ ~(h1 z = Cx(&0)) /\ h2 analytic_on {z} /\
        eventually (\w. complex_zpow (w - z) m * h1 w =
                        complex_zpow (w - z) n * h2 w) (at z) /\
        m < n
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. 1 <= k /\ n - m:int = &k` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(n - m)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\w:complex. ~(w = z)) (at z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\w. (h1:complex->complex) w = (w - z) pow k * h2 w) (at z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `eventually (\w:complex. ~(w = z)) (at z)` THEN
    UNDISCH_TAC `eventually (\w. complex_zpow (w - z) m * (h1:complex->complex) w =
                        complex_zpow (w - z) n * h2 w) (at z)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `complex_zpow (w - z) n = complex_zpow (w - z) m * (w - z) pow k`
    SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[COMPLEX_ZPOW_NUM; COMPLEX_ZPOW_ADD; COMPLEX_SUB_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `h1:complex->complex`)) (concl th))) THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(a = Cx(&0)) ==> a * x = (a * b) * c ==> x = b * c`) THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_EQ_0; COMPLEX_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `((h1:complex->complex) --> h1 z) (at z) /\
                ((\w. (w - z) pow k * (h2:complex->complex) w) --> Cx(&0)) (at z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[CONTINUOUS_AT; COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
        ANALYTIC_ON_IMP_DIFFERENTIABLE_AT];
      SUBGOAL_THEN `(\w. (w - z) pow k * (h2:complex->complex) w) continuous at z`
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[CONTINUOUS_COMPLEX_POW; CONTINUOUS_SUB; CONTINUOUS_AT_ID; CONTINUOUS_CONST];
          ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; ANALYTIC_ON_IMP_DIFFERENTIABLE_AT]];
        ASM_SIMP_TAC[CONTINUOUS_AT; COMPLEX_SUB_REFL; COMPLEX_POW_ZERO;
          ARITH_RULE `1 <= k ==> ~(k = 0)`; COMPLEX_MUL_LZERO]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIM_TRANSFORM_EVENTUALLY; LIM_UNIQUE; TRIVIAL_LIMIT_AT]);;

let ERH_HECKE_MERO_ORDER_UNIQUE = prove
 (`!(f:complex->complex) z (n:int) h.
        h analytic_on {z} /\ ~(h z = Cx(&0)) /\
        eventually (\w. f w = complex_zpow (w - z) n * h w) (at z)
        ==> erh_hecke_mero_order f z = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_mero_order] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `m:int` THEN REWRITE_TAC[] THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `eventually (\w. complex_zpow (w - z) m * (g:complex->complex) w =
                    complex_zpow (w - z) n * h w) (at z) /\
    eventually (\w. complex_zpow (w - z) n * (h:complex->complex) w =
                    complex_zpow (w - z) m * g w) (at z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    UNDISCH_TAC
     `eventually (\w. (f:complex->complex) w = complex_zpow (w - z) n * h w)
                 (at z)` THEN
    UNDISCH_TAC
     `eventually (\w. (f:complex->complex) w = complex_zpow (w - z) m * g w)
                 (at z)` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  ASM_SMT_TAC[ERH_HECKE_MERO_EXPONENT_LT]);;

let ERH_HECKE_MERO_ORDER_ANALYTIC = prove
 (`!(f:complex->complex) z.
        f analytic_on {z} /\ ~(f z = Cx(&0))
        ==> erh_hecke_mero_order f z = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
  EXISTS_TAC `f:complex->complex` THEN
  ASM_REWRITE_TAC[COMPLEX_ZPOW_0; COMPLEX_MUL_LID; EVENTUALLY_TRUE]);;

let ERH_HECKE_MERO_ORDER_SIMPLE_POLE = prove
 (`!(f:complex->complex) z h.
        h analytic_on {z} /\ ~(h z = Cx(&0)) /\
        eventually (\w. f w = h w / (w - z)) (at z)
        ==> erh_hecke_mero_order f z = --(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
  ASM_SMT_TAC[COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_1; EVENTUALLY_MONO; complex_div; COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Analytic functions are in normal form.                                    *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MERO_NF_ANALYTIC = prove
 (`!(f:complex->complex) z. f analytic_on {z} ==> erh_hecke_mero_nf f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[erh_hecke_mero_nf] THEN
  ASM_CASES_TAC `!w. w IN ball(z:complex,e) ==> f w = Cx(&0)` THENL
   [DISJ1_TAC THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
  ASM_CASES_TAC `(f:complex->complex) z = Cx(&0)` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`&0:int`; `f:complex->complex`; `e:real`] THEN
    ASM_REWRITE_TAC[COMPLEX_ZPOW_0; COMPLEX_MUL_LID; analytic_on; IN_SING] THEN
    ASM_MESON_TAC[]] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ball(z:complex,e)`; `z:complex`]
    HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT) THEN
  ASM_SMT_TAC[OPEN_BALL; CONNECTED_BALL; CENTRE_IN_BALL; COMPLEX_ZPOW_NUM; analytic_on]);;

(* ------------------------------------------------------------------------- *)
(* A function analytic off a with a simple pole at a in normal form has an   *)
(* entire pole-removed version, nonzero at a (used for the Dedekind zeta     *)
(* continuation).                                                            *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MERO_SIMPLE_POLE_REMOVE = prove
 (`!(L:complex->complex) a.
        (!z. ~(z = a) ==> L analytic_on {z}) /\
        erh_hecke_mero_nf L a /\
        erh_hecke_mero_order L a = --(&1) /\
        ~(eventually (\w. L w = Cx(&0)) (at a))
        ==> ?g. g holomorphic_on (:complex) /\ ~(g a = Cx(&0)) /\
                !s. ~(s = a) ==> g s = (s - a) * L s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `n = --(&1):int` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
    ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  EXISTS_TAC `\s. if s = a then (h:complex->complex) a else (s - a) * L s` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SIMP_TAC[GSYM ANALYTIC_ON_OPEN; OPEN_UNIV] THEN
  GEN_REWRITE_TAC I [ANALYTIC_ON_ANALYTIC_AT] THEN
  REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z:complex = a` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `(h:complex->complex) analytic_on {a}` THEN
    REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min e r:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN EXISTS_TAC `h:complex->complex` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
      STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[IN_BALL; COMPLEX_ZPOW_NEG; COMPLEX_ZPOW_1] THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `~(w:complex = a)` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL]];
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
      check (can (find_term ((=) `analytic_on`)) o concl)) THEN
    ASM_REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min e (dist(z:complex,a))` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; GSYM DIST_NZ] THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `\s. (s - a) * (L:complex->complex) s` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_BALL];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL]]]]);;

(* ------------------------------------------------------------------------- *)
(* Order zero in normal form, the value at the point.                        *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MERO_ORDER_EQ_0 = prove
 (`!(f:complex->complex) z.
        erh_hecke_mero_nf f z /\ ~(eventually (\w. f w = Cx(&0)) (at z))
        ==> (erh_hecke_mero_order f z = &0 <=> ~(f z = Cx(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN STRIP_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_hecke_mero_order f z = n` SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
    ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  ASM_SMT_TAC[CENTRE_IN_BALL; COMPLEX_SUB_REFL; COMPLEX_ZPOW_ZERO; COMPLEX_MUL_LID;
    COMPLEX_MUL_LZERO]);;

let ERH_HECKE_MERO_NF_ORDER_ANALYTIC = prove
 (`!(f:complex->complex) z.
        erh_hecke_mero_nf f z /\ &0 <= erh_hecke_mero_order f z
        ==> f analytic_on {z}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_SMT_TAC[HOLOMORPHIC_TRANSFORM; HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_hecke_mero_order f z = n` SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_ORDER_UNIQUE THEN
    ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `(h:complex->complex) analytic_on {z}` THEN
  REWRITE_TAC[analytic_on; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min e r:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `\w. (w - z) pow (num_of_int n) * (h:complex->complex) w` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_BALL; complex_zpow];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; IN_BALL]]]);;

(* A function analytic off one point a and nonzero at some b <> a vanishes  *)
(* on no punctured neighbourhood (identity theorem on C minus {a}).          *)

let ERH_HECKE_MERO_NOT_EVENTUALLY_ZERO = prove
 (`!(L:complex->complex) a b z.
        (!w. ~(w = a) ==> L analytic_on {w}) /\ ~(b = a) /\ ~(L b = Cx(&0))
        ==> ~(eventually (\w. L w = Cx(&0)) (at z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?z0:complex. ~(z0 = a) /\ &0 < dist(z0,z) /\ dist(z0,z) < d`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `z + Cx(d / &2) = a` THENL
     [EXISTS_TAC `z + Cx(d / &4)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[dist; COMPLEX_EQ_ADD_LCANCEL; CX_INJ;
                  COMPLEX_RING `(z + x) - z:complex = x`; COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `z + Cx(d / &2)` THEN
      ASM_REWRITE_TAC[dist; COMPLEX_RING `(z + x) - z:complex = x`;
                      COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `e0 = min (dist(z0:complex,a)) (min (dist(z0,z)) (d - dist(z0,z)))` THEN
  SUBGOAL_THEN `&0 < e0` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIST_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:complex->complex`; `(:complex) DIFF {a}`;
                 `ball(z0:complex,e0)`; `z0:complex`] ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; NOT_IMP; NOT_FORALL_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING];
    ASM_SIMP_TAC[CONNECTED_PUNCTURED_UNIVERSE; DIMINDEX_2; LE_REFL];
    ASM_SMT_TAC[ANALYTIC_ON_OPEN; OPEN_DIFF; OPEN_UNIV; CLOSED_SING; ANALYTIC_ON_ANALYTIC_AT];
    ASM_SMT_TAC[IN_BALL];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LIMPT_OF_OPEN THEN ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL];
    REWRITE_TAC[IN_BALL] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `dist(z0:complex,w) < e0` THEN EXPAND_TAC "e0" THEN
    REWRITE_TAC[REAL_LT_MIN] THEN
    UNDISCH_TAC `&0 < dist(z0:complex,z)` THEN
    UNDISCH_TAC `dist(z0:complex,z) < d` THEN CONV_TAC NORM_ARITH;
    EXISTS_TAC `b:complex` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary: punctured germs, continuity and cancellation of zpow factors,  *)
(* the factorization of a normal form with the order as exponent.            *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_MERO_EVENTUALLY_BALL = prove
 (`!(P:complex->bool) z r.
        &0 < r /\ (!w. w IN ball(z,r) ==> P w) ==> eventually P (at z)`,
  ASM_SMT_TAC[EVENTUALLY_AT; IN_BALL; DIST_SYM]);;

let ERH_HECKE_MERO_CONTINUOUS_EVENTUALLY_EQ = prove
 (`!(h:complex->complex) k z.
        h continuous (at z) /\ k continuous (at z) /\
        eventually (\w. h w = k w) (at z)
        ==> h z = k z`,
  ASM_SMT_TAC[CONTINUOUS_AT; LIM_UNIQUE; TRIVIAL_LIMIT_AT; LIM_TRANSFORM_EVENTUALLY]);;

let ERH_HECKE_MERO_EVENTUALLY_CANCEL = prove
 (`!(h:complex->complex) k z n.
        eventually (\w. complex_zpow (w - z) n * h w =
                        complex_zpow (w - z) n * k w) (at z)
        ==> eventually (\w. h w = k w) (at z)`,
  ASM_SMT_TAC[EVENTUALLY_AT; COMPLEX_EQ_MUL_LCANCEL; COMPLEX_ZPOW_EQ_0; COMPLEX_SUB_0]);;

let ERH_HECKE_MERO_ANALYTIC_CONTINUOUS = prove
 (`!(h:complex->complex) z. h analytic_on {z} ==> h continuous (at z)`,
  ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; ANALYTIC_ON_IMP_DIFFERENTIABLE_AT]);;

let ERH_HECKE_MERO_NF_FACTOR = prove
 (`!(f:complex->complex) z.
        erh_hecke_mero_nf f z /\ ~(eventually (\w. f w = Cx(&0)) (at z))
        ==> ?h r. h analytic_on {z} /\ ~(h z = Cx(&0)) /\ &0 < r /\
                  !w. w IN ball(z,r)
                      ==> f w = complex_zpow (w - z) (erh_hecke_mero_order f z) *
                                h w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  ASM_SMT_TAC[ERH_HECKE_MERO_EVENTUALLY_BALL; ERH_HECKE_MERO_ORDER_UNIQUE]);;

let ERH_HECKE_MERO_NF_EVENTUALLY_ZERO = prove
 (`!(f:complex->complex) z.
        erh_hecke_mero_nf f z /\ eventually (\w. f w = Cx(&0)) (at z)
        ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_hecke_mero_nf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\w. (h:complex->complex) w = (\w. Cx(&0)) w) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_EVENTUALLY_CANCEL THEN EXISTS_TAC `n:int` THEN
    UNDISCH_TAC `eventually (\w. (f:complex->complex) w = Cx(&0)) (at z)` THEN
    SUBGOAL_THEN `eventually (\w. (f:complex->complex) w =
                                  complex_zpow (w - z) n * h w) (at z)` MP_TAC THENL
     [ASM_SMT_TAC[ERH_HECKE_MERO_EVENTUALLY_BALL];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:complex->complex`; `\w:complex. Cx(&0)`; `z:complex`]
    ERH_HECKE_MERO_CONTINUOUS_EVENTUALLY_EQ) THEN
  ASM_SIMP_TAC[ERH_HECKE_MERO_ANALYTIC_CONTINUOUS; CONTINUOUS_CONST]);;

let ERH_HECKE_MERO_NF_EVAL = prove
 (`!(f:complex->complex) g z.
        erh_hecke_mero_nf f z /\ erh_hecke_mero_nf g z /\
        eventually (\w. f w = g w) (at z)
        ==> f z = g z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `eventually (\w. (f:complex->complex) w = Cx(&0)) (at z)` THENL
   [ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO;
     ERH_HECKE_MERO_NF_EVENTUALLY_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eventually (\w. (g:complex->complex) w = Cx(&0)) (at z))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AND; EVENTUALLY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN `erh_hecke_mero_order g z = erh_hecke_mero_order f z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_MERO_ORDER_EVENTUALLY_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `z:complex`] ERH_HECKE_MERO_NF_FACTOR) THEN
  MP_TAC(SPEC_ALL ERH_HECKE_MERO_NF_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = erh_hecke_mero_order f z` THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:complex->complex` (X_CHOOSE_THEN `s:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h:complex->complex) z = k z` ASSUME_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_MERO_CONTINUOUS_EVENTUALLY_EQ THEN ASM_SIMP_TAC[ERH_HECKE_MERO_ANALYTIC_CONTINUOUS] THEN
    MATCH_MP_TAC ERH_HECKE_MERO_EVENTUALLY_CANCEL THEN EXISTS_TAC `n:int` THEN
    UNDISCH_TAC `eventually (\w. (f:complex->complex) w = g w) (at z)` THEN
    SUBGOAL_THEN `eventually (\w. (f:complex->complex) w =
                     complex_zpow (w - z) n * h w) (at z) /\
                  eventually (\w. (g:complex->complex) w =
                     complex_zpow (w - z) n * k w) (at z)` MP_TAC THENL
     [ASM_SMT_TAC[ERH_HECKE_MERO_EVENTUALLY_BALL];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CENTRE_IN_BALL]);;
