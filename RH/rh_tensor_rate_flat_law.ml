(* ========================================================================= *)
(* The flat diagonal theorem. Widths of finite sets of a configuration       *)
(* (rh_tensor_rate_rates_wid) are monotone and intersecting submodular       *)
(* (RH_TENSOR_RATE_RATES_WID_MONO, RH_TENSOR_RATE_RATES_WID_SUBMODULAR), and *)
(* on a convex isometric patch of the plane they satisfy the diagonal price  *)
(* laws (RH_TENSOR_RATE_RATES_WID_LAWS), hence equal the normalized Gaussian *)
(* mean width: the flat law, RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY.     *)
(*                                                                           *)
(*   rh_tensor_rate_rates_wid k p f s    the width of the finite set s of    *)
(*                                       the configuration f                 *)
(*   RH_TENSOR_RATE_RATES_WID_EQ, _RATES_WID_MONO                            *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_basic.ml, RH/rh_tensor_rate_patch.ml,     *)
(* RH/oai_linear_algebra_spectral_books_flat_law.ml).                        *)
(* - A rate system is rh_tensor_rate_is_rates k (:S) p; the configuration is *)
(*   a map f:E->S of any type E, s a finite set s:E->bool, and               *)
(*   rh_tensor_rate_rates_wid k p f s is the width over the index set s with *)
(*   the map f: rh_tensor_rate_rates_width k p s f. The value for infinite s *)
(*   is unspecified (the theorems assume FINITE).                            *)
(* - RH_TENSOR_RATE_RATES_WID_EQ: the index set is a finite set Is of any    *)
(*   type with i:B->E and IMAGE i Is = s; the composition is \x. f (i x).    *)
(*   RH_TENSOR_RATE_RATES_WID_MONO is monotonicity on finite sets.           *)
(* - Planar: OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW is for the  *)
(*   plane real^2, and the flat law is used for the plane                    *)
(*   (RH/rh_reflection_mirror_mean_width.ml). So                             *)
(*   RH_TENSOR_RATE_RATES_WID_LAWS is stated for E = real^2 and              *)
(*   RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY proves                       *)
(*   rh_tensor_rate_flat_law (:A) (:S) (:2) (dimension 2).                   *)
(* - The label copy bound is used for the big field of                       *)
(*   RH_TENSOR_RATE_RATES_BIG; it is not a hypothesis (the theorem           *)
(*   RH_TENSOR_RATE_LABEL_COPY_BOUND is cited where it is used, in           *)
(*   RH_TENSOR_RATE_RATES_COPY_COST, at the coefficient type                 *)
(*   (((real->num)->A)#((real->num)->A)->bool)). Joint convexity is not a    *)
(*   hypothesis: the proof of RH_TENSOR_RATE_RATES_WID_LAWS cites the        *)
(*   theorem RH_TENSOR_RATE_JOINT_CONVEXITY                                  *)
(*   (RH/rh_tensor_rate_convexity.ml, which this file also needs) for the    *)
(*   objects on the site sets P of pairs of points (sites real^2#real^2).    *)
(*   The triangle width law is not a hypothesis either: the proof of         *)
(*   RH_TENSOR_RATE_RATES_WID_LAWS cites the theorem                         *)
(*   RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW (Tensor/rh_tensor_rate_triangle.ml,   *)
(*   which this file needs), which states the predicate                      *)
(*   rh_tensor_rate_triangle_width_law at (A, S). Intersecting               *)
(*   submodularity and the diagonal price laws are the predicates            *)
(*   oai_linear_algebra_spectral_books_intersecting_submodular and           *)
(*   oai_linear_algebra_spectral_books_diagonal_price_laws_on.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_flat_law.ml";;
needs "RH/rh_tensor_rate_copycost.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "RH/rh_tensor_rate_mean_width.ml";;
needs "RH/rh_tensor_rate_patch.ml";;
needs "Tensor/rh_tensor_rate_spectrum.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_tensor_rate_space.ml";;
needs "RH/rh_tensor_rate_convexity.ml";;
needs "Tensor/rh_tensor_rate_triangle.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_rates_wid = new_definition
 `rh_tensor_rate_rates_wid (k:A ring) (p:(S)layout#(idx->A)->real) (f:E->S)
                           (s:E->bool) =
    rh_tensor_rate_rates_width k p s f`;;

let RH_TENSOR_RATE_FLAT_LAW_WIDTH_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Is:B->bool) (f:B->S)
    (Js:C->bool) (g:C->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE Is /\ FINITE Js /\ IMAGE f Is SUBSET IMAGE g Js
        ==> rh_tensor_rate_rates_width k p Is f <=
            rh_tensor_rate_rates_width k p Js g`,
  ASM_SMT_TAC[RH_TENSOR_RATE_RATES_BIG; rh_tensor_rate_price_lift; RH_TENSOR_RATE_PRICE_LIFT_WIDTH;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO]);;

let RH_TENSOR_RATE_RATES_WID_EQ = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:E->S) s (Is:B->bool) (i:B->E).
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE Is /\ IMAGE i Is = s
        ==> rh_tensor_rate_rates_wid k p f s =
            rh_tensor_rate_rates_width k p Is (\x. f (i x))`,
  ASM_SMT_TAC[rh_tensor_rate_rates_wid; RH_TENSOR_RATE_RATES_WIDTH_CONGR; FINITE_IMAGE; IMAGE_o;
    o_DEF]);;

let RH_TENSOR_RATE_RATES_WID_MONO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:E->S) s t.
        field k /\ rh_tensor_rate_is_rates k (:S) p /\
        FINITE t /\ s SUBSET t
        ==> rh_tensor_rate_rates_wid k p f s <= rh_tensor_rate_rates_wid k p f t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_rates_wid] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_FLAT_LAW_WIDTH_MONO THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM SET_TAC[]]);;

let RH_TENSOR_RATE_FLAT_LAW_STAMP_LABEL = prove
 (`!(k:A ring) (IA:idx->bool) (IB:idx->bool) (fa:idx->S) (fb:idx->S) (J:idx->bool).
     FINITE IA /\ ~(IA = {}) /\ FINITE IB /\ FINITE J
     ==> tr_schanuel_tensor_price_raw_obj k
           (rh_tensor_rate_stamp k (tr_tensor_layout_shared IA fa J) J
              (\j x. if x = ixfun IA (\i. j) then ring_1 k else ring_0 k) IB fb) =
         tr_schanuel_tensor_price_raw_obj k
           (tr_schanuel_tensor_price_raw_label k (ixsum IA IB) (ixcase fa fb) J)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixsum (IA:idx->bool) IB)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM]; ALL_TAC] THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel] THEN
  DISJ1_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_INTRO THEN
  EXISTS_TAC `\z. ixfun (ixsum IA IB) (ixcase (ixapp (IA:idx->bool) (ixfst z))
                                             (ixapp (IB:idx->bool) (ixsnd z)))` THEN
  EXISTS_TAC `\w. ixpair (ixfun (IA:idx->bool) (\i. ixapp (ixsum IA IB) w (ixinl i)))
                         (ixfun (IB:idx->bool) (\i. ixapp (ixsum IA IB) w (ixinr i)))` THEN
  REWRITE_TAC[rh_tensor_rate_stamp; tr_schanuel_tensor_price_raw_label;
              tr_tensor_layout_local] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IN_IXPROD;
              TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE;
     TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXCASE;
      TR_BASIC_IXINL_IN_IXSUM; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(ISPEC `IA:idx->bool` TR_BASIC_IXPI_EXT);
      MATCH_MP_TAC(ISPEC `IB:idx->bool` TR_BASIC_IXPI_EXT)] THEN
    MAP_EVERY EXISTS_TAC [`\i:idx. (J:idx->bool)`; `\i:idx. (J:idx->bool)`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXINL_IN_IXSUM;
                 TR_BASIC_IXCASE; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `ixsum (IA:idx->bool) IB` TR_BASIC_IXPI_EXT) THEN
    MAP_EVERY EXISTS_TAC [`\i:idx. (J:idx->bool)`; `\i:idx. (J:idx->bool)`] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE;
      TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `i0:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; RH_TENSOR_RATE_RESTRICTION_BOOL_MUL] THEN
    ASM_SIMP_TAC[TR_TENSOR_SHARED_APPLY] THEN TRANS_TAC EQ_TRANS `ring_sum k J (\j. if j = ixapp IA
      x i0 then if !u v. u IN ixsum IA IB /\ v IN ixsum IA IB ==> ixcase (ixapp IA x) (ixapp IB y) u
      = ixcase (ixapp IA x) (ixapp IB y) v then ring_1 k else ring_0 (k:A ring) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      REWRITE_TAC[RH_TENSOR_RATE_RESTRICTION_COND_AND] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
       [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") SUBST_ALL_TAC) THEN CONJ_TAC THENL
         [MATCH_MP_TAC(ISPEC `IA:idx->bool` TR_BASIC_IXPI_EXT);
          MATCH_MP_TAC(ISPEC `IB:idx->bool` TR_BASIC_IXPI_EXT)] THEN
        MAP_EVERY EXISTS_TAC [`\i:idx. (J:idx->bool)`; `\i:idx. (J:idx->bool)`] THEN
        ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN] THEN
        X_GEN_TAC `i:idx` THEN DISCH_TAC THENL
         [REMOVE_THEN "eq" (MP_TAC o SPECL [`ixinl (i:idx)`; `ixinl (i0:idx)`]);
          REMOVE_THEN "eq" (MP_TAC o SPECL [`ixinr (i:idx)`; `ixinl (i0:idx)`])] THEN
        ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]];
      ASM_SIMP_TAC[RING_SUM_DELTA; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST;
                   TR_TENSOR_LAYOUT_COND_01]]]);;

let RH_TENSOR_RATE_FLAT_LAW_ENUM = prove
 (`!s:E->bool. FINITE s ==> ?I (e:idx->E). FINITE I /\ IMAGE e I = s`,
  MESON_TAC[RH_TENSOR_RATE_ENTROPY_ENUM]);;

let RH_TENSOR_RATE_FLAT_LAW_IXNUMS2 = prove
 (`FINITE (ixnums 2) /\ ~(ixnums 2 = {}) /\ tr_tensor_bits (ixnums 2) = &1`,
  REWRITE_TAC[TR_TENSOR_FLAT_PROFILE_BITS_IXNUMS2;
              TR_SCHANUEL_TENSOR_PRICE_LABELS_IXNUMS2]);;

let RH_TENSOR_RATE_RATES_WID_SUBMODULAR = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:E->S).
        field k /\ rh_tensor_rate_is_rates k (:S) p
        ==> oai_linear_algebra_spectral_books_intersecting_submodular
              (rh_tensor_rate_rates_wid k p f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_intersecting_submodular] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `a:E->bool` RH_TENSOR_RATE_FLAT_LAW_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `IA:idx->bool` (X_CHOOSE_THEN `eA:idx->E` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `b:E->bool` RH_TENSOR_RATE_FLAT_LAW_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `IB:idx->bool` (X_CHOOSE_THEN `eB:idx->E` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `a INTER b:E->bool` RH_TENSOR_RATE_FLAT_LAW_ENUM) THEN
  ASM_SIMP_TAC[FINITE_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `II:idx->bool` (X_CHOOSE_THEN `eI:idx->E` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(II:idx->bool = {}) /\ ~(IA:idx->bool = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
    `tr_tensor_layout_shared (IA:idx->bool) (\x:idx. (f:E->S) ((eA:idx->E) x)) (ixnums 2)`;
    `ixnums 2`;
    `\j x. if x = ixfun (IA:idx->bool) (\i. j) then ring_1 (k:A ring) else ring_0 k`;
    `II:idx->bool`; `\x:idx. (f:E->S) ((eI:idx->E) x)`; `IB:idx->bool`; `\x:idx. (f:E->S) ((eB:idx->E) x)`]
    RH_TENSOR_RATE_RATES_COPY_COST) THEN
  ASM_REWRITE_TAC[RH_TENSOR_RATE_FLAT_LAW_IXNUMS2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?i0:idx. i0 IN IA /\ (eA:idx->E) i0 = eI (i:idx)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[rh_tensor_rate_reads; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FINITE_IXNUMS;
      TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_FLAT_LAW_STAMP_LABEL; RH_TENSOR_RATE_FLAT_LAW_IXNUMS2] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (tr_tensor_layout_shared (IA:idx->bool) (\x:idx. (f:E->S) ((eA:idx->E) x)) (ixnums 2),
       (\x. ring_sum k (ixnums 2)
              (\j. if x = ixfun IA (\i. j) then ring_1 k else ring_0 k))) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_schanuel_tensor_price_raw_label k IA (\x:idx. f (eA x)) (ixnums 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw_label] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FINITE_IXNUMS] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_SHARED_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_tensor_rate_rates_width; REAL_MUL_RID; rh_tensor_rate_rates_wid] THEN
  SUBGOAL_THEN
   `rh_tensor_rate_rates_width (k:A ring) (p:(S)layout#(idx->A)->real)
      (a UNION b) (f:E->S) =
    rh_tensor_rate_rates_width k p (ixsum IA IB)
      (ixcase (\x:idx. f ((eA:idx->E) x)) (\x:idx. f ((eB:idx->E) x))) /\
    rh_tensor_rate_rates_width k p (a INTER b) f =
    rh_tensor_rate_rates_width k p II (\x:idx. f ((eI:idx->E) x)) /\
    rh_tensor_rate_rates_width k p a f =
    rh_tensor_rate_rates_width k p IA (\x:idx. f (eA x)) /\
    rh_tensor_rate_rates_width k p b f =
    rh_tensor_rate_rates_width k p (ixsum II IB)
      (ixcase (\x:idx. f (eI x)) (\x:idx. f (eB x)))`
  (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_RATES_WIDTH_CONGR THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_INTER; TR_BASIC_FINITE_IXSUM;
               RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE;
               SET_RULE `IMAGE (\x:idx. (f:E->S) ((g:idx->E) x)) s = IMAGE f (IMAGE g s)`] THEN
  SET_TAC[]);;

let RH_TENSOR_RATE_FLAT_LAW_DIST_LINE = prove
 (`!(x:real^N) y b.
        &0 <= b /\ b <= &1
        ==> dist(x,(&1 - b) % x + b % y) = b * dist(x,y) /\
            dist((&1 - b) % x + b % y,y) = (&1 - b) * dist(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[dist] THEN
  SUBGOAL_THEN `(x:real^N) - ((&1 - b) % x + b % y) = b % (x - y) /\
                ((&1 - b) % x + b % y) - y = (&1 - b) % (x - y)`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NORM_MUL; real_abs; REAL_SUB_LE]);;

let RH_TENSOR_RATE_RATES_WID_LAWS = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (f:real^2->S) C.
        field k /\ rh_tensor_rate_is_rates k (:S) p /\ convex C /\
        (!x y. x IN C /\ y IN C ==> rh_tensor_rate_rates_d k p (f x) (f y) = dist(x,y))
        ==> oai_linear_algebra_spectral_books_diagonal_price_laws_on C
              (rh_tensor_rate_rates_wid k p f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!s:S. rh_tensor_rate_rates_d (k:A ring) (p:(S)layout#(idx->A)->real) s s = &0) /\
    (!a b:S. rh_tensor_rate_rates_width k p (:bool) (\x. if x then a else b) =
             rh_tensor_rate_rates_d k p a b)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dself") (LABEL_TAC "wpair")) THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_RATES_RULES; rh_tensor_rate_placement_rules];
    ALL_TAC] THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_diagonal_price_laws_on] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_RATES_WID_MONO];
    MATCH_MP_TAC RH_TENSOR_RATE_RATES_WID_SUBMODULAR THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[oai_linear_algebra_spectral_books_jointly_convex_price_on] THEN
  MAP_EVERY X_GEN_TAC [`P:real^2#real^2->bool`; `a:real`; `b:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (REAL_ARITH `a + b = &1 ==> a = &1 - b`)) THEN
  SUBGOAL_THEN
   `!q:real^2#real^2. q IN P
        ==> FST q IN C /\ SND q IN C /\ (&1 - b) % FST q + b % SND q IN C`
  (LABEL_TAC "PC") THENL
   [ASM_SMT_TAC[convex];
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`k:A ring`; `p:(S)layout#(idx->A)->real`;
     `tr_schanuel_tensor_price_raw_obj (k:A ring)
        (tr_schanuel_tensor_price_raw_label k (P:real^2#real^2->bool)
           (\q:real^2#real^2. q) (ixnums 2))`;
     `\q:real^2#real^2. (f:real^2->S) (FST q)`;
     `\q:real^2#real^2. if q IN P then (f:real^2->S) (SND q) else f (FST q)`;
     `\q:real^2#real^2. if q IN P then (f:real^2->S) ((&1 - b) % FST q + b % SND q)
                        else f (FST q)`;
     `b:real`]
    (REWRITE_RULE[rh_tensor_rate_joint_convexity] RH_TENSOR_RATE_JOINT_CONVEXITY)) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_FLAT_LAW_DIST_LINE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!hh:real^2#real^2->S.
      (p:(S)layout#(idx->A)->real)
        (tr_schanuel_tensor_price_obj_map (k:A ring) hh
          (tr_schanuel_tensor_price_raw_obj k
             (tr_schanuel_tensor_price_raw_label k (P:real^2#real^2->bool)
                (\q:real^2#real^2. q) (ixnums 2)))) =
      rh_tensor_rate_rates_width k p P hh`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[rh_tensor_rate_rates_width; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL; TR_BASIC_FINITE_IXNUMS; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_rates_wid] THEN
  SUBGOAL_THEN
   `rh_tensor_rate_rates_width (k:A ring) (p:(S)layout#(idx->A)->real)
      (IMAGE (\q:real^2#real^2. (&1 - b) % FST q + b % SND q) P) (f:real^2->S) =
    rh_tensor_rate_rates_width k p P
      (\q:real^2#real^2. if q IN P then f ((&1 - b) % FST q + b % SND q)
                         else f (FST q)) /\
    rh_tensor_rate_rates_width k p (IMAGE FST P) f =
    rh_tensor_rate_rates_width k p P (\q:real^2#real^2. f (FST q)) /\
    rh_tensor_rate_rates_width k p (IMAGE SND P) f =
    rh_tensor_rate_rates_width k p P
      (\q:real^2#real^2. if q IN P then f (SND q) else f (FST q))`
  (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_RATES_WIDTH_CONGR; FINITE_IMAGE; IMAGE_o; IMAGE_EQ; o_THM];
    MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_rates_wid] THEN
  TRANS_TAC EQ_TRANS `rh_tensor_rate_rates_width (k:A ring) (p:(S)layout#(idx->A)->real) (:bool)
    (\i. if i then (f:real^2->S) x else f y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_RATES_WIDTH_CONGR THEN
    ASM_REWRITE_TAC[FINITE_BOOL; FINITE_INSERT; FINITE_EMPTY; EXTENSION; IN_IMAGE; IN_UNIV;
      IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    USE_THEN "wpair" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`; `z:real^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
    `\i:num. if i = 0 then (f:real^2->S) x else if i = 1 then f y else f z`]
    (REWRITE_RULE[rh_tensor_rate_triangle_width_law] RH_TENSOR_RATE_TRIANGLE_WIDTH_LAW)) THEN
  ASM_SIMP_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
   `rh_tensor_rate_rates_wid (k:A ring) (p:(S)layout#(idx->A)->real) (f:real^2->S)
      {x,y,z} =
    rh_tensor_rate_rates_width k p {i:num | i < 3}
      (\i. if i = 0 then f x else if i = 1 then f y else f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_rates_wid] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_RATES_WIDTH_CONGR THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FINITE_NUMSEG_LT] THEN
    SUBGOAL_THEN `{i:num | i < 3} = {0, 1, 2}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
      REWRITE_TAC[IMAGE_CLAUSES; ARITH_EQ]];
    REAL_ARITH_TAC]]);;

let RH_TENSOR_RATE_FLAT_LAW_OF_JOINT_CONVEXITY = prove
 (`rh_tensor_rate_flat_law (:A) (:S) (:2)`,
  REWRITE_TAC[rh_tensor_rate_flat_law] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `J:idx->bool = {}` THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES; RH_TENSOR_RATE_W_EMPTY; RH_TENSOR_RATE_RATES_WIDTH_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `f:real^2->S`;
                 `IMAGE (g:idx->real^2) J`; `J:idx->bool`; `g:idx->real^2`]
    RH_TENSOR_RATE_RATES_WID_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_W_EQ; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_FLAT_DIAGONAL_LAW THEN
  EXISTS_TAC `C:real^2->bool` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[ETA_AX; RH_TENSOR_RATE_RATES_WID_LAWS]);;
