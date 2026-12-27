(* ========================================================================= *)
(* Shift of the line integral at Re z = 2 over a fixed finite rectangle      *)
(* [a,2] x [-H,H] (the residue theorem of RH/rh_rectangle.ml), with the      *)
(* edge and tail estimates, giving the pure Gaussian explicit formula as a   *)
(* lower bound (RH_PRIMES_GAUSSIAN_GOOD_BOX_LOWER).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The rectangle with its poles is the predicate                          *)
(*    rh_primes_gaussian_good_box D r S delta c a H, with FINITE S as a      *)
(*    conjunct.                                                              *)
(*  - The residue hypothesis at a pole z is                                  *)
(*    ((\s. (s - z) * D s) --> r z) (at z).                                  *)
(*  - The finite prime set s of RH_PRIMES_GAUSSIAN_GOOD_BOX_LOWER is a       *)
(*    FINITE subset of the primes, and the constant C is chosen before tt,   *)
(*    t and s.                                                               *)
(*  - The edge and tail estimates are RH_PRIMES_GAUSSIAN_EDGE_INTEGRAL,      *)
(*    RH_PRIMES_GAUSSIAN_KERNEL_EDGE and RH_PRIMES_GAUSSIAN_TAIL_BOUND; the  *)
(*    bound for D on the edges uses compactness of the rectangle boundary    *)
(*    (RH_PRIMES_GAUSSIAN_GOOD_BOX_BOUND).                                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_rectangle.ml";;
needs "RH/rh_primes_gaussian_mellin.ml";;
needs "RH/rh_primes_gaussian_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rectangle [a,2] x [-H,H] with its poles.                              *)
(* ------------------------------------------------------------------------- *)

let rh_primes_gaussian_good_box = new_definition
 `rh_primes_gaussian_good_box (D:complex->complex) (r:complex->complex)
                              (S:complex->bool) (delta:real) (c:real)
                              (a:real) (H:real) <=>
        FINITE S /\
        &1 / &2 <= a /\ a <= &1 / &2 + delta /\ a < &2 /\ &0 < H /\
        &32 <= c * H pow 2 /\
        (!z. z IN S ==> a < Re z /\ Re z < &2 /\ --H < Im z /\ Im z < H) /\
        (!z. a <= Re z /\ Re z <= &2 /\ --H <= Im z /\ Im z <= H /\ ~(z IN S)
             ==> D complex_differentiable at z) /\
        (!z. z IN S ==> ((\s. (s - z) * D s) --> r z) (at z))`;;

let RH_PRIMES_GAUSSIAN_GOOD_BOX_EVAL = prove
 (`!D r S delta c a H v t.
        rh_primes_gaussian_good_box D r S delta c a H
        ==> ((\z. D z * rh_primes_gaussian_kernel v t z) has_path_integral
             (Cx(&2) * Cx pi * ii *
              vsum S (\z. r z * rh_primes_gaussian_kernel v t z)))
            (rh_rectangle_path a (&2) (--H) H)`,
  REWRITE_TAC[rh_primes_gaussian_good_box] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_RECTANGLE_RESIDUES THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_MUL_AT; ETA_AX;
      RH_PRIMES_GAUSSIAN_KERNEL_DIFFERENTIABLE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
    ASM_SIMP_TAC[ETA_AX; GSYM CONTINUOUS_AT; RH_PRIMES_GAUSSIAN_KERNEL_CONTINUOUS]]);;

(* ------------------------------------------------------------------------- *)
(* The edges of the rectangle and a bound for D on them.                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_RECTANGLE_EDGES = prove
 (`!a b c d.
        a <= b /\ c <= d
        ==> segment[Cx a + ii * Cx c,Cx b + ii * Cx c] UNION
            segment[Cx b + ii * Cx c,Cx b + ii * Cx d] UNION
            segment[Cx b + ii * Cx d,Cx a + ii * Cx d] UNION
            segment[Cx a + ii * Cx d,Cx a + ii * Cx c] =
            path_image(rh_rectangle_path a b c d)`,
  ASM_SIMP_TAC[rh_rectangle_path; PATH_IMAGE_JOIN; PATHSTART_JOIN; PATHFINISH_LINEPATH;
    PATHSTART_LINEPATH; PATH_IMAGE_LINEPATH]);;

let RH_PRIMES_GAUSSIAN_GOOD_BOX_BOUND = prove
 (`!D r S delta c a H.
        rh_primes_gaussian_good_box D r S delta c a H
        ==> ?M. &0 <= M /\
                !z. z IN path_image(rh_rectangle_path a (&2) (--H) H)
                    ==> D continuous at z /\ norm(D z) <= M`,
  REWRITE_TAC[rh_primes_gaussian_good_box] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `&2`; `--H:real`; `H:real`] RH_RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN path_image(rh_rectangle_path a (&2) (--H) H)
        ==> (D:complex->complex) continuous at z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; IN_INTERVAL_CX_II];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D:complex->complex`;
                 `path_image(rh_rectangle_path a (&2) (--H) H)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_SIMP_TAC[COMPACT_PATH_IMAGE; VALID_PATH_IMP_PATH;
               CONTINUOUS_AT_IMP_CONTINUOUS_ON] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Splitting the full line integral at height H.                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_LINE_SPLIT = prove
 (`!(f:real^1->complex) H.
        f integrable_on (:real^1)
        ==> f integrable_on interval[lift(--H),lift H] /\
            (\y. if y IN interval[lift(--H),lift H] then Cx(&0) else f y)
            integrable_on (:real^1) /\
            integral (:real^1) f =
            integral (interval[lift(--H),lift H]) f +
            integral (:real^1)
              (\y. if y IN interval[lift(--H),lift H] then Cx(&0) else f y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:real^1->complex) integrable_on interval[lift(--H),lift H]`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRABLE_ON_SUBINTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. if y IN interval[lift(--H),lift H] then (f:real^1->complex) y
         else Cx(&0)) integrable_on (:real^1)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRABLE_RESTRICT_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. if y IN interval[lift(--H),lift H] then Cx(&0)
         else (f:real^1->complex) y) =
    (\y. f y - (if y IN interval[lift(--H),lift H] then f y else Cx(&0)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRABLE_SUB; INTEGRAL_SUB; GSYM COMPLEX_VEC_0;
    INTEGRAL_RESTRICT_UNIV] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The tails of the line integral above height H.                            *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_TAIL_BOUND = prove
 (`!D w delta c tt t H.
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))) /\
        rh_primes_gaussian_window delta c tt t /\ &0 < H /\ &32 <= c * H pow 2
        ==> norm(integral (:real^1)
                  (\y. if y IN interval[lift(--H),lift H] then Cx(&0)
                       else D(Cx(&2) + ii * Cx(drop y)) *
                            rh_primes_gaussian_kernel (c * tt) t
                              (Cx(&2) + ii * Cx(drop y)))) <=
            rh_primes_gaussian_mass_two w * rh_primes_gaussian_err delta tt *
            sqrt(&2 * pi)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_gaussian_window]) THEN
  MP_TAC(SPECL [`D:complex->complex`; `w:num->real`; `c * tt:real`; `t:real`]
    RH_PRIMES_GAUSSIAN_HAS_SUM_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o CONJUNCT1) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE o SPEC `H:real` o
    MATCH_MP RH_PRIMES_GAUSSIAN_LINE_SPLIT) THEN
  SUBGOAL_THEN `pi / (&1 / &2) = &2 * pi` (SUBST1_TAC o SYM) THENL
   [CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MP_TAC(SPEC `&1 / &2` RH_PRIMES_GAUSSIAN_HAS_INTEGRAL_GAUSSIAN) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_primes_gaussian_mass_two w *
                            rh_primes_gaussian_err delta tt` o
    MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM REAL_MUL_ASSOC] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `drop` o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE); ALL_TAC] THEN
  X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_0; REAL_LE_MUL; RH_PRIMES_GAUSSIAN_ERR_NONNEG;
      REAL_EXP_POS_LE; RH_PRIMES_GAUSSIAN_MASS_TWO_NONNEG];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRIMES_GAUSSIAN_AT_TWO_BOUND THEN ASM_REWRITE_TAC[RE_ADD; RE_CX;
      RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--(&1 / &2 * x) = --(&1 / &2) * x`] THEN
  MP_TAC(SPECL [`delta:real`; `c:real`; `tt:real`; `t:real`;
                `Cx(&2) + ii * Cx(drop y)`] RH_PRIMES_GAUSSIAN_WINDOW_HIGH) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; IM_ADD; IM_MUL_II; REAL_ADD_LID;
    REAL_NEG_0; REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(y IN interval[lift(--H),lift H])` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DE_MORGAN_THM; REAL_NOT_LE] THEN
    STRIP_TAC THENL
     [MP_TAC(SPECL [`2`; `H:real`; `--drop y`] REAL_POW_LT2);
      MP_TAC(SPECL [`2`; `H:real`; `drop y`] REAL_POW_LT2)] THEN
    ASM_REWRITE_TAC[REAL_POW_NEG; ARITH] THEN
    (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
    MP_TAC(SPECL [`c:real`; `H pow 2`; `drop y pow 2`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel on the three pole-free edges of the rectangle.                 *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_KERNEL_EDGE = prove
 (`!delta c tt t a H z.
        rh_primes_gaussian_window delta c tt t /\
        &1 / &2 <= a /\ a <= &1 / &2 + delta /\ &32 <= c * H pow 2 /\
        a <= Re z /\ Re z <= &2 /\ (Re z = a \/ abs(Im z) = H)
        ==> norm(rh_primes_gaussian_kernel (c * tt) t z) <=
            rh_primes_gaussian_err delta tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_WINDOW_LEFT];
    MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_WINDOW_HIGH) THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= e ==> n <= y ==> n <= e`) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; RH_PRIMES_GAUSSIAN_ERR_NONNEG; REAL_EXP_0;
      REAL_EXP_MONO_LE; REAL_LE_POW_2]]);;

let RH_PRIMES_GAUSSIAN_EDGE_INTEGRAL = prove
 (`!D K M E p q.
        &0 <= M /\ &0 <= E /\
        (!z. K continuous at z) /\
        (!z. z IN segment[p,q]
             ==> D continuous at z /\ norm(D z) <= M /\ norm(K z) <= E)
        ==> ((\z. D z * K z) has_path_integral
             path_integral (linepath(p,q)) (\z. D z * K z)) (linepath(p,q)) /\
            norm(path_integral (linepath(p,q)) (\z. D z * K z)) <=
            (M * E) * norm(q - p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. (D:complex->complex) z * K z) has_path_integral
     path_integral (linepath(p,q)) (\z. D z * K z)) (linepath(p,q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_PATH_INTEGRAL_INTEGRAL; PATH_INTEGRABLE_CONTINUOUS_LINEPATH;
     CONTINUOUS_AT_IMP_CONTINUOUS_ON; CONTINUOUS_COMPLEX_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[HAS_PATH_INTEGRAL_BOUND_LINEPATH; REAL_LE_MUL; COMPLEX_NORM_MUL;
              REAL_LE_MUL2; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The finite-height contour shift.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_SHIFT_ALGEBRA = prove
 (`!sg i1 i2 i3 i4 G B1 B4 BG.
        i1 + ii * i2 + i3 + i4 = Cx(&2) * Cx pi * ii * sg /\
        norm i1 <= B1 /\ norm i3 <= B1 /\ norm i4 <= B4 /\ norm G <= BG
        ==> norm(sg - (i2 + G) / Cx(&2 * pi)) <= (BG + &2 * B1 + B4) / (&2 * pi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sg - (i2 + G) / Cx(&2 * pi) =
                --(ii * (i1 + i3 + i4) + G) / Cx(&2 * pi)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `i1 + ii * i2 + i3 + i4 = Cx(&2) * Cx pi * ii * sg` THEN
    REWRITE_TAC[CX_MUL] THEN MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[COMPLEX_NORM_DIV; NORM_NEG; COMPLEX_NORM_CX;
    REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`;
    REAL_LE_DIV2_EQ] THEN
  ASM_SMT_TAC[NORM_TRIANGLE; COMPLEX_NORM_MUL; COMPLEX_NORM_II]);;

let RH_PRIMES_GAUSSIAN_GOOD_BOX_SHIFT = prove
 (`!D w r S delta c a H.
        rh_primes_gaussian_good_box D r S delta c a H /\
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p)))
        ==> ?C. !tt t.
                rh_primes_gaussian_window delta c tt t
                ==> norm(vsum S (\z. r z * rh_primes_gaussian_kernel (c * tt) t z) -
                         rh_primes_gaussian_vertical
                           (\z. D z * rh_primes_gaussian_kernel (c * tt) t z)) <=
                    C * rh_primes_gaussian_err delta tt`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC o
    MATCH_MP RH_PRIMES_GAUSSIAN_GOOD_BOX_BOUND) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_primes_gaussian_good_box]) THEN
  EXISTS_TAC `(rh_primes_gaussian_mass_two w * sqrt(&2 * pi) +
               M * (&2 * (&2 - a) + &2 * H)) / (&2 * pi)` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  MP_TAC(SPECL [`a:real`; `&2`; `--H:real`; `H:real`]
    RH_PRIMES_GAUSSIAN_RECTANGLE_EDGES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_ERR_NONNEG) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. segment[p,q] SUBSET path_image(rh_rectangle_path a (&2) (--H) H) /\
          (!z. z IN segment[p,q] ==> Re z = a \/ abs(Im z) = H)
          ==> ?i. ((\z. D z * rh_primes_gaussian_kernel (c * tt) t z)
                   has_path_integral i) (linepath(p,q)) /\
                  norm i <= (M * rh_primes_gaussian_err delta tt) * norm(q - p)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `path_integral (linepath(p,q))
                 (\z. D z * rh_primes_gaussian_kernel (c * tt) t z)` THEN
    MATCH_MP_TAC RH_PRIMES_GAUSSIAN_EDGE_INTEGRAL THEN
    ASM_REWRITE_TAC[ETA_AX; RH_PRIMES_GAUSSIAN_KERNEL_CONTINUOUS] THEN
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_KERNEL_EDGE; RH_RECTANGLE_PATH; IN_INTERVAL_CX_II];
    ALL_TAC] THEN
  MAP_EVERY (fun (p,q,i) ->
    FIRST_ASSUM(MP_TAC o SPECL [p; q]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN i STRIP_ASSUME_TAC)])
   [`Cx a + ii * Cx(--H)`,`Cx(&2) + ii * Cx(--H)`,`i1:complex`;
    `Cx(&2) + ii * Cx H`,`Cx a + ii * Cx H`,`i3:complex`;
    `Cx a + ii * Cx H`,`Cx a + ii * Cx(--H)`,`i4:complex`] THEN
  SUBGOAL_THEN
   `norm((Cx(&2) + ii * Cx(--H)) - (Cx a + ii * Cx(--H))) = &2 - a /\
    norm((Cx a + ii * Cx H) - (Cx(&2) + ii * Cx H)) = &2 - a /\
    norm((Cx a + ii * Cx(--H)) - (Cx a + ii * Cx H)) = &2 * H`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[COMPLEX_RING `(x + y) - (z + y) = x - z:complex`;
      COMPLEX_RING `(x + ii * y) - (x + ii * z) = ii * (y - z)`; GSYM CX_SUB;
      COMPLEX_NORM_MUL; COMPLEX_NORM_II; COMPLEX_NORM_CX; REAL_MUL_LID] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:complex->complex`; `w:num->real`; `c * tt:real`; `t:real`]
    RH_PRIMES_GAUSSIAN_HAS_SUM_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o CONJUNCT1) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE o SPEC `H:real` o
    MATCH_MP RH_PRIMES_GAUSSIAN_LINE_SPLIT) THEN
  MP_TAC(ISPECL
   [`\z. D z * rh_primes_gaussian_kernel (c * tt) t z`; `&2`; `--H:real`; `H:real`;
    `integral (interval[lift(--H),lift H])
       (\y. D(Cx(&2) + ii * Cx(drop y)) *
            rh_primes_gaussian_kernel (c * tt) t (Cx(&2) + ii * Cx(drop y)))`]
   HAS_PATH_INTEGRAL_VERTICAL_LINEPATH) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_INTEGRAL_INTEGRAL];
    DISCH_TAC] THEN
  ABBREV_TAC `I2 = integral (interval[lift(--H),lift H])
       (\y. D(Cx(&2) + ii * Cx(drop y)) *
            rh_primes_gaussian_kernel (c * tt) t (Cx(&2) + ii * Cx(drop y)))` THEN
  ABBREV_TAC `G = integral (:real^1)
      (\y. if y IN interval[lift(--H),lift H] then Cx(&0)
           else D(Cx(&2) + ii * Cx(drop y)) *
                rh_primes_gaussian_kernel (c * tt) t (Cx(&2) + ii * Cx(drop y)))` THEN
  SUBGOAL_THEN
   `i1 + ii * I2 + i3 + i4 =
    Cx(&2) * Cx pi * ii *
    vsum S (\z. r z * rh_primes_gaussian_kernel (c * tt) t z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    EXISTS_TAC `\z. D z * rh_primes_gaussian_kernel (c * tt) t z` THEN
    EXISTS_TAC `rh_rectangle_path a (&2) (--H) H` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_RECTANGLE_HAS_PATH_INTEGRAL_JOIN THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RH_PRIMES_GAUSSIAN_GOOD_BOX_EVAL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_primes_gaussian_vertical] THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_TAIL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(rh_primes_gaussian_mass_two w * rh_primes_gaussian_err
    delta tt * sqrt(&2 * pi) + &2 * ((M * rh_primes_gaussian_err delta tt) * (&2 - a))
    + (M * rh_primes_gaussian_err delta tt) * (&2 * H)) / (&2 * pi)` THEN
  ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_SHIFT_ALGEBRA]);;

(* ------------------------------------------------------------------------- *)
(* The pure Gaussian explicit formula, lower bound.                          *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_GOOD_BOX_LOWER = prove
 (`!D w r S delta c a H.
        rh_primes_gaussian_good_box D r S delta c a H /\
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p)))
        ==> ?C. !tt t s.
                rh_primes_gaussian_window delta c tt t /\
                FINITE s /\ s SUBSET {p | prime p} /\
                (!p. prime p /\ ~(p IN s)
                     ==> delta * tt / &20000 <= abs(log(&p) - t))
                ==> sum S (\z. Re(r z * rh_primes_gaussian_kernel (c * tt) t z)) <=
                    sum s (\p. w p *
                               rh_primes_gaussian_density (c * tt) (log(&p) - t)) +
                    C * rh_primes_gaussian_err delta tt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_GOOD_BOX_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `rh_primes_gaussian_mass_two w + C` THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_PRIMES_GAUSSIAN_WINDOW_BASIC) THEN
  MP_TAC(SPECL [`D:complex->complex`; `w:num->real`; `c * tt:real`; `t:real`;
                `rh_primes_gaussian_err delta tt`; `s:num->bool`]
    RH_PRIMES_GAUSSIAN_VERTICAL_LE) THEN
  ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_ERR_NONNEG; RH_PRIMES_GAUSSIAN_DENSITY_TAIL;
              rh_primes_gaussian_good_box; RE_VSUM; COMPLEX_NORM_GE_RE_IM; RE_SUB]);;
