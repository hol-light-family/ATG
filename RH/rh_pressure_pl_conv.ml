(* ========================================================================= *)
(* Exact infimal convolution of PL functions. When f + g(-.) is bounded      *)
(* below (rh_pl_finite_conv f g), the infimal convolution of f and g is      *)
(* attained, is again PL (convex if f and g are), commutes with minima,      *)
(* rescaling and positive homogeneity, and its affine minorants split into   *)
(* affine minorants of f and g at the same site.                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_pl_basic.ml, RH/rh_pressure_pl_cvx.ml,           *)
(* RH/rh_pressure_pl_match.ml): PL functions are the type pl, evaluated by   *)
(* rh_pl_fun; rh_pl_finite_conv and the infimal convolution rh_pl_conv are   *)
(* defined in RH/rh_pressure_pl_basic.ml (rh_pl_conv by the choice           *)
(* operator); rh_pl_is_conv f g h says that h is the infimal convolution of  *)
(* f and g, attained at every point. Zero, the order, the minimum, scalar    *)
(* multiples, the two scalings, convexity and homogeneity are rh_pl_zero,    *)
(* rh_pl_le, rh_pl_inf, rh_pl_smul, rh_pl_pre_scale, rh_pl_rescale,          *)
(* rh_pl_cvx, rh_pl_homog. The pair with the site of p and the intercept a   *)
(* is rh_pair_mk (rh_pair_site p) a.                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_match.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The condition rh_pl_finite_conv.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PL_FINITE_CONV_MONO = prove
 (`!f g h k:pl.
        rh_pl_finite_conv f g /\ rh_pl_le f h /\ rh_pl_le g k
        ==> rh_pl_finite_conv h k`,
  REWRITE_TAC[rh_pl_finite_conv; rh_pl_le] THEN ASM_SMT_TAC[]);;

let RH_PL_FINITE_CONV_OF_NONNEG = prove
 (`!f g:pl.
        rh_pl_le rh_pl_zero f /\ rh_pl_le rh_pl_zero g
        ==> rh_pl_finite_conv f g`,
  REWRITE_TAC[rh_pl_finite_conv; rh_pl_le; RH_PL_ZERO_APPLY] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The predicate rh_pl_is_conv.                                              *)
(* ------------------------------------------------------------------------- *)

let rh_pl_is_conv = new_definition
 `rh_pl_is_conv (f:pl) (g:pl) (h:pl) <=>
    (!P Q. rh_pl_fun h (P + Q) <= rh_pl_fun f P + rh_pl_fun g Q) /\
    (!X. ?P Q. P + Q = X /\ rh_pl_fun h X = rh_pl_fun f P + rh_pl_fun g Q)`;;

let RH_PL_IS_CONV_OF_LE = prove
 (`!f g h:pl.
        (!P Q. rh_pl_fun h (P + Q) <= rh_pl_fun f P + rh_pl_fun g Q) /\
        (!X. ?P Q. P + Q = X /\ rh_pl_fun f P + rh_pl_fun g Q <= rh_pl_fun h X)
        ==> rh_pl_is_conv f g h`,
  REWRITE_TAC[rh_pl_is_conv] THEN ASM_SMT_TAC[]);;

let RH_PL_IS_CONV_FINITE_CONV = prove
 (`!f g h:pl. rh_pl_is_conv f g h ==> rh_pl_finite_conv f g`,
  REWRITE_TAC[rh_pl_is_conv; rh_pl_finite_conv] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `rh_pl_fun h (vec 0)` THEN ASM_SMT_TAC[VECTOR_ADD_RINV]);;

let RH_PL_IS_CONV_LE_IFF = prove
 (`!f g h k:pl.
        rh_pl_is_conv f g h
        ==> (rh_pl_le k h <=>
             !P Q. rh_pl_fun k (P + Q) <= rh_pl_fun f P + rh_pl_fun g Q)`,
  REWRITE_TAC[rh_pl_is_conv; rh_pl_le] THEN ASM_SMT_TAC[]);;

let RH_PL_IS_CONV_UNIQUE = prove
 (`!f g h k:pl. rh_pl_is_conv f g h /\ rh_pl_is_conv f g k ==> h = k`,
  ASM_SMT_TAC[RH_PL_IS_CONV_LE_IFF; rh_pl_le; RH_PL_EXT]);;

let RH_PL_IS_CONV_SYMM = prove
 (`!f g h:pl. rh_pl_is_conv f g h ==> rh_pl_is_conv g f h`,
  REWRITE_TAC[rh_pl_is_conv] THEN ASM_SMT_TAC[VECTOR_ADD_SYM]);;

let RH_PL_IS_CONV_INF_LEFT = prove
 (`!f g h k l:pl.
        rh_pl_is_conv f h k /\ rh_pl_is_conv g h l
        ==> rh_pl_is_conv (rh_pl_inf f g) h (rh_pl_inf k l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_IS_CONV_OF_LE THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_pl_is_conv]) THEN
  REWRITE_TAC[RH_PL_INF_APPLY] THEN ASM_SMT_TAC[]);;

let RH_PL_IS_CONV_INF_RIGHT = prove
 (`!f g h k l:pl.
        rh_pl_is_conv h f k /\ rh_pl_is_conv h g l
        ==> rh_pl_is_conv h (rh_pl_inf f g) (rh_pl_inf k l)`,
  MESON_TAC[RH_PL_IS_CONV_SYMM; RH_PL_IS_CONV_INF_LEFT]);;

(* ------------------------------------------------------------------------- *)
(* Existence and attainment.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_PL_CONV_SUP_LEMMA = prove
 (`!(s:A->bool) (e:A->real).
        FINITE s /\ ~(s = {})
        ==> (!a. a IN s ==> e a <= sup (IMAGE e s)) /\
            (?a. a IN s /\ sup (IMAGE e s) = e a) /\
            (!r. sup (IMAGE e s) <= r <=> !a. a IN s ==> e a <= r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (e:A->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let RH_PL_EXISTS_CVX_IS_CONV = prove
 (`!f g:pl.
        rh_pl_cvx f /\ rh_pl_cvx g /\ rh_pl_finite_conv f g
        ==> ?h. rh_pl_cvx h /\ rh_pl_is_conv f g h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_pl_cvx] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC)
      ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_PAIR_MATCHING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `u:(real^(2,1)finite_sum#real^(2,1)finite_sum)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hull")
       (LABEL_TAC "match")))) THEN
  SUBGOAL_THEN
   `!X r. (!x. x IN u
               ==> rh_pair_eval (FST x) X + rh_pair_b (SND x) <= r)
          ==> ?P Q. P + Q = X /\ rh_pl_fun f P + rh_pl_fun g Q <= r`
  (LABEL_TAC "upper") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "match" (MP_TAC o SPECL [`X:real^2`; `r:real`]) THEN
    ASM_SMT_TAC[RH_PL_CONV_SUP_LEMMA; RH_PL_SUP_PRIME_APPLY; RH_PAIR_PL_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:(real^(2,1)finite_sum#real^(2,1)finite_sum)->bool = {})`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_exists (concl th)) o
      REWRITE_RULE[rh_pl_finite_conv] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "rh_pl_finite_conv" with _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
    REMOVE_THEN "upper" (MP_TAC o SPECL [`vec 0:real^2`; `M - &1`]) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:real^2` (X_CHOOSE_THEN `Q:real^2`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `Q:real^2 = --P` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[VECTOR_ARITH `P + Q:real^2 = vec 0 ==> Q = --P`];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_pl_finset_sup s rh_pair_pl = f /\
                rh_pl_finset_sup t rh_pair_pl = g` (fun th -> REWRITE_TAC[th])
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = \x:real^(2,1)finite_sum#real^(2,1)finite_sum.
                    FST x + rh_pair_mk (vec 0) (rh_pair_b (SND x))` THEN
  EXISTS_TAC `rh_pl_finset_sup (IMAGE (e:real^(2,1)finite_sum#real^(2,1)finite_sum->real^(2,1)finite_sum) u) rh_pair_pl` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. rh_pl_fun (rh_pl_finset_sup (IMAGE (e:real^(2,1)finite_sum#real^(2,1)finite_sum->real^(2,1)finite_sum) u) rh_pair_pl) X =
        sup (IMAGE (\x. rh_pair_eval (FST x) X + rh_pair_b (SND x))
                   (u:(real^(2,1)finite_sum#real^(2,1)finite_sum)->bool))`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real^2` THEN
    ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                 RH_PAIR_PL_APPLY; GSYM IMAGE_o; o_DEF] THEN
    EXPAND_TAC "e" THEN
    REWRITE_TAC[RH_PAIR_ADD_APPLY; RH_PAIR_MK_APPLY; DOT_LZERO; REAL_ADD_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PL_IS_CONV_OF_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[RH_PL_CONV_SUP_LEMMA] THEN
    X_GEN_TAC `x:real^(2,1)finite_sum#real^(2,1)finite_sum` THEN DISCH_TAC THEN
    REMOVE_THEN "hull" (MP_TAC o SPEC `x:real^(2,1)finite_sum#real^(2,1)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `rh_pair_eval (FST x) (P + Q:real^2) + rh_pair_b (SND x) =
      rh_pair_eval (FST(x:real^(2,1)finite_sum#real^(2,1)finite_sum)) P +
      rh_pair_eval (SND x) Q` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RH_PAIR_APPLY_DEF; DOT_RADD] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:real^(2,1)finite_sum->bool`;
                     `FST(x:real^(2,1)finite_sum#real^(2,1)finite_sum)`]
             RH_PAIR_PL_LE_OF_MEM_CONVEX_HULL);
      MP_TAC(ISPECL [`t:real^(2,1)finite_sum->bool`;
                     `SND(x:real^(2,1)finite_sum#real^(2,1)finite_sum)`]
             RH_PAIR_PL_LE_OF_MEM_CONVEX_HULL)] THEN
    ASM_SIMP_TAC[rh_pl_le; RH_PAIR_PL_APPLY];
    X_GEN_TAC `X:real^2` THEN
    REMOVE_THEN "upper" (MP_TAC o SPECL
     [`X:real^2`;
      `sup (IMAGE (\x:real^(2,1)finite_sum#real^(2,1)finite_sum.
                     rh_pair_eval (FST x) (X:real^2) + rh_pair_b (SND x)) u)`]) THEN
    ASM_SMT_TAC[RH_PL_CONV_SUP_LEMMA]]);;

let RH_PL_CONV_FINITE_INF_LEMMA = prove
 (`!f g h:pl.
        (rh_pl_finite_conv (rh_pl_inf f g) h
         ==> rh_pl_finite_conv f h /\ rh_pl_finite_conv g h) /\
        (rh_pl_finite_conv h (rh_pl_inf f g)
         ==> rh_pl_finite_conv h f /\ rh_pl_finite_conv h g)`,
  ASM_SMT_TAC[RH_PL_FINITE_CONV_MONO; rh_pl_le; RH_PL_INF_APPLY]);;

let RH_PL_EXISTS_IS_CONV = prove
 (`!f g:pl. rh_pl_finite_conv f g ==> ?h. rh_pl_is_conv f g h`,
  MATCH_MP_TAC RH_PL_INF_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `f:pl` THEN DISCH_TAC THEN MATCH_MP_TAC RH_PL_INF_INDUCTION THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RH_PL_EXISTS_CVX_IS_CONV];
      MAP_EVERY X_GEN_TAC [`g1:pl`; `g2:pl`] THEN
      MESON_TAC[RH_PL_CONV_FINITE_INF_LEMMA; RH_PL_IS_CONV_INF_RIGHT]];
    MAP_EVERY X_GEN_TAC [`f1:pl`; `f2:pl`] THEN
    MESON_TAC[RH_PL_CONV_FINITE_INF_LEMMA; RH_PL_IS_CONV_INF_LEFT]]);;

let RH_PL_FINITE_CONV_IS_CONV = prove
 (`!f g:pl.
        rh_pl_finite_conv f g ==> rh_pl_is_conv f g (rh_pl_conv f g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_pl_conv; GSYM rh_pl_is_conv] THEN
  CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[RH_PL_EXISTS_IS_CONV]);;

let RH_PL_IS_CONV_CONV_EQ = prove
 (`!f g h:pl. rh_pl_is_conv f g h ==> rh_pl_conv f g = h`,
  MESON_TAC[RH_PL_IS_CONV_FINITE_CONV; RH_PL_FINITE_CONV_IS_CONV;
            RH_PL_IS_CONV_UNIQUE]);;

let RH_PL_CVX_CONV = prove
 (`!f g:pl.
        rh_pl_cvx f /\ rh_pl_cvx g /\ rh_pl_finite_conv f g
        ==> rh_pl_cvx (rh_pl_conv f g)`,
  MESON_TAC[RH_PL_EXISTS_CVX_IS_CONV; RH_PL_IS_CONV_CONV_EQ]);;

let RH_PL_FINITE_CONV_LE_ADD = prove
 (`!f g:pl P Q.
        rh_pl_finite_conv f g
        ==> rh_pl_fun (rh_pl_conv f g) (P + Q) <=
            rh_pl_fun f P + rh_pl_fun g Q`,
  SMT_TAC[RH_PL_FINITE_CONV_IS_CONV; rh_pl_is_conv]);;

let RH_PL_FINITE_CONV_ATTAIN = prove
 (`!f g:pl X.
        rh_pl_finite_conv f g
        ==> ?P Q. P + Q = X /\
                  rh_pl_fun (rh_pl_conv f g) X =
                  rh_pl_fun f P + rh_pl_fun g Q`,
  SMT_TAC[RH_PL_FINITE_CONV_IS_CONV; rh_pl_is_conv]);;

let RH_PL_FINITE_CONV_LE_IFF = prove
 (`!f g h:pl.
        rh_pl_finite_conv f g
        ==> (rh_pl_le h (rh_pl_conv f g) <=>
             !P Q. rh_pl_fun h (P + Q) <= rh_pl_fun f P + rh_pl_fun g Q)`,
  MESON_TAC[RH_PL_FINITE_CONV_IS_CONV; RH_PL_IS_CONV_LE_IFF]);;

let RH_PL_CONV_NONNEG = prove
 (`!f g:pl.
        rh_pl_le rh_pl_zero f /\ rh_pl_le rh_pl_zero g
        ==> rh_pl_le rh_pl_zero (rh_pl_conv f g)`,
  ASM_SMT_TAC[RH_PL_FINITE_CONV_OF_NONNEG; RH_PL_FINITE_CONV_LE_IFF; RH_PL_ZERO_APPLY; rh_pl_le]);;

(* ------------------------------------------------------------------------- *)
(* Splitting affine minorants.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PL_FINITE_CONV_SPLIT_IFF = prove
 (`!f g:pl (p:real^(2,1)finite_sum).
        rh_pl_finite_conv f g
        ==> (rh_pl_le (rh_pair_pl p) (rh_pl_conv f g) <=>
             ?a b. a + b = rh_pair_b p /\
                   rh_pl_le (rh_pair_pl (rh_pair_mk (rh_pair_site p) a)) f /\
                   rh_pl_le (rh_pair_pl (rh_pair_mk (rh_pair_site p) b)) g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_PL_FINITE_CONV_LE_IFF; rh_pl_le; RH_PAIR_PL_APPLY;
    RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF; DOT_RADD] THEN
  ABBREV_TAC `v = rh_pair_site p` THEN ABBREV_TAC `c = rh_pair_b p` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    ABBREV_TAC `a = inf (IMAGE (\P:real^2. rh_pl_fun f P - v dot P) (:real^2))` THEN
    MP_TAC(ISPEC `IMAGE (\P:real^2. rh_pl_fun f P - v dot P) (:real^2)` INF) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE; IN_UNIV] THEN
    ANTS_TAC THENL
     [EXISTS_TAC `c - (rh_pl_fun g (vec 0) - v dot (vec 0:real^2))` THEN
      ASM_SMT_TAC[];
      STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `c - a:real`] THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      ASM_SMT_TAC[];
      X_GEN_TAC `Q:real^2` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c - (rh_pl_fun g Q - v dot (Q:real^2))`) THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[]]);;

let RH_PL_FINITE_CONV_SPLIT = prove
 (`!f g:pl (p:real^(2,1)finite_sum).
        rh_pl_finite_conv f g /\ rh_pl_le (rh_pair_pl p) (rh_pl_conv f g)
        ==> ?a b. a + b = rh_pair_b p /\
                  rh_pl_le (rh_pair_pl (rh_pair_mk (rh_pair_site p) a)) f /\
                  rh_pl_le (rh_pair_pl (rh_pair_mk (rh_pair_site p) b)) g`,
  MESON_TAC[RH_PL_FINITE_CONV_SPLIT_IFF]);;

(* ------------------------------------------------------------------------- *)
(* Scaling and homogeneity.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PL_IS_CONV_SMUL = prove
 (`!f g h:pl a.
        rh_pl_is_conv f g h /\ &0 <= a
        ==> rh_pl_is_conv (rh_pl_smul a f) (rh_pl_smul a g) (rh_pl_smul a h)`,
  ASM_SMT_TAC[rh_pl_is_conv; RH_PL_SMUL_APPLY; REAL_ADD_LDISTRIB; REAL_LE_LMUL]);;

let RH_PL_IS_CONV_PRE_SCALE = prove
 (`!f g h:pl a.
        rh_pl_is_conv f g h /\ ~(a = &0)
        ==> rh_pl_is_conv (rh_pl_pre_scale f a) (rh_pl_pre_scale g a)
                          (rh_pl_pre_scale h a)`,
  REWRITE_TAC[rh_pl_is_conv; RH_PL_PRE_SCALE_APPLY] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_ADD_LDISTRIB];
    FIRST_X_ASSUM(X_CHOOSE_THEN `P:real^2` (X_CHOOSE_THEN `Q:real^2`
      STRIP_ASSUME_TAC) o SPEC `a % X:real^2`) THEN
    MAP_EVERY EXISTS_TAC [`inv a % P:real^2`; `inv a % Q:real^2`] THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID;
                 GSYM VECTOR_ADD_LDISTRIB; REAL_MUL_LINV]]);;

let RH_PL_IS_CONV_RESCALE = prove
 (`!f g h:pl a.
        rh_pl_is_conv f g h /\ &0 < a
        ==> rh_pl_is_conv (rh_pl_rescale f a) (rh_pl_rescale g a)
                          (rh_pl_rescale h a)`,
  ASM_SMT_TAC[rh_pl_rescale; RH_PL_IS_CONV_SMUL; REAL_LE_INV_EQ; RH_PL_IS_CONV_PRE_SCALE]);;

let RH_PL_FINITE_CONV_CONV_RESCALE = prove
 (`!f g:pl a.
        rh_pl_finite_conv f g /\ &0 < a
        ==> rh_pl_conv (rh_pl_rescale f a) (rh_pl_rescale g a) =
            rh_pl_rescale (rh_pl_conv f g) a`,
  MESON_TAC[RH_PL_FINITE_CONV_IS_CONV; RH_PL_IS_CONV_RESCALE;
            RH_PL_IS_CONV_CONV_EQ]);;

let RH_PL_HOMOG_CONV = prove
 (`!f g:pl.
        rh_pl_homog f /\ rh_pl_homog g /\ rh_pl_finite_conv f g
        ==> rh_pl_homog (rh_pl_conv f g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a P. &0 < a
          ==> rh_pl_fun (rh_pl_conv f g) (a % P) =
              a * rh_pl_fun (rh_pl_conv f g) P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_PL_FINITE_CONV_CONV_RESCALE) THEN
    ASM_SIMP_TAC[RH_PL_HOMOG_RESCALE_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\h:pl. rh_pl_fun h (P:real^2)`) THEN
    ASM_SIMP_TAC[RH_PL_RESCALE_APPLY; REAL_LT_IMP_NZ;
      REAL_FIELD `~(a = &0) ==> (x = y / a <=> y = a * x)`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_pl_homog] THEN X_GEN_TAC `a:real` THEN
  REWRITE_TAC[REAL_LE_LT] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  X_GEN_TAC `P:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&2`; `vec 0:real^2`]) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_MUL_RZERO] THEN REAL_ARITH_TAC);;
