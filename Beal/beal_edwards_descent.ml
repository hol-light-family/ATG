(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the descent from a bad pair to an   *)
(* obstruction (BEAL_EDWARDS_DESCENT).                                       *)
(*                                                                           *)
(* The statements of this file are proved from the statements of             *)
(* Beal/beal_edwards_klein.ml, Beal/beal_edwards_bounds.ml and from          *)
(* BEAL_EDWARDS_LIFT_REAL of Beal/beal_edwards_lift.ml.                      *)
(*                                                                           *)
(* A frame (P,Q) of the real plane is good (beal_edwards_good P Q) if its    *)
(* determinant is +1 or -1, the form polar P Q has integer coefficients, and *)
(* some point m P + n Q with coprime integers m, n gives a bad pair under    *)
(* (Z,Y). The chain:                                                         *)
(* - a bad pair lifts to a point P (BEAL_EDWARDS_LIFT_REAL with              *)
(*   x = u^2), and P with partner P a b, a z + b y = 1, is a good frame      *)
(*   (BEAL_EDWARDS_GOOD_PARTNER, BEAL_EDWARDS_EXISTS_GOOD): the form is      *)
(*   integral because its scalings by z and by y are integral                *)
(*   (BEAL_EDWARDS_INTEGRAL_OF_SCALES with the charts);                      *)
(* - goodness is preserved by the swap, the change of sign of Q and the      *)
(*   integral shears (BEAL_EDWARDS_GOOD_SWAP, _GOOD_FLIP, _GOOD_SHEAR), so a *)
(*   good frame can be centred (BEAL_EDWARDS_GOOD_CENTER) and n P nearly     *)
(*   minimized (BEAL_EDWARDS_GOOD_ALMOST: the infimum of n P over the good   *)
(*   frames, with tolerance 1/10000);                                        *)
(* - the frame so obtained is a short pair, and its integral form with the   *)
(*   invariants x = det P Q * X P, y = Y P, z = Z P is an obstruction        *)
(*   (BEAL_EDWARDS_GOOD_OBSTRUCT, with BEAL_EDWARDS_GOOD_LAST for the        *)
(*   conjunct beal_edwards_last).                                            *)
(*                                                                           *)
(* Helpers: BEAL_EDWARDS_ADD_SYM, BEAL_EDWARDS_ADD_DIL_ONE_ZERO,             *)
(* BEAL_EDWARDS_ADD_DIL_ZERO, BEAL_EDWARDS_DET_SWAP (identities of points),  *)
(* BEAL_EDWARDS_INTEGRAL_SLOT (one slot of BEAL_EDWARDS_INTEGRAL_OF_SCALES), *)
(* BEAL_EDWARDS_ROUND (an integer within 1/2 of a real).                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - beal_edwards_good is a conjunction; coprime(m,n) is that of the         *)
(*   integers (a m + b n = 1 for some a, b).                                 *)
(* - The casts of integers into the reals are written real_of_int; the cast  *)
(*   of an integral form is beal_edwards_map.                                *)
(* - BEAL_EDWARDS_CAST_HEIGHT: beal_edwards_height has integer values (see   *)
(*   Beal/beal_edwards_spec.ml), so the cast is real_of_int.                 *)
(* - BEAL_EDWARDS_GOOD_ALMOST: the infimum of the set of the values n P over *)
(*   the good frames is inf of sets.ml, with INF and INF_APPROACH.           *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_spec.ml, Beal/beal_edwards_klein.ml,             *)
(* Beal/beal_edwards_lift.ml, Beal/beal_edwards_bounds.ml. Used in           *)
(* Beal/beal_edwards_main.ml (BEAL_EDWARDS_DESCENT).                         *)
(* Priority: num (real and integer quantities are annotated).                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 27 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_klein.ml";;
needs "Beal/beal_edwards_lift.ml";;
needs "Beal/beal_edwards_bounds.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Good frames.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_good = new_definition
 `beal_edwards_good (P:beal_edwards_point) (Q:beal_edwards_point) <=>
        beal_edwards_det P Q pow 2 = &1 /\
        (?v:beal_edwards_form_int.
            beal_edwards_map v = beal_edwards_polar P Q) /\
        (?(m:int) (n:int) (z:int) (y:int).
            coprime(m,n) /\
            beal_edwards_bad z y /\
            beal_edwards_z
              (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                                (beal_edwards_dil (real_of_int n) Q)) =
            real_of_int z /\
            beal_edwards_y
              (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                                (beal_edwards_dil (real_of_int n) Q)) =
            real_of_int y)`;;

let BEAL_EDWARDS_DIL_ONE = prove
 (`!P:beal_edwards_point. beal_edwards_dil (&1) P = P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_dil; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A good frame from a bad pair.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_ADD_SYM = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_add P Q = beal_edwards_add Q P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_add; PAIR_EQ] THEN
  REAL_ARITH_TAC);;

let BEAL_EDWARDS_ADD_DIL_ONE_ZERO = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_add (beal_edwards_dil (&1) P) (beal_edwards_dil (&0) Q) =
        P`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_add; beal_edwards_dil;
    REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_RID]);;

let BEAL_EDWARDS_INTEGRAL_SLOT = prove
 (`!(r:real) (s:int) (t:int) (p:int) (q:int) (i:num).
        coprime(s,t) /\
        real_of_int p = real_of_int s pow i * r /\
        real_of_int q = real_of_int t pow i * r
        ==> ?w:int. real_of_int w = r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `s:int`; `t:int`] INT_COPRIME_POW_IMP) THEN
  ASM_REWRITE_TAC[int_coprime; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th] THEN
  DISCH_TAC THEN EXISTS_TAC `x * p + y * q:int` THEN
  ASM_REWRITE_TAC[int_add_th; int_mul_th] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;

let BEAL_EDWARDS_INTEGRAL_OF_SCALES = prove
 (`!(v:beal_edwards_form_real) (s:int) (t:int)
    (v1:beal_edwards_form_int) (v2:beal_edwards_form_int).
        coprime(s,t) /\
        beal_edwards_map v1 = beal_edwards_scale_real v (real_of_int s) /\
        beal_edwards_map v2 = beal_edwards_scale_real v (real_of_int t)
        ==> ?w:beal_edwards_form_int. beal_edwards_map w = v`,
  let rs = map (fun i -> mk_var("r"^string_of_int i,`:real`)) (0--12)
  and ps = map (fun i -> mk_var("p"^string_of_int i,`:int`)) (0--12)
  and qs = map (fun i -> mk_var("q"^string_of_int i,`:int`)) (0--12) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC (rs @ [`s:int`; `t:int`] @ ps @ qs) THEN
  ASM_SIMP_TAC[beal_edwards_map; beal_edwards_scale_real; PAIR_EQ;
    EXISTS_PAIR_THM; RIGHT_EXISTS_AND_THM; BEAL_EDWARDS_INTEGRAL_SLOT]);;

let BEAL_EDWARDS_GOOD_PARTNER = prove
 (`!(P:beal_edwards_point) (a:int) (b:int) (z:int) (y:int) (x:int).
        beal_edwards_bad z y /\
        beal_edwards_z P = real_of_int z /\
        beal_edwards_y P = real_of_int y /\
        beal_edwards_x P = real_of_int x /\
        a * z + b * y = &1
        ==> beal_edwards_good P
              (beal_edwards_partner P (real_of_int a) (real_of_int b))`,
  let BACK_TAC =
    MAP_EVERY (fun t ->
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) t o lhand o concl)))
     [`beal_edwards_z P`; `beal_edwards_y P`; `beal_edwards_x P`] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `real_of_int a * beal_edwards_z P + real_of_int b * beal_edwards_y P = &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_mul_th; GSYM int_add_th; int_of_num_th];
    ALL_TAC] THEN
  REWRITE_TAC[beal_edwards_good] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[BEAL_EDWARDS_DET_PARTNER] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    MATCH_MP_TAC BEAL_EDWARDS_INTEGRAL_OF_SCALES THEN
    MAP_EVERY EXISTS_TAC
     [`z:int`; `y:int`;
      `beal_edwards_shear_int (beal_edwards_chartz_int x y z) (--b * x)`;
      `beal_edwards_shear_int (beal_edwards_charty_int x y z) (a * x)`] THEN
    REWRITE_TAC[BEAL_EDWARDS_MAP_SHEAR; BEAL_EDWARDS_MAP_CHARTZ;
                BEAL_EDWARDS_MAP_CHARTY; int_mul_th; int_neg_th] THEN
    ASM_SMT_TAC[beal_edwards_bad; BEAL_EDWARDS_SCALE_POLAR;
      BEAL_EDWARDS_Z_PARTNER; BEAL_EDWARDS_DIL_ONE; BEAL_EDWARDS_SHEAR_POLAR;
      BEAL_EDWARDS_POLAR_WZ; BEAL_EDWARDS_Y_PARTNER; BEAL_EDWARDS_POLAR_WY];
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `z:int`; `y:int`] THEN
    ASM_REWRITE_TAC[int_of_num_th; BEAL_EDWARDS_ADD_DIL_ONE_ZERO;
      int_coprime] THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`] THEN INT_ARITH_TAC]);;

let BEAL_EDWARDS_EXISTS_GOOD = prove
 (`!(z:int) (y:int).
        beal_edwards_bad z y
        ==> ?(P:beal_edwards_point) (Q:beal_edwards_point).
                beal_edwards_good P Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_edwards_bad]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` ASSUME_TAC) o
    GEN_REWRITE_RULE I [int_coprime]) THEN
  MP_TAC(ISPECL [`real_of_int z`; `real_of_int y`; `(&u:real) pow 2`]
    BEAL_EDWARDS_LIFT_REAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:beal_edwards_point` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`P:beal_edwards_point`;
    `beal_edwards_partner P (real_of_int a) (real_of_int b)`] THEN
  MATCH_MP_TAC BEAL_EDWARDS_GOOD_PARTNER THEN
  MAP_EVERY EXISTS_TAC [`z:int`; `y:int`; `--(&u pow 2):int`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Changes of frame.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_DET_SWAP = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_det Q P = --(beal_edwards_det P Q)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_GOOD_SWAP = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q ==> beal_edwards_good Q P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `v:beal_edwards_form_int`) MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[BEAL_EDWARDS_DET_SWAP] THEN
    ASM_REWRITE_TAC[REAL_POW_NEG; ARITH];
    EXISTS_TAC `beal_edwards_swap (v:beal_edwards_form_int)` THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_MAP_SWAP; GSYM BEAL_EDWARDS_SWAP_POLAR];
    MAP_EVERY EXISTS_TAC [`n:int`; `m:int`; `z:int`; `y:int`] THEN
    ONCE_REWRITE_TAC[BEAL_EDWARDS_ADD_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(m:int,n)` THEN CONV_TAC INTEGER_RULE]);;

let BEAL_EDWARDS_DET_FLIP = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_det P (beal_edwards_dil (-- &1) Q) =
        --(beal_edwards_det P Q)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_GOOD_FLIP = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q
        ==> beal_edwards_good P (beal_edwards_dil (-- &1) Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `v:beal_edwards_form_int`) MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[BEAL_EDWARDS_DET_FLIP; REAL_POW_NEG; ARITH];
    ASM_SMT_TAC[BEAL_EDWARDS_MAP_SCALE; BEAL_EDWARDS_SCALE_POLAR; int_neg_th;
      int_of_num_th];
    MAP_EVERY EXISTS_TAC [`m:int`; `--n:int`; `z:int`; `y:int`] THEN
    SUBGOAL_THEN
     `beal_edwards_dil (real_of_int (--n)) (beal_edwards_dil (-- &1) Q) =
      beal_edwards_dil (real_of_int n) Q`
    SUBST1_TAC THENL
     [SPEC_TAC(`Q:beal_edwards_point`,`Q:beal_edwards_point`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_dil; PAIR_EQ;
                  int_neg_th] THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `coprime(m:int,n)` THEN CONV_TAC INTEGER_RULE]]);;

let BEAL_EDWARDS_DET_SHEAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (a:real).
        beal_edwards_det P (beal_edwards_add Q (beal_edwards_dil a P)) =
        beal_edwards_det P Q`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_GOOD_SHEAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (a:int).
        beal_edwards_good P Q
        ==> beal_edwards_good P
              (beal_edwards_add Q (beal_edwards_dil (real_of_int a) P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `v:beal_edwards_form_int`) MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[BEAL_EDWARDS_DET_SHEAR];
    EXISTS_TAC `beal_edwards_shear_int (v:beal_edwards_form_int) a` THEN
    ASM_REWRITE_TAC[BEAL_EDWARDS_MAP_SHEAR; BEAL_EDWARDS_SHEAR_POLAR];
    MAP_EVERY EXISTS_TAC [`m - n * a:int`; `n:int`; `z:int`; `y:int`] THEN
    SUBGOAL_THEN
     `beal_edwards_add
        (beal_edwards_dil (real_of_int (m - n * a)) P)
        (beal_edwards_dil (real_of_int n)
           (beal_edwards_add Q (beal_edwards_dil (real_of_int a) P))) =
      beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                       (beal_edwards_dil (real_of_int n) Q)`
    SUBST1_TAC THENL
     [MAP_EVERY (fun t -> SPEC_TAC(t,t))
       [`Q:beal_edwards_point`; `P:beal_edwards_point`] THEN
      REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_dil; beal_edwards_add;
                  PAIR_EQ; int_sub_th; int_mul_th] THEN
      REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `coprime(m:int,n)` THEN CONV_TAC INTEGER_RULE]]);;

let BEAL_EDWARDS_GOOD_POS = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q ==> &0 < beal_edwards_n P`,
  ASM_SMT_TAC[beal_edwards_good; BEAL_EDWARDS_DET_SQ_LE; BEAL_EDWARDS_N_NONNEG;
    REAL_LE_LT]);;

(* ------------------------------------------------------------------------- *)
(* Centring, and minimizing up to a small additive tolerance.                *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_ROUND = prove
 (`!x:real. ?k:int. abs(x - real_of_int k) <= &1 / &2`,
  GEN_TAC THEN MP_TAC(SPEC `x:real` INTEGER_ROUND) THEN
  MESON_TAC[int_tybij]);;

let BEAL_EDWARDS_GOOD_CENTER = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q
        ==> ?Q':beal_edwards_point.
                beal_edwards_good P Q' /\
                &0 <= beal_edwards_det P Q' * beal_edwards_x P /\
                abs(beal_edwards_dot P Q') <= &1 / &2 * beal_edwards_n P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?R:beal_edwards_point.
        beal_edwards_good P R /\
        &0 <= beal_edwards_det P R * beal_edwards_x P`
   (X_CHOOSE_THEN `R:beal_edwards_point` STRIP_ASSUME_TAC)
  THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_GOOD_FLIP; BEAL_EDWARDS_DET_FLIP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_GOOD_POS) THEN
  X_CHOOSE_TAC `a:int`
   (SPEC `beal_edwards_dot P R / beal_edwards_n P` BEAL_EDWARDS_ROUND) THEN
  EXISTS_TAC
   `beal_edwards_add R (beal_edwards_dil (real_of_int (--a)) P)` THEN
  ASM_SIMP_TAC[BEAL_EDWARDS_GOOD_SHEAR; BEAL_EDWARDS_DET_SHEAR] THEN
  SUBGOAL_THEN
   `beal_edwards_dot P
      (beal_edwards_add R (beal_edwards_dil (real_of_int (--a)) P)) =
    (beal_edwards_dot P R / beal_edwards_n P - real_of_int a) *
    beal_edwards_n P`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_FIELD `&0 < n ==> (d / n - a) * n = d - a * n`] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`R:beal_edwards_point`; `P:beal_edwards_point`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_dot; beal_edwards_add;
                beal_edwards_dil; beal_edwards_n; int_neg_th] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < n ==> abs n = n`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let BEAL_EDWARDS_GOOD_ALMOST = prove
 (`(?(P:beal_edwards_point) (Q:beal_edwards_point). beal_edwards_good P Q)
   ==> ?(P:beal_edwards_point) (Q:beal_edwards_point).
            beal_edwards_good P Q /\
            &0 <= beal_edwards_det P Q * beal_edwards_x P /\
            abs(beal_edwards_dot P Q) <= &1 / &2 * beal_edwards_n P /\
            beal_edwards_n P <= beal_edwards_n Q + &1 / &10000`,
  DISCH_THEN(X_CHOOSE_THEN `P0:beal_edwards_point`
   (X_CHOOSE_TAC `Q0:beal_edwards_point`)) THEN
  ABBREV_TAC
   `s = {r | ?(P:beal_edwards_point) (Q:beal_edwards_point).
                beal_edwards_good P Q /\ r = beal_edwards_n P}` THEN
  SUBGOAL_THEN `~(s:real->bool = {}) /\ (?b. !x. x IN s ==> b <= x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      EXISTS_TAC `&0` THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[BEAL_EDWARDS_N_NONNEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real->bool`; `inf s + &1 / &10000`] INF_APPROACH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:beal_edwards_point`
   (X_CHOOSE_THEN `R:beal_edwards_point`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_GOOD_CENTER) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:beal_edwards_point` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P:beal_edwards_point`; `Q:beal_edwards_point`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL INF) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_edwards_n Q` o CONJUNCT1) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SMT_TAC[BEAL_EDWARDS_GOOD_SWAP];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The obstruction of a nearly reduced good frame.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_GOOD_HIT_NONNEG = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q
        ==> ?(m:int) (n:int) (z:int) (y:int).
                &0 <= n /\
                coprime(m,n) /\
                beal_edwards_bad z y /\
                beal_edwards_z
                  (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                                    (beal_edwards_dil (real_of_int n) Q)) =
                real_of_int z /\
                beal_edwards_y
                  (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                                    (beal_edwards_dil (real_of_int n) Q)) =
                real_of_int y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_good] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0:int <= n` THENL
   [MAP_EVERY EXISTS_TAC [`m:int`; `n:int`; `z:int`; `y:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--m:int`; `--n:int`; `z:int`; `y:int`] THEN
  SUBGOAL_THEN
   `beal_edwards_add (beal_edwards_dil (real_of_int (--m)) P)
                     (beal_edwards_dil (real_of_int (--n)) Q) =
    beal_edwards_dil (-- &1)
      (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                        (beal_edwards_dil (real_of_int n) Q))`
  SUBST1_TAC THENL
   [MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`Q:beal_edwards_point`; `P:beal_edwards_point`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_dil; beal_edwards_add;
                PAIR_EQ; int_neg_th] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[BEAL_EDWARDS_Z_DIL; BEAL_EDWARDS_Y_DIL] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LID] THEN
  CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    UNDISCH_TAC `coprime(m:int,n)` THEN CONV_TAC INTEGER_RULE]);;

let BEAL_EDWARDS_CAST_HEIGHT = prove
 (`!(P:beal_edwards_point) (z:int) (y:int).
        beal_edwards_z P = real_of_int z /\
        beal_edwards_y P = real_of_int y
        ==> real_of_int (beal_edwards_height (z,y)) = beal_edwards_size P`,
  ASM_SMT_TAC[beal_edwards_height; beal_edwards_size; int_max_th; int_pow_th;
    int_abs_th]);;

let BEAL_EDWARDS_ADD_DIL_ZERO = prove
 (`(!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_add P (beal_edwards_dil (&0) Q) = P) /\
   (!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_add (beal_edwards_dil (&0) P) Q = Q)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_add; beal_edwards_dil;
    REAL_MUL_LZERO; REAL_ADD_RID; REAL_ADD_LID]);;

let BEAL_EDWARDS_GOOD_LAST = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point)
    (v:beal_edwards_form_int).
        beal_edwards_good P Q /\
        beal_edwards_short_pair P Q /\
        beal_edwards_map v = beal_edwards_polar P Q
        ==> beal_edwards_last v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(m:int) (n:num).
        beal_edwards_z
          (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                            (beal_edwards_dil (&n) Q)) =
        real_of_int (FST (beal_edwards_eval_int v m n)) /\
        beal_edwards_y
          (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                            (beal_edwards_dil (&n) Q)) =
        real_of_int (SND (beal_edwards_eval_int v m n))`
   (LABEL_TAC "ev")
  THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_MAP_EVAL; BEAL_EDWARDS_EVAL_POLAR; REAL_MUL_RID;
      beal_edwards_short_pair];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(m:int) (n:num).
        real_of_int (beal_edwards_height (beal_edwards_eval_int v m n)) =
        beal_edwards_size
          (beal_edwards_add (beal_edwards_dil (real_of_int m) P)
                            (beal_edwards_dil (&n) Q))`
   (LABEL_TAC "ht")
  THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_CAST_HEIGHT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_edwards_last] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_ADD_DIL_ZERO;
     BEAL_EDWARDS_DIL_ONE; BEAL_EDWARDS_SIZE_COMPARE; beal_edwards_short_pair];
    ASM_SMT_TAC[BEAL_EDWARDS_ADD_DIL_ZERO;
      BEAL_EDWARDS_DIL_ONE; BEAL_EDWARDS_SHORT_PAIR_SIZE_PLUS];
    ASM_SMT_TAC[BEAL_EDWARDS_ADD_DIL_ZERO; BEAL_EDWARDS_DIL_ONE;
      BEAL_EDWARDS_SHORT_PAIR_SIZE_MINUS];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_EDWARDS_GOOD_HIT_NONNEG; INT_OF_NUM_OF_INT;
    BEAL_EDWARDS_SHORT_PAIR_BOX;
    beal_edwards_bad]);;

let BEAL_EDWARDS_INTEGRAL_OF_TWICE_AND_SQUARE = prove
 (`!(r:real) (s:int) (t:int).
        &2 * r = real_of_int s /\ r pow 2 = real_of_int t
        ==> ?x:int. r = real_of_int x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides s` MP_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH; int_divides] THEN
    EXISTS_TAC `t:int` THEN
    REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN CONV_TAC REAL_RING;
    REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[]]);;

let BEAL_EDWARDS_FORM_INJ = prove
 (`!(v:beal_edwards_form_int) (w:beal_edwards_form_int).
        beal_edwards_map v = beal_edwards_map w ==> v = w`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_map; PAIR_EQ; GSYM int_eq]);;

let BEAL_EDWARDS_GOOD_OBSTRUCT = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_good P Q /\
        &0 <= beal_edwards_det P Q * beal_edwards_x P /\
        abs(beal_edwards_dot P Q) <= &1 / &2 * beal_edwards_n P /\
        beal_edwards_n P <= beal_edwards_n Q + &1 / &10000
        ==> ?(v:beal_edwards_form_int) (x:int) (y:int) (z:int).
                beal_edwards_obstruction v x y z`,
  let CAST = [int_eq; int_le; int_lt; int_add_th; int_sub_th; int_mul_th;
              int_neg_th; int_pow_th; int_abs_th; int_of_num_th] in
  let avars = map (fun i -> mk_var("a"^string_of_int i,`:int`)) (0--12) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_edwards_good]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC avars THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    MAP_EVERY (ASSUME_TAC o SYM) (CONJUNCTS(REWRITE_RULE
     [beal_edwards_map; beal_edwards_polar; PAIR_EQ] th))) THEN
  ABBREV_TAC `y:int = a0 * a2 - a1 pow 2` THEN
  SUBGOAL_THEN `beal_edwards_y P = real_of_int y` ASSUME_TAC THENL
   [ASM_SMT_TAC[int_sub_th; int_mul_th; int_pow_th; BEAL_EDWARDS_HESSIAN;
     REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * (beal_edwards_det P Q * beal_edwards_x P) =
    real_of_int a0 *
    (real_of_int a0 * real_of_int a3 - real_of_int a1 * real_of_int a2) -
    &2 * real_of_int a1 * real_of_int y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_JACOBIAN; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int a0 pow 5 + real_of_int y pow 3 +
    (beal_edwards_det P Q * beal_edwards_x P) pow 2 = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MUL; REAL_MUL_LID; BEAL_EDWARDS_SYZYGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_edwards_det P Q * beal_edwards_x P`;
    `a0 * (a0 * a3 - a1 * a2) - &2 * a1 * y:int`;
    `--(a0 pow 5 + y pow 3):int`]
   BEAL_EDWARDS_INTEGRAL_OF_TWICE_AND_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_EDWARDS_GOOD_POS) THEN
  SUBGOAL_THEN
   `real_of_int (beal_edwards_height (a0,y)) = beal_edwards_size P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_EDWARDS_CAST_HEIGHT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < beal_edwards_size P` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_SIZE_LOW; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_edwards_short_pair P Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_EDWARDS_N_LOW; beal_edwards_short_pair];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [end_itlist (curry mk_pair) avars; `x:int`; `y:int`; `a0:int`] THEN
  REWRITE_TAC[beal_edwards_obstruction; beal_edwards_candidate] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `&0 < beal_edwards_size P` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) &&
                rand(concl th) = `beal_edwards_size P`)) THEN
    ASM_REWRITE_TAC[beal_edwards_height] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[int_of_num_th; REAL_LT_REFL];
    REWRITE_TAC CAST THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[BEAL_EDWARDS_SHORT_PAIR_BOUNDZ];
    ASM_SMT_TAC[BEAL_EDWARDS_SHORT_PAIR_BOUNDY];
    ASM_SMT_TAC[BEAL_EDWARDS_SHORT_PAIR_BOUNDB];
    ASM_SMT_TAC[BEAL_EDWARDS_SHORT_PAIR_BOUNDC];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    REWRITE_TAC CAST THEN
    MP_TAC(SPEC_ALL BEAL_EDWARDS_TRANSVECTANT) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_EDWARDS_FORM_INJ THEN
    REWRITE_TAC[BEAL_EDWARDS_MAP_SCALE; BEAL_EDWARDS_MAP_SHEAR;
                BEAL_EDWARDS_MAP_CHARTZ] THEN
    MP_TAC(SPEC_ALL BEAL_EDWARDS_RECOVERZ) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_EDWARDS_FORM_INJ THEN
    REWRITE_TAC[BEAL_EDWARDS_MAP_SCALE; BEAL_EDWARDS_MAP_SHEAR;
                BEAL_EDWARDS_MAP_CHARTY; int_sub_th; int_mul_th;
                int_of_num_th] THEN
    MP_TAC(SPEC_ALL BEAL_EDWARDS_RECOVERY) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_EDWARDS_GOOD_LAST]]);;

let BEAL_EDWARDS_DESCENT = prove
 (`!(z:int) (y:int).
        beal_edwards_bad z y
        ==> ?(v:beal_edwards_form_int) (x:int) (y':int) (z':int).
                beal_edwards_obstruction v x y' z'`,
  ASM_SMT_TAC[BEAL_EDWARDS_GOOD_ALMOST; BEAL_EDWARDS_EXISTS_GOOD;
    BEAL_EDWARDS_GOOD_OBSTRUCT]);;
