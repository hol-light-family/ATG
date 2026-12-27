(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): a real solution of                  *)
(* z^5 + y^3 + x^2 = 0 with z nonzero and x >= 0 is the value of (Z, Y, -X)  *)
(* at a point of the real plane.                                             *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_EDWARDS_X_DIL: X(a P) = a^30 X(P).                                 *)
(* - BEAL_EDWARDS_LIFT_REAL: for real z, y, x with z nonzero, 0 <= x and     *)
(*   z^5 + y^3 + x^2 = 0 there is a point P with Z P = z, Y P = y,           *)
(*   X P = -x.                                                               *)
(*                                                                           *)
(* The proof. Take b = 6/10 if z < 0 and b = -6/10 if z > 0, so that         *)
(* 0 < -b / z (BEAL_EDWARDS_LIFT_SIDE), and p t = (1, b t) for t in [0,1].   *)
(* Then X(1,b) > 0 for both signs (BEAL_EDWARDS_LIFT_END) and X(1,0) < 0     *)
(* (BEAL_EDWARDS_LIFT_START). For |b| <= 6/10, 0 < -b / z and 0 < t <= 1     *)
(* one has 0 < Z(1, b t) / z (BEAL_EDWARDS_LIFT_POS), because                *)
(*   Z(1, b t) / z = 1728 (-b / z) t (1 + 11 (b t)^5 - (b t)^10)             *)
(* and |b t| <= 6/10 (BEAL_EDWARDS_LIFT_SEGMENT). With w t = Z(p t) / z the  *)
(* function g t = X(p t) + (w t)^2 sqrt(w t) x is continuous on [0,1]        *)
(* (BEAL_EDWARDS_LIFT_CONT), g 0 < 0 and g 1 > 0, so g t = 0 for some        *)
(* 0 < t <= 1 (REAL_IVT_INCREASING); there w t > 0, its twelfth root r is    *)
(* positive, sqrt(w t) = r^6, and P = (1 / r) p t has Z P = z                *)
(* (BEAL_EDWARDS_Z_DIL) and X P = -x (BEAL_EDWARDS_X_DIL); then Y P = y      *)
(* because cubing is injective on the reals and both triples satisfy the     *)
(* syzygy (BEAL_EDWARDS_SYZYGY).                                             *)
(*                                                                           *)
(* In g the thirtieth power of the twelfth root of w t is written            *)
(* (w t)^2 sqrt(w t), so that only the continuity of the square root is      *)
(* used, and the twelfth root (root 12) is taken only at the zero of g. The  *)
(* division by z is the multiplication by inv z. The zero of g is found in   *)
(* the closed interval and shown to be positive; t = 1 is not excluded,      *)
(* since the positivity of Z(p t) / z holds there too.                       *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_klein.ml (the forms, the tactic                  *)
(* BEAL_EDWARDS_IDENT_TAC, BEAL_EDWARDS_Z_DIL, BEAL_EDWARDS_SYZYGY).         *)
(* Used in Beal/beal_edwards_descent.ml (BEAL_EDWARDS_EXISTS_GOOD).          *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_klein.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_EDWARDS_X_DIL = prove
 (`!(a:real) (P:beal_edwards_point).
        beal_edwards_x (beal_edwards_dil a P) =
        a pow 30 * beal_edwards_x P`,
  BEAL_EDWARDS_IDENT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The form Z on the segment from (1,0) to (1,b).                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_LIFT_SEGMENT = prove
 (`!(b:real) (t:real).
        abs b <= &6 / &10 /\ &0 <= t /\ t <= &1
        ==> &0 < &1 + &11 * (b * t) pow 5 - (b * t) pow 10`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(b * t) <= &6 / &10` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    TRANS_TAC REAL_LE_TRANS `abs b * &1` THEN ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`5`; `abs(b * t)`; `&6 / &10`] REAL_POW_LE2) THEN
  MP_TAC(SPECL [`10`; `abs(b * t)`; `&6 / &10`] REAL_POW_LE2) THEN
  ASM_SMT_TAC[REAL_ABS_POW]);;

let BEAL_EDWARDS_LIFT_Z_SEGMENT = prove
 (`!v:real. beal_edwards_z (&1,v) =
            -- &1728 * v * (&1 + &11 * v pow 5 - v pow 10)`,
  GEN_TAC THEN REWRITE_TAC[beal_edwards_z] THEN CONV_TAC REAL_RING);;

let BEAL_EDWARDS_LIFT_POS = prove
 (`!(b:real) (k:real) (t:real).
        abs b <= &6 / &10 /\ &0 < --b * k /\ &0 < t /\ t <= &1
        ==> &0 < k * beal_edwards_z (&1,b * t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_EDWARDS_LIFT_Z_SEGMENT;
    REAL_ARITH `k * -- &1728 * (b * t) * w = &1728 * (--b * k) * t * w`] THEN
  ASM_SMT_TAC[REAL_LT_MUL; BEAL_EDWARDS_LIFT_SEGMENT]);;

(* ------------------------------------------------------------------------- *)
(* The two ends of the segment, and the choice of its side.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_LIFT_START = prove
 (`beal_edwards_z (&1,&0) = &0 /\ beal_edwards_x (&1,&0) < &0`,
  REWRITE_TAC[beal_edwards_z; beal_edwards_x] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let BEAL_EDWARDS_LIFT_END = prove
 (`&0 < beal_edwards_x (&1,&6 / &10) /\
   &0 < beal_edwards_x (&1,--(&6 / &10))`,
  REWRITE_TAC[beal_edwards_x] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let BEAL_EDWARDS_LIFT_SIDE = prove
 (`!z:real. ~(z = &0)
            ==> ?b. abs b <= &6 / &10 /\ &0 < --b * inv z /\
                    &0 < beal_edwards_x (&1,b)`,
  ASM_SMT_TAC[BEAL_EDWARDS_LIFT_END; REAL_LT_INV_EQ; REAL_INV_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the function whose zero is sought.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_LIFT_CONT_SQRT = prove
 (`!(f:real->real) s.
        f real_continuous_on s ==> (\t. sqrt(f t)) real_continuous_on s`,
  ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE; REAL_CONTINUOUS_ON_SQRT; o_DEF]);;

let BEAL_EDWARDS_LIFT_CONT_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW;
    MATCH_MP_TAC BEAL_EDWARDS_LIFT_CONT_SQRT]);;

let BEAL_EDWARDS_LIFT_CONT = prove
 (`!(b:real) (k:real) (x:real) s.
      (\t. beal_edwards_x (&1,b * t) +
           (k * beal_edwards_z (&1,b * t)) pow 2 *
           sqrt(k * beal_edwards_z (&1,b * t)) * x) real_continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_x; beal_edwards_z] THEN
  BEAL_EDWARDS_LIFT_CONT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lift.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_LIFT_REAL = prove
 (`!(z:real) (y:real) (x:real).
        ~(z = &0) /\ &0 <= x /\ z pow 5 + y pow 3 + x pow 2 = &0
        ==> ?P:beal_edwards_point.
                beal_edwards_z P = z /\
                beal_edwards_y P = y /\
                beal_edwards_x P = --x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_EDWARDS_LIFT_SIDE) THEN
  MP_TAC(ISPECL
   [`\t:real. beal_edwards_x (&1,b * t) +
              (inv z * beal_edwards_z (&1,b * t)) pow 2 *
              sqrt(inv z * beal_edwards_z (&1,b * t)) * x`;
    `&0`; `&1`; `&0`] REAL_IVT_INCREASING) THEN
  REWRITE_TAC[BEAL_EDWARDS_LIFT_CONT; REAL_POS; IN_REAL_INTERVAL;
    REAL_MUL_RZERO; REAL_MUL_RID; BEAL_EDWARDS_LIFT_START] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[BEAL_EDWARDS_LIFT_START; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MP_TAC(SPECL [`b:real`; `inv z:real`; `&1`] BEAL_EDWARDS_LIFT_POS) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID; REAL_LT_01; REAL_LE_REFL];
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_LE] THEN ASM_SMT_TAC[BEAL_EDWARDS_LIFT_START];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:real`; `inv z:real`; `t:real`] BEAL_EDWARDS_LIFT_POS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `beal_edwards_z (&1,b * t) =
    z * (inv z * beal_edwards_z (&1,b * t))`
  MP_TAC THENL
   [UNDISCH_TAC `~(z = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SPEC_TAC(`inv z * beal_edwards_z (&1,b * t)`,`w:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?r. &0 < r /\ r pow 12 = w` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `root 12 w` THEN ASM_SMT_TAC[ROOT_POS_LT; REAL_POW_ROOT];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt w = r pow 6` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[SQRT_UNIQUE; REAL_POW_LE];
    ALL_TAC] THEN
  UNDISCH_THEN `r pow 12 = w` (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(r pow 12 = &0) /\ ~(r pow 30 = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_edwards_z (beal_edwards_dil (inv r) (&1,b * t)) = z /\
    beal_edwards_x (beal_edwards_dil (inv r) (&1,b * t)) = --x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_EDWARDS_Z_DIL; BEAL_EDWARDS_X_DIL; REAL_POW_INV] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(r pow 12 = &0)` THEN
      SPEC_TAC(`r pow 12`,`q:real`) THEN CONV_TAC REAL_FIELD;
      UNDISCH_TAC
       `beal_edwards_x (&1,b * t) + (r pow 12) pow 2 * r pow 6 * x = &0` THEN
      REWRITE_TAC[REAL_POW_POW; REAL_MUL_ASSOC; GSYM REAL_POW_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      UNDISCH_TAC `~(r pow 30 = &0)` THEN
      SPEC_TAC(`r pow 30`,`q:real`) THEN
      SPEC_TAC(`beal_edwards_x (&1,b * t)`,`u:real`) THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `beal_edwards_dil (inv r) (&1,b * t)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_EQ_ODD THEN EXISTS_TAC `3` THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `beal_edwards_dil (inv r) (&1,b * t)` BEAL_EDWARDS_SYZYGY) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `z pow 5 + y pow 3 + x pow 2 = &0` THEN
  CONV_TAC REAL_RING);;
