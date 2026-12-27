(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the icosahedral forms of Klein on   *)
(* the real plane, the polar coefficients of the form of degree twelve, and  *)
(* their identities.                                                         *)
(*                                                                           *)
(* The statements of this file are polynomial identities; the ordinary       *)
(* normalizer REAL_POLY_CONV proves all of them: no special normalizer is    *)
(* needed. Sizes: BEAL_EDWARDS_POLAR_WY is thirteen identities in two        *)
(* variables, degree up to 228, coefficients up to 286 bits;                 *)
(* BEAL_EDWARDS_POLAR_WZ has degree up to 132; BEAL_EDWARDS_EVAL_POLAR is    *)
(* two identities in six variables, degree 44, 565 monomials.                *)
(*                                                                           *)
(* - The constants have the prefix beal_edwards_, omitted in these notes.    *)
(* - A point is a pair of reals (type beal_edwards_point); add, dil, det are *)
(*   the sum, the multiple by a real and the determinant of two points. The  *)
(*   definitions name the components of their arguments directly (u,v) and   *)
(*   (a,b).                                                                  *)
(* - z, y, x are the forms Z, Y, X of degrees 12, 20, 30 with                *)
(*   Z^5 + Y^3 + X^2 = 0 (BEAL_EDWARDS_SYZYGY); wz P = (-Z_v, Z_u)/12 and    *)
(*   wy P = (-Y_v, Y_u)/20 are the rotated normalized gradients.             *)
(* - polar P Q is the form of degree twelve s, t |-> Z(s P + t Q) in the     *)
(*   polar basis of Beal/beal_edwards_form.ml: slot 0 is Z P, slot 12 is     *)
(*   Z Q, slot i <= 6 is the polar coefficient number i of P, Q              *)
(*   (beal_edwards_polar_coeff1 to _polar_coeff6), slot 12 - i that of Q, P. *)
(* - partner P a b = a wz P + b wy P: the second vector of the frame built   *)
(*   from a solution.                                                        *)
(* - The identities proved here check the formulas of z, y, x, wz, wy and of *)
(*   the six polar coefficients against each other and against the charts    *)
(*   and the operations of Beal/beal_edwards_form.ml.                        *)
(*                                                                           *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_edwards_form.ml";;

prioritize_real();;
prioritize_num();;

new_type_abbrev("beal_edwards_point",`:real#real`);;

(* ------------------------------------------------------------------------- *)
(* Points of the plane.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_add = new_definition
 `beal_edwards_add (u1:real,v1:real) (u2:real,v2:real) =
    (u1 + u2,v1 + v2)`;;

let beal_edwards_dil = new_definition
 `beal_edwards_dil (a:real) (u:real,v:real) = (a * u,a * v)`;;

let beal_edwards_det = new_definition
 `beal_edwards_det (u1:real,v1:real) (u2:real,v2:real) =
    u1 * v2 - v1 * u2`;;

(* ------------------------------------------------------------------------- *)
(* The icosahedral forms and the rotated gradients.                          *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_z = new_definition
 `beal_edwards_z (u:real,v:real) =
    (-- &1728) * (u pow 11 * v + &11 * u pow 6 * v pow 6 - u * v pow 11)`;;

let beal_edwards_y = new_definition
 `beal_edwards_y (u:real,v:real) =
    (-- &20736) * (u pow 20 - &228 * u pow 15 * v pow 5
    + &494 * u pow 10 * v pow 10 + &228 * u pow 5 * v pow 15 + v pow 20)`;;

let beal_edwards_x = new_definition
 `beal_edwards_x (u:real,v:real) =
    &2985984 * (--(u pow 30) - &522 * u pow 25 * v pow 5
    + &10005 * u pow 20 * v pow 10 + &10005 * u pow 10 * v pow 20
    + &522 * u pow 5 * v pow 25 - v pow 30)`;;

let beal_edwards_wz = new_definition
 `beal_edwards_wz (u:real,v:real) =
    (&144 * (u pow 11 + &66 * u pow 6 * v pow 5 - &11 * u * v pow 10),
     (-- &144) * (&11 * u pow 10 * v + &66 * u pow 5 * v pow 6 - v pow 11))`;;

let beal_edwards_wy = new_definition
 `beal_edwards_wy (u:real,v:real) =
    (&20736 * v pow 4 * ((-- &57) * u pow 15 + &247 * u pow 10 * v pow 5
     + &171 * u pow 5 * v pow 10 + v pow 15),
     &20736 * u pow 4 * (--(u pow 15) + &171 * u pow 10 * v pow 5
     - &247 * u pow 5 * v pow 10 - &57 * v pow 15))`;;

(* ------------------------------------------------------------------------- *)
(* Polar coefficients of the form of degree twelve: in Z(s P + t Q) the      *)
(* coefficient of s^(12-i) t^i is binom(12,i) times the polar coefficient,   *)
(* divided by seven when i = 6.                                              *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_polar_coeff1 = new_definition
 `beal_edwards_polar_coeff1 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&11 * a * u pow 10 * v + &66 * a * u pow 5 * v pow 6
    - a * v pow 11 + b * u pow 11 + &66 * b * u pow 6 * v pow 5
    - &11 * b * u * v pow 10)`;;

let beal_edwards_polar_coeff2 = new_definition
 `beal_edwards_polar_coeff2 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&10 * a pow 2 * u pow 9 * v
    + &30 * a pow 2 * u pow 4 * v pow 6 + &2 * a * b * u pow 10
    + &72 * a * b * u pow 5 * v pow 5 - &2 * a * b * v pow 10
    + &30 * b pow 2 * u pow 6 * v pow 4 - &10 * b pow 2 * u * v pow 9)`;;

let beal_edwards_polar_coeff3 = new_definition
 `beal_edwards_polar_coeff3 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&9 * a pow 3 * u pow 8 * v
    + &12 * a pow 3 * u pow 3 * v pow 6 + &3 * a pow 2 * b * u pow 9
    + &54 * a pow 2 * b * u pow 4 * v pow 5
    + &54 * a * b pow 2 * u pow 5 * v pow 4 - &3 * a * b pow 2 * v pow 9
    + &12 * b pow 3 * u pow 6 * v pow 3 - &9 * b pow 3 * u * v pow 8)`;;

let beal_edwards_polar_coeff4 = new_definition
 `beal_edwards_polar_coeff4 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&8 * a pow 4 * u pow 7 * v
    + &4 * a pow 4 * u pow 2 * v pow 6 + &4 * a pow 3 * b * u pow 8
    + &32 * a pow 3 * b * u pow 3 * v pow 5
    + &60 * a pow 2 * b pow 2 * u pow 4 * v pow 4
    + &32 * a * b pow 3 * u pow 5 * v pow 3 - &4 * a * b pow 3 * v pow 8
    + &4 * b pow 4 * u pow 6 * v pow 2 - &8 * b pow 4 * u * v pow 7)`;;

let beal_edwards_polar_coeff5 = new_definition
 `beal_edwards_polar_coeff5 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&7 * a pow 5 * u pow 6 * v + a pow 5 * u * v pow 6
    + &5 * a pow 4 * b * u pow 7 + &15 * a pow 4 * b * u pow 2 * v pow 5
    + &50 * a pow 3 * b pow 2 * u pow 3 * v pow 4
    + &50 * a pow 2 * b pow 3 * u pow 4 * v pow 3
    + &15 * a * b pow 4 * u pow 5 * v pow 2 - &5 * a * b pow 4 * v pow 7
    + b pow 5 * u pow 6 * v - &7 * b pow 5 * u * v pow 6)`;;

let beal_edwards_polar_coeff6 = new_definition
 `beal_edwards_polar_coeff6 (u:real,v:real) (a:real,b:real) =
    (-- &144) * (&42 * a pow 6 * u pow 5 * v + a pow 6 * v pow 6
    + &42 * a pow 5 * b * u pow 6 + &36 * a pow 5 * b * u * v pow 5
    + &225 * a pow 4 * b pow 2 * u pow 2 * v pow 4
    + &400 * a pow 3 * b pow 3 * u pow 3 * v pow 3
    + &225 * a pow 2 * b pow 4 * u pow 4 * v pow 2
    + &36 * a * b pow 5 * u pow 5 * v - &42 * a * b pow 5 * v pow 6
    + b pow 6 * u pow 6 - &42 * b pow 6 * u * v pow 5)`;;

let beal_edwards_polar = new_definition
 `beal_edwards_polar (P:beal_edwards_point) (Q:beal_edwards_point) =
    (beal_edwards_z P,
     beal_edwards_polar_coeff1 P Q,
     beal_edwards_polar_coeff2 P Q,
     beal_edwards_polar_coeff3 P Q,
     beal_edwards_polar_coeff4 P Q,
     beal_edwards_polar_coeff5 P Q,
     beal_edwards_polar_coeff6 P Q,
     beal_edwards_polar_coeff5 Q P,
     beal_edwards_polar_coeff4 Q P,
     beal_edwards_polar_coeff3 Q P,
     beal_edwards_polar_coeff2 Q P,
     beal_edwards_polar_coeff1 Q P,
     beal_edwards_z Q)`;;

(* Candidate second vector of the frame constructed from a solution.         *)

let beal_edwards_partner = new_definition
 `beal_edwards_partner (P:beal_edwards_point) (a:real) (b:real) =
    beal_edwards_add (beal_edwards_dil a (beal_edwards_wz P))
                     (beal_edwards_dil b (beal_edwards_wy P))`;;

(* ------------------------------------------------------------------------- *)
(* The tactic for the identities: unfold everything, split the equations of  *)
(* points and of forms into their components, normalize both sides.          *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_klein_defs =
 [beal_edwards_add; beal_edwards_dil; beal_edwards_det;
  beal_edwards_z; beal_edwards_y; beal_edwards_x;
  beal_edwards_wz; beal_edwards_wy;
  beal_edwards_polar_coeff1; beal_edwards_polar_coeff2;
  beal_edwards_polar_coeff3; beal_edwards_polar_coeff4;
  beal_edwards_polar_coeff5; beal_edwards_polar_coeff6;
  beal_edwards_polar; beal_edwards_partner];;

let beal_edwards_form_real_defs =
 [beal_edwards_swap; beal_edwards_scale_real; beal_edwards_shear_real;
  beal_edwards_hor10_real; beal_edwards_eval_real;
  beal_edwards_chartz_real; beal_edwards_charty_real];;

let BEAL_EDWARDS_IDENT_TAC:tactic =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC beal_edwards_klein_defs THEN
  REWRITE_TAC beal_edwards_form_real_defs THEN
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV REAL_POLY_CONV) THEN REFL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Identities of the forms.                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SYZYGY = prove
 (`!P:beal_edwards_point.
        beal_edwards_z P pow 5 + beal_edwards_y P pow 3 +
        beal_edwards_x P pow 2 = &0`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Z_DIL = prove
 (`!(a:real) (P:beal_edwards_point).
        beal_edwards_z (beal_edwards_dil a P) =
        a pow 12 * beal_edwards_z P`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Y_DIL = prove
 (`!(a:real) (P:beal_edwards_point).
        beal_edwards_y (beal_edwards_dil a P) =
        a pow 20 * beal_edwards_y P`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_HESSIAN = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_y P * beal_edwards_det P Q pow 2 =
        beal_edwards_z P * beal_edwards_polar_coeff2 P Q -
        beal_edwards_polar_coeff1 P Q pow 2`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_JACOBIAN = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        &2 * (beal_edwards_det P Q pow 3 * beal_edwards_x P) =
        beal_edwards_z P *
        (beal_edwards_z P * beal_edwards_polar_coeff3 P Q -
         beal_edwards_polar_coeff1 P Q * beal_edwards_polar_coeff2 P Q) -
        &2 * beal_edwards_polar_coeff1 P Q *
        (beal_edwards_y P * beal_edwards_det P Q pow 2)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_TRANSVECTANT = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_z P * beal_edwards_polar_coeff4 P Q -
        &4 * beal_edwards_polar_coeff1 P Q * beal_edwards_polar_coeff3 P Q +
        &3 * beal_edwards_polar_coeff2 P Q pow 2 = &0`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_DET_PARTNER = prove
 (`!(P:beal_edwards_point) (a:real) (b:real).
        beal_edwards_det P (beal_edwards_partner P a b) =
        a * beal_edwards_z P + b * beal_edwards_y P`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Z_PARTNER = prove
 (`!(P:beal_edwards_point) (a:real) (b:real).
        beal_edwards_dil (beal_edwards_z P) (beal_edwards_partner P a b) =
        beal_edwards_add
          (beal_edwards_dil (a * beal_edwards_z P + b * beal_edwards_y P)
                            (beal_edwards_wz P))
          (beal_edwards_dil (--b * beal_edwards_x P) P)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Y_PARTNER = prove
 (`!(P:beal_edwards_point) (a:real) (b:real).
        beal_edwards_dil (beal_edwards_y P) (beal_edwards_partner P a b) =
        beal_edwards_add
          (beal_edwards_dil (a * beal_edwards_z P + b * beal_edwards_y P)
                            (beal_edwards_wy P))
          (beal_edwards_dil (a * beal_edwards_x P) P)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Z_VECTOR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_dil (beal_edwards_z P) Q =
        beal_edwards_add
          (beal_edwards_dil (beal_edwards_det P Q) (beal_edwards_wz P))
          (beal_edwards_dil (beal_edwards_polar_coeff1 P Q) P)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_Y_VECTOR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_dil
          (&2 * beal_edwards_y P * beal_edwards_det P Q pow 2) Q =
        beal_edwards_add
          (beal_edwards_dil (&2)
             (beal_edwards_dil
                (beal_edwards_det P Q pow 2 * beal_edwards_det P Q)
                (beal_edwards_wy P)))
          (beal_edwards_dil
             (beal_edwards_z P * beal_edwards_polar_coeff3 P Q -
              beal_edwards_polar_coeff1 P Q * beal_edwards_polar_coeff2 P Q)
             P)`,
  BEAL_EDWARDS_IDENT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Identities of the polar form: changes of frame, the two charts, values.   *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SWAP_POLAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_polar Q P = beal_edwards_swap (beal_edwards_polar P Q)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_SCALE_POLAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (a:real).
        beal_edwards_polar P (beal_edwards_dil a Q) =
        beal_edwards_scale_real (beal_edwards_polar P Q) a`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_SHEAR_POLAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (a:real).
        beal_edwards_polar P (beal_edwards_add Q (beal_edwards_dil a P)) =
        beal_edwards_shear_real (beal_edwards_polar P Q) a`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_POLAR_WZ = prove
 (`!P:beal_edwards_point.
        beal_edwards_polar P (beal_edwards_wz P) =
        beal_edwards_chartz_real (beal_edwards_x P) (beal_edwards_y P)
                                 (beal_edwards_z P)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_POLAR_WY = prove
 (`!P:beal_edwards_point.
        beal_edwards_polar P (beal_edwards_wy P) =
        beal_edwards_charty_real (beal_edwards_x P) (beal_edwards_y P)
                                 (beal_edwards_z P)`,
  BEAL_EDWARDS_IDENT_TAC);;

let BEAL_EDWARDS_EVAL_POLAR = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point) (m:real) (n:num).
        beal_edwards_eval_real (beal_edwards_polar P Q) m n =
        (beal_edwards_z
           (beal_edwards_add (beal_edwards_dil m P)
                             (beal_edwards_dil (&n) Q)),
         beal_edwards_y
           (beal_edwards_add (beal_edwards_dil m P)
                             (beal_edwards_dil (&n) Q)) *
         beal_edwards_det P Q pow 2)`,
  BEAL_EDWARDS_IDENT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A change of sign of the second vector acts on the charts through x.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SCALE_CHARTZ = prove
 (`!(x:real) (y:real) (z:real) (a:real).
        a pow 2 = &1
        ==> beal_edwards_scale_real (beal_edwards_chartz_real x y z) a =
            beal_edwards_chartz_real (a * x) y z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_RING
   `a pow 2 = &1 ==> a = &1 \/ a = -- &1`)) THEN
  ASM_SMT_TAC[beal_edwards_scale_real; beal_edwards_chartz_real]);;

let BEAL_EDWARDS_SCALE_CHARTY = prove
 (`!(x:real) (y:real) (z:real) (a:real).
        a pow 2 = &1
        ==> beal_edwards_scale_real (beal_edwards_charty_real x y z) a =
            beal_edwards_charty_real (a * x) y z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_RING
   `a pow 2 = &1 ==> a = &1 \/ a = -- &1`)) THEN
  REWRITE_TAC[beal_edwards_scale_real; beal_edwards_charty_real] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form of a frame of determinant +1 or -1 is recovered from the         *)
(* invariants at P: from its slot 1 through the chart Z, and from its slots  *)
(* 1, 2, 3 through the chart Y.                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_RECOVERZ = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_det P Q pow 2 = &1
        ==> beal_edwards_scale_real (beal_edwards_polar P Q)
                                    (beal_edwards_z P) =
            beal_edwards_shear_real
              (beal_edwards_chartz_real
                 (beal_edwards_det P Q * beal_edwards_x P)
                 (beal_edwards_y P) (beal_edwards_z P))
              (beal_edwards_polar_coeff1 P Q)`,
  ASM_SMT_TAC[BEAL_EDWARDS_SCALE_POLAR; BEAL_EDWARDS_Z_VECTOR;
    BEAL_EDWARDS_SHEAR_POLAR; BEAL_EDWARDS_POLAR_WZ;
      BEAL_EDWARDS_SCALE_CHARTZ]);;

let BEAL_EDWARDS_RECOVERY = prove
 (`!(P:beal_edwards_point) (Q:beal_edwards_point).
        beal_edwards_det P Q pow 2 = &1
        ==> beal_edwards_scale_real (beal_edwards_polar P Q)
                                    (&2 * beal_edwards_y P) =
            beal_edwards_shear_real
              (beal_edwards_scale_real
                 (beal_edwards_charty_real
                    (beal_edwards_det P Q * beal_edwards_x P)
                    (beal_edwards_y P) (beal_edwards_z P))
                 (&2))
              (beal_edwards_z P * beal_edwards_polar_coeff3 P Q -
               beal_edwards_polar_coeff1 P Q *
               beal_edwards_polar_coeff2 P Q)`,
  ASM_SMT_TAC[BEAL_EDWARDS_Y_VECTOR; REAL_MUL_RID; REAL_MUL_LID;
    BEAL_EDWARDS_SCALE_POLAR; BEAL_EDWARDS_SHEAR_POLAR; BEAL_EDWARDS_POLAR_WY;
    BEAL_EDWARDS_SCALE_CHARTY]);;
