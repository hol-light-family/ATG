(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5) (after Edwards): binary forms of     *)
(* degree twelve in a polar basis, the changes of frame (swap, scale,        *)
(* shear), the evaluation of a form and of its Hessian, and the two          *)
(* universal charts.                                                         *)
(*                                                                           *)
(* The form with coefficients (a0,...,a12) is the binary form                *)
(*   sum over i of (binom(12,i) / w(i)) * a_i * s^(12-i) * t^i,              *)
(* with w(i) = 1 except w(6) = 7 (a slightly modified polar basis).          *)
(* - swap exchanges the two vectors of the frame; scale v a multiplies the   *)
(*   second vector of the frame by a (slot i is multiplied by a^i); shear v  *)
(*   a adds a times the first vector to the second.                          *)
(* - eval v m n is the pair (value of the form at (m,n), value of its        *)
(*   normalized Hessian at (m,n)); the second argument is a natural number   *)
(*   (in the formulas it is &n).                                             *)
(* - chartz x y z, charty x y z: the form in the frame (P, rotated           *)
(*   normalized gradient at P of the form Z, resp. of its Hessian Y), as     *)
(*   formulas in the invariants x, y, z at P (Beal/beal_edwards_klein.ml:    *)
(*   BEAL_EDWARDS_POLAR_WZ, BEAL_EDWARDS_POLAR_WY).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A form is a 13-tuple (a0,...,a12): types beal_edwards_form_int and      *)
(*   beal_edwards_form_real (type abbreviations). The operations are needed  *)
(*   for integer and for real coefficients, and HOL has no generic ring      *)
(*   type, so every operation exists twice: beal_edwards_..._int and         *)
(*   beal_edwards_..._real, with the same formula; beal_edwards_swap is      *)
(*   polymorphic.                                                            *)
(* - The cast of an integral form into the reals is beal_edwards_map. That   *)
(*   it commutes with the operations is the lemmas BEAL_EDWARDS_MAP_...;     *)
(*   they also check the two copies of each formula against each other.      *)
(* - Equality of forms is componentwise (PAIR_EQ) and quantification over    *)
(*   forms is quantification over thirteen components (FORALL_PAIR_THM).     *)
(*                                                                           *)
(* Priority: num (integer and real quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

new_type_abbrev("beal_edwards_form_int",
 `:int#int#int#int#int#int#int#int#int#int#int#int#int`);;

new_type_abbrev("beal_edwards_form_real",
 `:real#real#real#real#real#real#real#real#real#real#real#real#real`);;

(* ------------------------------------------------------------------------- *)
(* Swap of the two vectors of the frame; the cast of an integral form.       *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_swap = new_definition
 `beal_edwards_swap
    (a0:A,a1:A,a2:A,a3:A,a4:A,a5:A,a6:A,
     a7:A,a8:A,a9:A,a10:A,a11:A,a12:A) =
    (a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,a0)`;;

let beal_edwards_map = new_definition
 `beal_edwards_map
    (a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
     a9:int,a10:int,a11:int,a12:int) =
    (real_of_int a0, real_of_int a1, real_of_int a2, real_of_int a3,
     real_of_int a4, real_of_int a5, real_of_int a6, real_of_int a7,
     real_of_int a8, real_of_int a9, real_of_int a10, real_of_int a11,
     real_of_int a12)`;;

(* ------------------------------------------------------------------------- *)
(* Scaling the second vector of the frame.                                   *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_scale_int = new_definition
 `beal_edwards_scale_int
    (a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
     a9:int,a10:int,a11:int,a12:int) (a:int) =
   (a pow 0 * a0,
    a pow 1 * a1,
    a pow 2 * a2,
    a pow 3 * a3,
    a pow 4 * a4,
    a pow 5 * a5,
    a pow 6 * a6,
    a pow 7 * a7,
    a pow 8 * a8,
    a pow 9 * a9,
    a pow 10 * a10,
    a pow 11 * a11,
    a pow 12 * a12)`;;

let beal_edwards_scale_real = new_definition
 `beal_edwards_scale_real
    (a0:real,a1:real,a2:real,a3:real,a4:real,a5:real,a6:real,a7:real,a8:real,
     a9:real,a10:real,a11:real,a12:real) (a:real) =
   (a pow 0 * a0,
    a pow 1 * a1,
    a pow 2 * a2,
    a pow 3 * a3,
    a pow 4 * a4,
    a pow 5 * a5,
    a pow 6 * a6,
    a pow 7 * a7,
    a pow 8 * a8,
    a pow 9 * a9,
    a pow 10 * a10,
    a pow 11 * a11,
    a pow 12 * a12)`;;

(* ------------------------------------------------------------------------- *)
(* Adding a times the first vector of the frame to the second: slot i is the *)
(* sum over j <= i of (binom(i,j) * w(i) / w(j)) * a^(i-j) * a_j.            *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_shear_int = new_definition
 `beal_edwards_shear_int
    (a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
     a9:int,a10:int,a11:int,a12:int) (a:int) =
   (a0,
    a1 + a * a0,
    a2 + a * (&2 * a1 + a * a0),
    a3 + a * (&3 * a2 + a * (&3 * a1 + a * a0)),
    a4 + a * (&4 * a3 + a * (&6 * a2 + a * (&4 * a1 + a * a0))),
    a5 + a * (&5 * a4 + a * (&10 * a3 + a * (&10 * a2 + a * (&5 * a1
      + a * a0)))),
    a6 + a * (&42 * a5 + a * (&105 * a4 + a * (&140 * a3 + a * (&105 * a2
      + a * (&42 * a1 + a * (&7 * a0)))))),
    a7 + a * (a6 + a * (&21 * a5 + a * (&35 * a4 + a * (&35 * a3
      + a * (&21 * a2 + a * (&7 * a1 + a * a0)))))),
    a8 + a * (&8 * a7 + a * (&4 * a6 + a * (&56 * a5 + a * (&70 * a4
      + a * (&56 * a3 + a * (&28 * a2 + a * (&8 * a1 + a * a0))))))),
    a9 + a * (&9 * a8 + a * (&36 * a7 + a * (&12 * a6 + a * (&126 * a5
      + a * (&126 * a4 + a * (&84 * a3 + a * (&36 * a2 + a * (&9 * a1
      + a * a0)))))))),
    a10 + a * (&10 * a9 + a * (&45 * a8 + a * (&120 * a7 + a * (&30 * a6
      + a * (&252 * a5 + a * (&210 * a4 + a * (&120 * a3 + a * (&45 * a2
      + a * (&10 * a1 + a * a0))))))))),
    a11 + a * (&11 * a10 + a * (&55 * a9 + a * (&165 * a8 + a * (&330 * a7
      + a * (&66 * a6 + a * (&462 * a5 + a * (&330 * a4 + a * (&165 * a3
      + a * (&55 * a2 + a * (&11 * a1 + a * a0)))))))))),
    a12 + a * (&12 * a11 + a * (&66 * a10 + a * (&220 * a9 + a * (&495 * a8
      + a * (&792 * a7 + a * (&132 * a6 + a * (&792 * a5 + a * (&495 * a4
      + a * (&220 * a3 + a * (&66 * a2 + a * (&12 * a1 + a * a0))))))))))))`;;

let beal_edwards_shear_real = new_definition
 `beal_edwards_shear_real
    (a0:real,a1:real,a2:real,a3:real,a4:real,a5:real,a6:real,a7:real,a8:real,
     a9:real,a10:real,a11:real,a12:real) (a:real) =
   (a0,
    a1 + a * a0,
    a2 + a * (&2 * a1 + a * a0),
    a3 + a * (&3 * a2 + a * (&3 * a1 + a * a0)),
    a4 + a * (&4 * a3 + a * (&6 * a2 + a * (&4 * a1 + a * a0))),
    a5 + a * (&5 * a4 + a * (&10 * a3 + a * (&10 * a2 + a * (&5 * a1
      + a * a0)))),
    a6 + a * (&42 * a5 + a * (&105 * a4 + a * (&140 * a3 + a * (&105 * a2
      + a * (&42 * a1 + a * (&7 * a0)))))),
    a7 + a * (a6 + a * (&21 * a5 + a * (&35 * a4 + a * (&35 * a3
      + a * (&21 * a2 + a * (&7 * a1 + a * a0)))))),
    a8 + a * (&8 * a7 + a * (&4 * a6 + a * (&56 * a5 + a * (&70 * a4
      + a * (&56 * a3 + a * (&28 * a2 + a * (&8 * a1 + a * a0))))))),
    a9 + a * (&9 * a8 + a * (&36 * a7 + a * (&12 * a6 + a * (&126 * a5
      + a * (&126 * a4 + a * (&84 * a3 + a * (&36 * a2 + a * (&9 * a1
      + a * a0)))))))),
    a10 + a * (&10 * a9 + a * (&45 * a8 + a * (&120 * a7 + a * (&30 * a6
      + a * (&252 * a5 + a * (&210 * a4 + a * (&120 * a3 + a * (&45 * a2
      + a * (&10 * a1 + a * a0))))))))),
    a11 + a * (&11 * a10 + a * (&55 * a9 + a * (&165 * a8 + a * (&330 * a7
      + a * (&66 * a6 + a * (&462 * a5 + a * (&330 * a4 + a * (&165 * a3
      + a * (&55 * a2 + a * (&11 * a1 + a * a0)))))))))),
    a12 + a * (&12 * a11 + a * (&66 * a10 + a * (&220 * a9 + a * (&495 * a8
      + a * (&792 * a7 + a * (&132 * a6 + a * (&792 * a5 + a * (&495 * a4
      + a * (&220 * a3 + a * (&66 * a2 + a * (&12 * a1 + a * a0))))))))))))`;;

(* ------------------------------------------------------------------------- *)
(* Evaluation of the form and of its Hessian: contraction of the symmetric   *)
(* 12-tensor with ten copies of (m,n) gives a 2 by 2 matrix (a b; b c); the  *)
(* form is its value at (m,n), the Hessian its determinant.                  *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_hor10_int = new_definition
 `beal_edwards_hor10_int (m:int) (n:num) (c0:int) (c1:int) (c2:int) (c3:int)
    (c4:int) (c5:int) (c6:int) (c7:int) (c8:int) (c9:int) (c10:int) =
    m pow 10 * c0 + &n * (m pow 9 * c1 + &n * (m pow 8 * c2
    + &n * (m pow 7 * c3 + &n * (m pow 6 * c4 + &n * (m pow 5 * c5
    + &n * (m pow 4 * c6 + &n * (m pow 3 * c7 + &n * (m pow 2 * c8
    + &n * (m pow 1 * c9 + &n * c10)))))))))`;;

let beal_edwards_hor10_real = new_definition
 `beal_edwards_hor10_real (m:real) (n:num) (c0:real) (c1:real) (c2:real)
    (c3:real) (c4:real) (c5:real) (c6:real) (c7:real) (c8:real) (c9:real)
    (c10:real) =
    m pow 10 * c0 + &n * (m pow 9 * c1 + &n * (m pow 8 * c2
    + &n * (m pow 7 * c3 + &n * (m pow 6 * c4 + &n * (m pow 5 * c5
    + &n * (m pow 4 * c6 + &n * (m pow 3 * c7 + &n * (m pow 2 * c8
    + &n * (m pow 1 * c9 + &n * c10)))))))))`;;

let beal_edwards_eval_int = new_definition
 `beal_edwards_eval_int
    (a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
     a9:int,a10:int,a11:int,a12:int) (m:int) (n:num) =
    let a = beal_edwards_hor10_int m n a0 (&10 * a1) (&45 * a2) (&120 * a3)
          (&210 * a4) (&252 * a5) (&30 * a6) (&120 * a7) (&45 * a8) (&10 *
          a9) a10 in
    let b = beal_edwards_hor10_int m n a1 (&10 * a2) (&45 * a3) (&120 * a4)
          (&210 * a5) (&36 * a6) (&210 * a7) (&120 * a8) (&45 * a9) (&10 *
          a10) a11 in
    let c = beal_edwards_hor10_int m n a2 (&10 * a3) (&45 * a4) (&120 * a5)
          (&30 * a6) (&252 * a7) (&210 * a8) (&120 * a9) (&45 * a10) (&10 *
          a11) a12 in
    (m pow 2 * a + &n * (&2 * (m * b)) + &n * (&n * c),
     a * c - b pow 2)`;;

let beal_edwards_eval_real = new_definition
 `beal_edwards_eval_real
    (a0:real,a1:real,a2:real,a3:real,a4:real,a5:real,a6:real,a7:real,a8:real,
     a9:real,a10:real,a11:real,a12:real) (m:real) (n:num) =
    let a = beal_edwards_hor10_real m n a0 (&10 * a1) (&45 * a2) (&120 * a3)
          (&210 * a4) (&252 * a5) (&30 * a6) (&120 * a7) (&45 * a8) (&10 *
          a9) a10 in
    let b = beal_edwards_hor10_real m n a1 (&10 * a2) (&45 * a3) (&120 * a4)
          (&210 * a5) (&36 * a6) (&210 * a7) (&120 * a8) (&45 * a9) (&10 *
          a10) a11 in
    let c = beal_edwards_hor10_real m n a2 (&10 * a3) (&45 * a4) (&120 * a5)
          (&30 * a6) (&252 * a7) (&210 * a8) (&120 * a9) (&45 * a10) (&10 *
          a11) a12 in
    (m pow 2 * a + &n * (&2 * (m * b)) + &n * (&n * c),
     a * c - b pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* The two universal charts.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_chartz_int = new_definition
 `beal_edwards_chartz_int (x:int) (y:int) (z:int) =
   (z,
    (&0:int),
    y * z,
    &2 * (x * z),
    --(&3 * (y pow 2 * z)),
    --(&4 * (x * y * z)),
    &35 * (y pow 3 * z) + &80 * z pow 6,
    &6 * (x * y pow 2 * z),
    --(&7 * (y pow 4 * z)) + &128 * (y * z pow 6),
    --(&8 * (x * y pow 3 * z)) + &640 * (x * z pow 6),
    &9 * (y pow 5 * z) - &2016 * (y pow 2 * z pow 6),
    &10 * (x * y pow 4 * z) - &5120 * (x * y * z pow 6),
    --(&11 * (y pow 6 * z)) + &11264 * (y pow 3 * z pow 6)
      + &102400 * z pow 11)`;;

let beal_edwards_chartz_real = new_definition
 `beal_edwards_chartz_real (x:real) (y:real) (z:real) =
   (z,
    (&0:real),
    y * z,
    &2 * (x * z),
    --(&3 * (y pow 2 * z)),
    --(&4 * (x * y * z)),
    &35 * (y pow 3 * z) + &80 * z pow 6,
    &6 * (x * y pow 2 * z),
    --(&7 * (y pow 4 * z)) + &128 * (y * z pow 6),
    --(&8 * (x * y pow 3 * z)) + &640 * (x * z pow 6),
    &9 * (y pow 5 * z) - &2016 * (y pow 2 * z pow 6),
    &10 * (x * y pow 4 * z) - &5120 * (x * y * z pow 6),
    --(&11 * (y pow 6 * z)) + &11264 * (y pow 3 * z pow 6)
      + &102400 * z pow 11)`;;

let beal_edwards_charty_int = new_definition
 `beal_edwards_charty_int (x:int) (y:int) (z:int) =
   (z,
    --x,
    --(z pow 4),
    x * z pow 3,
    &4 * (y pow 3 * z pow 2) + z pow 7,
    --(&12 * (x * y pow 3 * z)) - x * z pow 6,
    --(&144 * y pow 6) - &196 * (y pow 3 * z pow 5) - &7 * z pow 10,
    &52 * (x * y pow 3 * z pow 4) + x * z pow 9,
    --(&48 * (y pow 6 * z pow 3)) + &88 * (y pow 3 * z pow 8) + z pow 13,
    &432 * (x * y pow 6 * z pow 2) - &136 * (x * y pow 3 * z pow 7)
      - x * z pow 12,
    &3456 * (y pow 9 * z) + &1232 * (y pow 6 * z pow 6)
      - &200 * (y pow 3 * z pow 11) - z pow 16,
    --(&20736 * (x * y pow 9)) - &3312 * (x * y pow 6 * z pow 5)
      + &280 * (x * y pow 3 * z pow 10) + x * z pow 15,
    --(&98496 * (y pow 9 * z pow 4)) - &6992 * (y pow 6 * z pow 9)
      + &380 * (y pow 3 * z pow 14) + z pow 19)`;;

let beal_edwards_charty_real = new_definition
 `beal_edwards_charty_real (x:real) (y:real) (z:real) =
   (z,
    --x,
    --(z pow 4),
    x * z pow 3,
    &4 * (y pow 3 * z pow 2) + z pow 7,
    --(&12 * (x * y pow 3 * z)) - x * z pow 6,
    --(&144 * y pow 6) - &196 * (y pow 3 * z pow 5) - &7 * z pow 10,
    &52 * (x * y pow 3 * z pow 4) + x * z pow 9,
    --(&48 * (y pow 6 * z pow 3)) + &88 * (y pow 3 * z pow 8) + z pow 13,
    &432 * (x * y pow 6 * z pow 2) - &136 * (x * y pow 3 * z pow 7)
      - x * z pow 12,
    &3456 * (y pow 9 * z) + &1232 * (y pow 6 * z pow 6)
      - &200 * (y pow 3 * z pow 11) - z pow 16,
    --(&20736 * (x * y pow 9)) - &3312 * (x * y pow 6 * z pow 5)
      + &280 * (x * y pow 3 * z pow 10) + x * z pow 15,
    --(&98496 * (y pow 9 * z pow 4)) - &6992 * (y pow 6 * z pow 9)
      + &380 * (y pow 3 * z pow 14) + z pow 19)`;;

(* ------------------------------------------------------------------------- *)
(* The cast commutes with the operations.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_MAP_SWAP = prove
 (`!v:beal_edwards_form_int.
        beal_edwards_map (beal_edwards_swap v) =
        beal_edwards_swap (beal_edwards_map v)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_swap; beal_edwards_map]);;

let BEAL_EDWARDS_MAP_SCALE = prove
 (`!(v:beal_edwards_form_int) (a:int).
        beal_edwards_map (beal_edwards_scale_int v a) =
        beal_edwards_scale_real (beal_edwards_map v) (real_of_int a)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_scale_int; beal_edwards_map;
              beal_edwards_scale_real; int_mul_th; int_pow_th]);;

let BEAL_EDWARDS_MAP_SHEAR = prove
 (`!(v:beal_edwards_form_int) (a:int).
        beal_edwards_map (beal_edwards_shear_int v a) =
        beal_edwards_shear_real (beal_edwards_map v) (real_of_int a)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_shear_int; beal_edwards_map;
              beal_edwards_shear_real; int_add_th; int_mul_th;
              int_of_num_th]);;

let BEAL_EDWARDS_MAP_EVAL = prove
 (`!(v:beal_edwards_form_int) (m:int) (n:num).
        (real_of_int (FST (beal_edwards_eval_int v m n)),
         real_of_int (SND (beal_edwards_eval_int v m n))) =
        beal_edwards_eval_real (beal_edwards_map v) (real_of_int m) n`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_edwards_eval_int; beal_edwards_map;
              beal_edwards_eval_real] THEN
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[beal_edwards_hor10_int; beal_edwards_hor10_real; int_add_th;
    int_sub_th; int_mul_th; int_pow_th;
              int_of_num_th]);;

let BEAL_EDWARDS_MAP_CHARTZ = prove
 (`!(x:int) (y:int) (z:int).
        beal_edwards_map (beal_edwards_chartz_int x y z) =
        beal_edwards_chartz_real (real_of_int x) (real_of_int y)
                                 (real_of_int z)`,
  REWRITE_TAC[beal_edwards_chartz_int; beal_edwards_map;
              beal_edwards_chartz_real; int_add_th; int_sub_th; int_mul_th;
              int_neg_th; int_pow_th; int_of_num_th]);;

let BEAL_EDWARDS_MAP_CHARTY = prove
 (`!(x:int) (y:int) (z:int).
        beal_edwards_map (beal_edwards_charty_int x y z) =
        beal_edwards_charty_real (real_of_int x) (real_of_int y)
                                 (real_of_int z)`,
  REWRITE_TAC[beal_edwards_charty_int; beal_edwards_map;
              beal_edwards_charty_real; int_add_th; int_sub_th; int_mul_th;
              int_neg_th; int_pow_th; int_of_num_th]);;
