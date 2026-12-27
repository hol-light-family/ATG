(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the shared formulas of the Klein    *)
(* quartic development.                                                      *)
(*                                                                           *)
(* Definitions only (no theorem).                                            *)
(*                                                                           *)
(* The predicate beal_klein_solution; vectors (beal_klein_vec_neg, _add,     *)
(* _sub, _scale, _dot, _cross, _sq), matrices (beal_klein_mat_ofsymm, _one,  *)
(* _add, _transpose, _scale, _adj, _det, _dot, _mulvec, _mul), quartic       *)
(* tensors (beal_klein_form_scale, _q, _partial_x, _partial_y, _partial_z,   *)
(* _pair, _eval, _pull, _bigm, _h, _g3, _t9), invariant data                 *)
(* (beal_klein_invdata_m, _n, _rhs), and the casts.                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Every formula is defined twice, at real and at int, by the same text:   *)
(*     real: beal_klein_vec_..., beal_klein_mat_..., beal_klein_form_...,    *)
(*           beal_klein_invdata_...                                          *)
(*     int:  beal_klein_ivec_..., beal_klein_imat_..., beal_klein_iform_..., *)
(*           beal_klein_iinvdata_...                                         *)
(*   and the casts beal_klein_ivec_cast, beal_klein_imat_cast,               *)
(*   beal_klein_iform_cast, beal_klein_iinvdata_cast go from the int objects *)
(*   to the real ones. That the casts commute with the formulas is in        *)
(*   Beal/beal_klein_map.ml.                                                 *)
(* - The objects are tuples (type abbreviations, parsing only):              *)
(*      beal_klein_vec     = real#real#real              a vector (x,y,z)    *)
(*      beal_klein_mat     = vec#vec#vec                 the columns (a,b,c) *)
(*      beal_klein_form    = 15 reals, the coefficients in the order         *)
(*                           xxxx xxxy xxxz xxyy xxyz xxzz xyyy xyyz xyzz    *)
(*                           xzzz yyyy yyyz yyzz yzzz zzzz                   *)
(*      beal_klein_invdata = real#real#real#real         the data (q,h,t,j)  *)
(*   and beal_klein_ivec, beal_klein_imat, beal_klein_iform,                 *)
(*   beal_klein_iinvdata with int in place of real. The components are       *)
(*   taken by pattern matching (or FST, SND). Zero and the unit vectors e1,  *)
(*   e2, e3 are written out: (&0,&0,&0), (&1,&0,&0), ...                     *)
(* - A form with one vector plugged in is given by three components:         *)
(*   beal_klein_form_partial_x, _partial_y, _partial_z.                      *)
(* - The function M of a form and a vector is beal_klein_form_bigm (a name   *)
(*   that is one capital letter X is written bigx in these files, since      *)
(*   theorem names are in capitals and beal_klein_invdata_m is a different   *)
(*   function).                                                              *)
(* - A solution is the predicate beal_klein_solution u v z; a theorem about  *)
(*   a solution has u v z as separate arguments and beal_klein_solution u v  *)
(*   z as a hypothesis. Coprimality is coprime(u,v) on int, absolute values  *)
(*   are abs.                                                                *)
(*                                                                           *)
(* Used in every file Beal/beal_klein_*.ml.                                  *)
(* Priority: real (the int versions are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_height_exclusion.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Type abbreviations (they only affect parsing).                            *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_klein_vec",`:real#real#real`);;
new_type_abbrev("beal_klein_mat",
 `:(real#real#real)#(real#real#real)#(real#real#real)`);;
new_type_abbrev("beal_klein_form",
 `:real#real#real#real#real#real#real#real#real#real#real#real#real#real#
   real`);;
new_type_abbrev("beal_klein_invdata",`:real#real#real#real`);;

new_type_abbrev("beal_klein_ivec",`:int#int#int`);;
new_type_abbrev("beal_klein_imat",
 `:(int#int#int)#(int#int#int)#(int#int#int)`);;
new_type_abbrev("beal_klein_iform",
 `:int#int#int#int#int#int#int#int#int#int#int#int#int#int#int`);;
new_type_abbrev("beal_klein_iinvdata",`:int#int#int#int`);;

(* ------------------------------------------------------------------------- *)
(* A solution: a potential counterexample below the height bound (the        *)
(* hypotheses of BEAL_KLEIN_FINITE347 in Beal/beal_klein_signature347.ml).   *)
(* ------------------------------------------------------------------------- *)

let beal_klein_solution = new_definition
 `beal_klein_solution (u:int) (v:int) (z:int) <=>
        u pow 4 + v pow 3 = z pow 7 /\
        ~(u = &0) /\ ~(v = &0) /\ ~(z = &0) /\ coprime(u,v) /\
        abs(u pow 4) <= &2 pow 240 /\ abs(v pow 3) <= &2 pow 240 /\
        abs(z pow 7) <= &2 pow 240`;;

(* ------------------------------------------------------------------------- *)
(* Vectors over real.                                                        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_vec_neg = new_definition
 `beal_klein_vec_neg ((x,y,z):beal_klein_vec) = (--x,--y,--z)`;;

let beal_klein_vec_add = new_definition
 `beal_klein_vec_add ((x1,y1,z1):beal_klein_vec)
        ((x2,y2,z2):beal_klein_vec) =
        (x1 + x2,y1 + y2,z1 + z2)`;;

let beal_klein_vec_sub = new_definition
 `beal_klein_vec_sub ((x1,y1,z1):beal_klein_vec)
        ((x2,y2,z2):beal_klein_vec) =
        (x1 - x2,y1 - y2,z1 - z2)`;;

let beal_klein_vec_scale = new_definition
 `beal_klein_vec_scale (s:real) ((x,y,z):beal_klein_vec) =
        (s * x,s * y,s * z)`;;

let beal_klein_vec_dot = new_definition
 `beal_klein_vec_dot ((x1,y1,z1):beal_klein_vec)
        ((x2,y2,z2):beal_klein_vec) =
        x1 * x2 + y1 * y2 + z1 * z2`;;

let beal_klein_vec_cross = new_definition
 `beal_klein_vec_cross ((x1,y1,z1):beal_klein_vec)
        ((x2,y2,z2):beal_klein_vec) =
        (y1 * z2 - z1 * y2,z1 * x2 - x1 * z2,x1 * y2 - y1 * x2)`;;

let beal_klein_vec_sq = new_definition
 `beal_klein_vec_sq (v:beal_klein_vec) = beal_klein_vec_dot v v`;;

(* ------------------------------------------------------------------------- *)
(* Matrices over real, by columns.                                           *)
(* ------------------------------------------------------------------------- *)

let beal_klein_mat_ofsymm = new_definition
 `beal_klein_mat_ofsymm (xx:real) (xy:real) (xz:real)
        (yy:real) (yz:real) (zz:real) =
        ((xx,xy,xz),(xy,yy,yz),(xz,yz,zz))`;;

let beal_klein_mat_one = new_definition
 `beal_klein_mat_one:beal_klein_mat = ((&1,&0,&0),(&0,&1,&0),(&0,&0,&1))`;;

let beal_klein_mat_add = new_definition
 `beal_klein_mat_add ((a1,b1,c1):beal_klein_mat)
        ((a2,b2,c2):beal_klein_mat) =
        (beal_klein_vec_add a1 a2,beal_klein_vec_add b1 b2,
         beal_klein_vec_add c1 c2)`;;

let beal_klein_mat_transpose = new_definition
 `beal_klein_mat_transpose
        (((ax,ay,az),(bx,by,bz),(cx,cy,cz)):beal_klein_mat) =
        ((ax,bx,cx),(ay,by,cy),(az,bz,cz))`;;

let beal_klein_mat_scale = new_definition
 `beal_klein_mat_scale (s:real) ((a,b,c):beal_klein_mat) =
        (beal_klein_vec_scale s a,beal_klein_vec_scale s b,
         beal_klein_vec_scale s c)`;;

let beal_klein_mat_adj = new_definition
 `beal_klein_mat_adj ((a,b,c):beal_klein_mat) =
        beal_klein_mat_transpose
         (beal_klein_vec_cross b c,beal_klein_vec_cross c a,
          beal_klein_vec_cross a b)`;;

let beal_klein_mat_det = new_definition
 `beal_klein_mat_det ((a,b,c):beal_klein_mat) =
        beal_klein_vec_dot a (beal_klein_vec_cross b c)`;;

let beal_klein_mat_dot = new_definition
 `beal_klein_mat_dot ((a1,b1,c1):beal_klein_mat)
        ((a2,b2,c2):beal_klein_mat) =
        beal_klein_vec_dot a1 a2 + beal_klein_vec_dot b1 b2 +
        beal_klein_vec_dot c1 c2`;;

(* Matrix times column vector.                                               *)

let beal_klein_mat_mulvec = new_definition
 `beal_klein_mat_mulvec ((a,b,c):beal_klein_mat) ((x,y,z):beal_klein_vec) =
        beal_klein_vec_add
         (beal_klein_vec_add (beal_klein_vec_scale x a)
                            (beal_klein_vec_scale y b))
         (beal_klein_vec_scale z c)`;;

let beal_klein_mat_mul = new_definition
 `beal_klein_mat_mul (m:beal_klein_mat) ((a,b,c):beal_klein_mat) =
        (beal_klein_mat_mulvec m a,beal_klein_mat_mulvec m b,
         beal_klein_mat_mulvec m c)`;;

(* ------------------------------------------------------------------------- *)
(* Quartic tensors over real, storing halves for the diagonal entries.       *)
(* ------------------------------------------------------------------------- *)

let beal_klein_form_scale = new_definition
 `beal_klein_form_scale (s:real)
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_form) =
        (s * xxxx,s * xxxy,s * xxxz,s * xxyy,s * xxyz,s * xxzz,
         s * xyyy,s * xyyz,s * xyzz,s * xzzz,
         s * yyyy,s * yyyz,s * yyzz,s * yzzz,s * zzzz)`;;

(* Half the diagonal evaluation.                                             *)

let beal_klein_form_q = new_definition
 `beal_klein_form_q
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_form)
        ((x,y,z):beal_klein_vec) =
        (((xxxx * x + &2 * (xxxy * y + xxxz * z)) * x +
          &3 * ((xxyy * y + &2 * xxyz * z) * y + xxzz * z * z)) * x +
         &2 * (((xyyy * y + &3 * xyyz * z) * y + &3 * xyzz * z * z) * y +
               xzzz * z * z * z)) * x +
        ((((yyyy * y + &2 * yyyz * z) * y + &3 * yyzz * z * z) * y +
          &2 * yzzz * z * z * z) * y + zzzz * z * z * z * z)`;;

(* Plug in one vector: the three components.                                 *)

let beal_klein_form_partial_x = new_definition
 `beal_klein_form_partial_x
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_form)
        (v:beal_klein_vec) =
        beal_klein_mat_ofsymm
         (beal_klein_vec_dot v (&2 * xxxx,xxxy,xxxz))
         (beal_klein_vec_dot v (xxxy,xxyy,xxyz))
         (beal_klein_vec_dot v (xxxz,xxyz,xxzz))
         (beal_klein_vec_dot v (xxyy,xyyy,xyyz))
         (beal_klein_vec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_vec_dot v (xxzz,xyzz,xzzz))`;;

let beal_klein_form_partial_y = new_definition
 `beal_klein_form_partial_y
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_form)
        (v:beal_klein_vec) =
        beal_klein_mat_ofsymm
         (beal_klein_vec_dot v (xxxy,xxyy,xxyz))
         (beal_klein_vec_dot v (xxyy,xyyy,xyyz))
         (beal_klein_vec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_vec_dot v (xyyy,&2 * yyyy,yyyz))
         (beal_klein_vec_dot v (xyyz,yyyz,yyzz))
         (beal_klein_vec_dot v (xyzz,yyzz,yzzz))`;;

let beal_klein_form_partial_z = new_definition
 `beal_klein_form_partial_z
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_form)
        (v:beal_klein_vec) =
        beal_klein_mat_ofsymm
         (beal_klein_vec_dot v (xxxz,xxyz,xxzz))
         (beal_klein_vec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_vec_dot v (xxzz,xyzz,xzzz))
         (beal_klein_vec_dot v (xyyz,yyyz,yyzz))
         (beal_klein_vec_dot v (xyzz,yyzz,yzzz))
         (beal_klein_vec_dot v (xzzz,yzzz,&2 * zzzz))`;;

(* Plug in two vectors.                                                      *)

let beal_klein_form_pair = new_definition
 `beal_klein_form_pair (A:beal_klein_form) (v:beal_klein_vec)
                     ((wx,wy,wz):beal_klein_vec) =
        beal_klein_mat_add
         (beal_klein_mat_add
           (beal_klein_mat_scale wx (beal_klein_form_partial_x A v))
           (beal_klein_mat_scale wy (beal_klein_form_partial_y A v)))
         (beal_klein_mat_scale wz (beal_klein_form_partial_z A v))`;;

let beal_klein_form_eval = new_definition
 `beal_klein_form_eval (A:beal_klein_form)
        (u:beal_klein_vec) (v:beal_klein_vec)
        (w:beal_klein_vec) (x:beal_klein_vec) =
        beal_klein_vec_dot
         (beal_klein_mat_mulvec (beal_klein_form_pair A u v) w) x`;;

let beal_klein_form_pull = new_definition
 `beal_klein_form_pull (A:beal_klein_form) ((x,y,z):beal_klein_mat) =
        (beal_klein_form_q A x,
         beal_klein_form_eval A x x x y,
         beal_klein_form_eval A x x x z,
         beal_klein_form_eval A x x y y,
         beal_klein_form_eval A x x y z,
         beal_klein_form_eval A x x z z,
         beal_klein_form_eval A x y y y,
         beal_klein_form_eval A x y y z,
         beal_klein_form_eval A x y z z,
         beal_klein_form_eval A x z z z,
         beal_klein_form_q A y,
         beal_klein_form_eval A y y y z,
         beal_klein_form_eval A y y z z,
         beal_klein_form_eval A y z z z,
         beal_klein_form_q A z)`;;

let beal_klein_form_bigm = new_definition
 `beal_klein_form_bigm (A:beal_klein_form) (v:beal_klein_vec) =
        beal_klein_form_pair A v v`;;

(* Volume squared times h.                                                   *)

let beal_klein_form_h = new_definition
 `beal_klein_form_h (A:beal_klein_form) (v:beal_klein_vec) =
        --(beal_klein_mat_det (beal_klein_form_bigm A v))`;;

(* Three times volume squared times g.                                       *)

let beal_klein_form_g3 = new_definition
 `beal_klein_form_g3 (A:beal_klein_form) (v:beal_klein_vec) =
        (--(beal_klein_mat_dot
             (beal_klein_mat_transpose
               (beal_klein_mat_adj (beal_klein_form_bigm A v)))
             (beal_klein_form_partial_x A v)),
         --(beal_klein_mat_dot
             (beal_klein_mat_transpose
               (beal_klein_mat_adj (beal_klein_form_bigm A v)))
             (beal_klein_form_partial_y A v)),
         --(beal_klein_mat_dot
             (beal_klein_mat_transpose
               (beal_klein_mat_adj (beal_klein_form_bigm A v)))
             (beal_klein_form_partial_z A v)))`;;

(* Nine times volume to the sixth times t.                                   *)

let beal_klein_form_t9 = new_definition
 `beal_klein_form_t9 (A:beal_klein_form) (v:beal_klein_vec) =
        beal_klein_vec_dot (beal_klein_form_g3 A v)
         (beal_klein_mat_mulvec
           (beal_klein_mat_adj (beal_klein_form_bigm A v))
           (beal_klein_form_g3 A v))`;;

(* ------------------------------------------------------------------------- *)
(* Invariant data (q,h,t,j) over real.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_klein_invdata_m = new_definition
 `beal_klein_invdata_m ((q,h,t,j):beal_klein_invdata) =
        h pow 3 + &2 * q * t`;;

let beal_klein_invdata_n = new_definition
 `beal_klein_invdata_n ((q,h,t,j):beal_klein_invdata) =
        --(&52 * h pow 2 * q pow 2 + h * t + &216 * q pow 5)`;;

(* The right-hand side of the syzygy, arranged as a cubic in t.              *)

let beal_klein_invdata_rhs = new_definition
 `beal_klein_invdata_rhs (q:real) (h:real) (t:real) =
        (h pow 7 + &938 * h pow 5 * q pow 3 + &9288 * h pow 3 * q pow 6 +
         &23328 * h * q pow 9) +
        ((&21 * h pow 4 * q - (&612 * h pow 2 * q pow 4 + &3888 * q pow 7)) -
         (&66 * h * q pow 2 + t) * t) * t`;;

(* ------------------------------------------------------------------------- *)
(* Vectors over int.                                                         *)
(* ------------------------------------------------------------------------- *)

let beal_klein_ivec_neg = new_definition
 `beal_klein_ivec_neg ((x,y,z):beal_klein_ivec) = (--x,--y,--z)`;;

let beal_klein_ivec_add = new_definition
 `beal_klein_ivec_add ((x1,y1,z1):beal_klein_ivec)
        ((x2,y2,z2):beal_klein_ivec) =
        (x1 + x2,y1 + y2,z1 + z2)`;;

let beal_klein_ivec_sub = new_definition
 `beal_klein_ivec_sub ((x1,y1,z1):beal_klein_ivec)
        ((x2,y2,z2):beal_klein_ivec) =
        (x1 - x2,y1 - y2,z1 - z2)`;;

let beal_klein_ivec_scale = new_definition
 `beal_klein_ivec_scale (s:int) ((x,y,z):beal_klein_ivec) =
        (s * x,s * y,s * z)`;;

let beal_klein_ivec_dot = new_definition
 `beal_klein_ivec_dot ((x1,y1,z1):beal_klein_ivec)
        ((x2,y2,z2):beal_klein_ivec) =
        x1 * x2 + y1 * y2 + z1 * z2`;;

let beal_klein_ivec_cross = new_definition
 `beal_klein_ivec_cross ((x1,y1,z1):beal_klein_ivec)
        ((x2,y2,z2):beal_klein_ivec) =
        (y1 * z2 - z1 * y2,z1 * x2 - x1 * z2,x1 * y2 - y1 * x2)`;;

let beal_klein_ivec_sq = new_definition
 `beal_klein_ivec_sq (v:beal_klein_ivec) = beal_klein_ivec_dot v v`;;

(* ------------------------------------------------------------------------- *)
(* Matrices over int, by columns.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_klein_imat_ofsymm = new_definition
 `beal_klein_imat_ofsymm (xx:int) (xy:int) (xz:int)
        (yy:int) (yz:int) (zz:int) =
        ((xx,xy,xz),(xy,yy,yz),(xz,yz,zz))`;;

let beal_klein_imat_one = new_definition
 `beal_klein_imat_one:beal_klein_imat = ((&1,&0,&0),(&0,&1,&0),(&0,&0,&1))`;;

let beal_klein_imat_add = new_definition
 `beal_klein_imat_add ((a1,b1,c1):beal_klein_imat)
        ((a2,b2,c2):beal_klein_imat) =
        (beal_klein_ivec_add a1 a2,beal_klein_ivec_add b1 b2,
         beal_klein_ivec_add c1 c2)`;;

let beal_klein_imat_transpose = new_definition
 `beal_klein_imat_transpose
        (((ax,ay,az),(bx,by,bz),(cx,cy,cz)):beal_klein_imat) =
        ((ax,bx,cx),(ay,by,cy),(az,bz,cz))`;;

let beal_klein_imat_scale = new_definition
 `beal_klein_imat_scale (s:int) ((a,b,c):beal_klein_imat) =
        (beal_klein_ivec_scale s a,beal_klein_ivec_scale s b,
         beal_klein_ivec_scale s c)`;;

let beal_klein_imat_adj = new_definition
 `beal_klein_imat_adj ((a,b,c):beal_klein_imat) =
        beal_klein_imat_transpose
         (beal_klein_ivec_cross b c,beal_klein_ivec_cross c a,
          beal_klein_ivec_cross a b)`;;

let beal_klein_imat_det = new_definition
 `beal_klein_imat_det ((a,b,c):beal_klein_imat) =
        beal_klein_ivec_dot a (beal_klein_ivec_cross b c)`;;

let beal_klein_imat_dot = new_definition
 `beal_klein_imat_dot ((a1,b1,c1):beal_klein_imat)
        ((a2,b2,c2):beal_klein_imat) =
        beal_klein_ivec_dot a1 a2 + beal_klein_ivec_dot b1 b2 +
        beal_klein_ivec_dot c1 c2`;;

(* Matrix times column vector.                                               *)

let beal_klein_imat_mulvec = new_definition
 `beal_klein_imat_mulvec ((a,b,c):beal_klein_imat) ((x,y,z):beal_klein_ivec) =
        beal_klein_ivec_add
         (beal_klein_ivec_add (beal_klein_ivec_scale x a)
                            (beal_klein_ivec_scale y b))
         (beal_klein_ivec_scale z c)`;;

let beal_klein_imat_mul = new_definition
 `beal_klein_imat_mul (m:beal_klein_imat) ((a,b,c):beal_klein_imat) =
        (beal_klein_imat_mulvec m a,beal_klein_imat_mulvec m b,
         beal_klein_imat_mulvec m c)`;;

(* ------------------------------------------------------------------------- *)
(* Quartic tensors over int, storing halves for the diagonal entries.        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_iform_scale = new_definition
 `beal_klein_iform_scale (s:int)
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform) =
        (s * xxxx,s * xxxy,s * xxxz,s * xxyy,s * xxyz,s * xxzz,
         s * xyyy,s * xyyz,s * xyzz,s * xzzz,
         s * yyyy,s * yyyz,s * yyzz,s * yzzz,s * zzzz)`;;

(* Half the diagonal evaluation.                                             *)

let beal_klein_iform_q = new_definition
 `beal_klein_iform_q
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform)
        ((x,y,z):beal_klein_ivec) =
        (((xxxx * x + &2 * (xxxy * y + xxxz * z)) * x +
          &3 * ((xxyy * y + &2 * xxyz * z) * y + xxzz * z * z)) * x +
         &2 * (((xyyy * y + &3 * xyyz * z) * y + &3 * xyzz * z * z) * y +
               xzzz * z * z * z)) * x +
        ((((yyyy * y + &2 * yyyz * z) * y + &3 * yyzz * z * z) * y +
          &2 * yzzz * z * z * z) * y + zzzz * z * z * z * z)`;;

(* Plug in one vector: the three components.                                 *)

let beal_klein_iform_partial_x = new_definition
 `beal_klein_iform_partial_x
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform)
        (v:beal_klein_ivec) =
        beal_klein_imat_ofsymm
         (beal_klein_ivec_dot v (&2 * xxxx,xxxy,xxxz))
         (beal_klein_ivec_dot v (xxxy,xxyy,xxyz))
         (beal_klein_ivec_dot v (xxxz,xxyz,xxzz))
         (beal_klein_ivec_dot v (xxyy,xyyy,xyyz))
         (beal_klein_ivec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_ivec_dot v (xxzz,xyzz,xzzz))`;;

let beal_klein_iform_partial_y = new_definition
 `beal_klein_iform_partial_y
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform)
        (v:beal_klein_ivec) =
        beal_klein_imat_ofsymm
         (beal_klein_ivec_dot v (xxxy,xxyy,xxyz))
         (beal_klein_ivec_dot v (xxyy,xyyy,xyyz))
         (beal_klein_ivec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_ivec_dot v (xyyy,&2 * yyyy,yyyz))
         (beal_klein_ivec_dot v (xyyz,yyyz,yyzz))
         (beal_klein_ivec_dot v (xyzz,yyzz,yzzz))`;;

let beal_klein_iform_partial_z = new_definition
 `beal_klein_iform_partial_z
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform)
        (v:beal_klein_ivec) =
        beal_klein_imat_ofsymm
         (beal_klein_ivec_dot v (xxxz,xxyz,xxzz))
         (beal_klein_ivec_dot v (xxyz,xyyz,xyzz))
         (beal_klein_ivec_dot v (xxzz,xyzz,xzzz))
         (beal_klein_ivec_dot v (xyyz,yyyz,yyzz))
         (beal_klein_ivec_dot v (xyzz,yyzz,yzzz))
         (beal_klein_ivec_dot v (xzzz,yzzz,&2 * zzzz))`;;

(* Plug in two vectors.                                                      *)

let beal_klein_iform_pair = new_definition
 `beal_klein_iform_pair (A:beal_klein_iform) (v:beal_klein_ivec)
                     ((wx,wy,wz):beal_klein_ivec) =
        beal_klein_imat_add
         (beal_klein_imat_add
           (beal_klein_imat_scale wx (beal_klein_iform_partial_x A v))
           (beal_klein_imat_scale wy (beal_klein_iform_partial_y A v)))
         (beal_klein_imat_scale wz (beal_klein_iform_partial_z A v))`;;

let beal_klein_iform_eval = new_definition
 `beal_klein_iform_eval (A:beal_klein_iform)
        (u:beal_klein_ivec) (v:beal_klein_ivec)
        (w:beal_klein_ivec) (x:beal_klein_ivec) =
        beal_klein_ivec_dot
         (beal_klein_imat_mulvec (beal_klein_iform_pair A u v) w) x`;;

let beal_klein_iform_pull = new_definition
 `beal_klein_iform_pull (A:beal_klein_iform) ((x,y,z):beal_klein_imat) =
        (beal_klein_iform_q A x,
         beal_klein_iform_eval A x x x y,
         beal_klein_iform_eval A x x x z,
         beal_klein_iform_eval A x x y y,
         beal_klein_iform_eval A x x y z,
         beal_klein_iform_eval A x x z z,
         beal_klein_iform_eval A x y y y,
         beal_klein_iform_eval A x y y z,
         beal_klein_iform_eval A x y z z,
         beal_klein_iform_eval A x z z z,
         beal_klein_iform_q A y,
         beal_klein_iform_eval A y y y z,
         beal_klein_iform_eval A y y z z,
         beal_klein_iform_eval A y z z z,
         beal_klein_iform_q A z)`;;

let beal_klein_iform_bigm = new_definition
 `beal_klein_iform_bigm (A:beal_klein_iform) (v:beal_klein_ivec) =
        beal_klein_iform_pair A v v`;;

(* Volume squared times h.                                                   *)

let beal_klein_iform_h = new_definition
 `beal_klein_iform_h (A:beal_klein_iform) (v:beal_klein_ivec) =
        --(beal_klein_imat_det (beal_klein_iform_bigm A v))`;;

(* Three times volume squared times g.                                       *)

let beal_klein_iform_g3 = new_definition
 `beal_klein_iform_g3 (A:beal_klein_iform) (v:beal_klein_ivec) =
        (--(beal_klein_imat_dot
             (beal_klein_imat_transpose
               (beal_klein_imat_adj (beal_klein_iform_bigm A v)))
             (beal_klein_iform_partial_x A v)),
         --(beal_klein_imat_dot
             (beal_klein_imat_transpose
               (beal_klein_imat_adj (beal_klein_iform_bigm A v)))
             (beal_klein_iform_partial_y A v)),
         --(beal_klein_imat_dot
             (beal_klein_imat_transpose
               (beal_klein_imat_adj (beal_klein_iform_bigm A v)))
             (beal_klein_iform_partial_z A v)))`;;

(* Nine times volume to the sixth times t.                                   *)

let beal_klein_iform_t9 = new_definition
 `beal_klein_iform_t9 (A:beal_klein_iform) (v:beal_klein_ivec) =
        beal_klein_ivec_dot (beal_klein_iform_g3 A v)
         (beal_klein_imat_mulvec
           (beal_klein_imat_adj (beal_klein_iform_bigm A v))
           (beal_klein_iform_g3 A v))`;;

(* ------------------------------------------------------------------------- *)
(* Invariant data (q,h,t,j) over int.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_iinvdata_m = new_definition
 `beal_klein_iinvdata_m ((q,h,t,j):beal_klein_iinvdata) =
        h pow 3 + &2 * q * t`;;

let beal_klein_iinvdata_n = new_definition
 `beal_klein_iinvdata_n ((q,h,t,j):beal_klein_iinvdata) =
        --(&52 * h pow 2 * q pow 2 + h * t + &216 * q pow 5)`;;

(* The right-hand side of the syzygy, arranged as a cubic in t.              *)

let beal_klein_iinvdata_rhs = new_definition
 `beal_klein_iinvdata_rhs (q:int) (h:int) (t:int) =
        (h pow 7 + &938 * h pow 5 * q pow 3 + &9288 * h pow 3 * q pow 6 +
         &23328 * h * q pow 9) +
        ((&21 * h pow 4 * q - (&612 * h pow 2 * q pow 4 + &3888 * q pow 7)) -
         (&66 * h * q pow 2 + t) * t) * t`;;

(* ------------------------------------------------------------------------- *)
(* The casts from the int objects to the real ones.                          *)
(* ------------------------------------------------------------------------- *)

let beal_klein_ivec_cast = new_definition
 `beal_klein_ivec_cast ((x,y,z):beal_klein_ivec) =
        (real_of_int x,real_of_int y,real_of_int z)`;;

let beal_klein_imat_cast = new_definition
 `beal_klein_imat_cast ((a,b,c):beal_klein_imat) =
        (beal_klein_ivec_cast a,beal_klein_ivec_cast b,
         beal_klein_ivec_cast c)`;;

let beal_klein_iform_cast = new_definition
 `beal_klein_iform_cast
        ((xxxx,xxxy,xxxz,xxyy,xxyz,xxzz,xyyy,xyyz,xyzz,xzzz,
          yyyy,yyyz,yyzz,yzzz,zzzz):beal_klein_iform) =
        (real_of_int xxxx,real_of_int xxxy,real_of_int xxxz,
         real_of_int xxyy,real_of_int xxyz,real_of_int xxzz,
         real_of_int xyyy,real_of_int xyyz,real_of_int xyzz,
         real_of_int xzzz,real_of_int yyyy,real_of_int yyyz,
         real_of_int yyzz,real_of_int yzzz,real_of_int zzzz)`;;

let beal_klein_iinvdata_cast = new_definition
 `beal_klein_iinvdata_cast ((q,h,t,j):beal_klein_iinvdata) =
        (real_of_int q,real_of_int h,real_of_int t,real_of_int j)`;;
