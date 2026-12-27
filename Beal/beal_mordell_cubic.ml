(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11 (Mordell's equation         *)
(* through binary cubic forms): the polynomial identities of binary cubic    *)
(* forms.                                                                    *)
(*                                                                           *)
(* Representation. A cubic over Z is the tuple                               *)
(*     (a,b,c,d,B) : int#int#int#int#int                                     *)
(* standing for a X^3 + 3 b X^2 Y + 3 c X Y^2 + d Y^3 with 2 B = b c - a d   *)
(* when valid, and a vector is a pair int#int. (The twins over the reals     *)
(* that the reduction needs are in Beal/beal_mordell_reduction.ml.)          *)
(*                                                                           *)
(* The constants:                                                            *)
(*     beal_mordell_det p q       det(p,q) = p1 q2 - p2 q1                   *)
(*     beal_mordell_combo p q t   t1 p + t2 q                                *)
(*     beal_mordell_valid f       2 B = b c - a d                            *)
(*     beal_mordell_fval f p      F(p), the value of the cubic               *)
(*     beal_mordell_hess_a f      A = b^2 - a c                              *)
(*     beal_mordell_hess_c f      C = c^2 - b d                              *)
(*     beal_mordell_disc f        the discriminant B^2 - A C                 *)
(*     beal_mordell_hdot f p q    h(p,q), the Hessian, bilinear              *)
(*     beal_mordell_hval f p      H(p) = h(p,p), the Hessian, quadratic      *)
(*     beal_mordell_adj f p                                                  *)
(*     beal_mordell_gval f p      G(p), the cubic covariant                  *)
(*     beal_mordell_g f           G(1,0) = b A - a B                         *)
(*     beal_mordell_trans f p q   the change of variables with columns p, q  *)
(*                                                                           *)
(* Theorems: BEAL_MORDELL_POLAR, _DOT_SQ, _BRACKET, _SYZYGY (the last two    *)
(* for a valid cubic), _F_ONE, _H_ONE (the values at (1,0)), and             *)
(* on the transformed cubic _TRANS_F, _TRANS_VALID, _TRANS_A,                *)
(* _TRANS_H, _TRANS_DISC, _TRANS_G, _TRANS_SHEAR_B, _TRANS_SHEAR_C.          *)
(* BEAL_MORDELL_TRANS_SHEAR_B and BEAL_MORDELL_TRANS_SHEAR_C are about the   *)
(* components b and c of a transformed cubic; they are stated for the        *)
(* expressions that beal_mordell_trans puts in these components.             *)
(*                                                                           *)
(* Priority: num; every quantity of this file is an integer (annotated).     *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 29 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_mordell_det = new_definition
 `beal_mordell_det (p1:int,p2:int) (q1:int,q2:int) = p1 * q2 - p2 * q1`;;

let beal_mordell_combo = new_definition
 `beal_mordell_combo (p1:int,p2:int) (q1:int,q2:int) (t1:int,t2:int) =
        (p1 * t1 + q1 * t2,p2 * t1 + q2 * t2)`;;

let beal_mordell_valid = new_definition
 `beal_mordell_valid (a:int,b:int,c:int,d:int,B:int) <=>
        &2 * B = b * c - a * d`;;

let beal_mordell_fval = new_definition
 `beal_mordell_fval (a:int,b:int,c:int,d:int,B:int) (x:int,y:int) =
        a * x pow 3 + &3 * b * x pow 2 * y + &3 * c * x * y pow 2 +
        d * y pow 3`;;

let beal_mordell_hess_a = new_definition
 `beal_mordell_hess_a (a:int,b:int,c:int,d:int,B:int) = b pow 2 - a * c`;;

let beal_mordell_hess_c = new_definition
 `beal_mordell_hess_c (a:int,b:int,c:int,d:int,B:int) = c pow 2 - b * d`;;

let beal_mordell_disc = new_definition
 `beal_mordell_disc (a:int,b:int,c:int,d:int,B:int) =
        B pow 2 -
        beal_mordell_hess_a (a,b,c,d,B) * beal_mordell_hess_c (a,b,c,d,B)`;;

let beal_mordell_hdot = new_definition
 `beal_mordell_hdot (a:int,b:int,c:int,d:int,B:int)
                    (p1:int,p2:int) (q1:int,q2:int) =
        beal_mordell_hess_a (a,b,c,d,B) * p1 * q1 +
        B * (p1 * q2 + p2 * q1) +
        beal_mordell_hess_c (a,b,c,d,B) * p2 * q2`;;

let beal_mordell_hval = new_definition
 `beal_mordell_hval (f:int#int#int#int#int) (p:int#int) =
        beal_mordell_hdot f p p`;;

let beal_mordell_adj = new_definition
 `beal_mordell_adj (a:int,b:int,c:int,d:int,B:int) (x:int,y:int) =
        (b * x pow 2 + &2 * c * x * y + d * y pow 2,
         --(a * x pow 2 + &2 * b * x * y + c * y pow 2))`;;

let beal_mordell_gval = new_definition
 `beal_mordell_gval (f:int#int#int#int#int) (p:int#int) =
        beal_mordell_hdot f (beal_mordell_adj f p) p`;;

let beal_mordell_g = new_definition
 `beal_mordell_g (a:int,b:int,c:int,d:int,B:int) =
        b * beal_mordell_hess_a (a,b,c,d,B) - a * B`;;

let beal_mordell_trans = new_definition
 `beal_mordell_trans (f:int#int#int#int#int) (p:int#int) (q:int#int) =
        (beal_mordell_fval f p,
         beal_mordell_det (beal_mordell_adj f p) q,
         beal_mordell_det (beal_mordell_adj f q) p,
         beal_mordell_fval f q,
         beal_mordell_det p q pow 2 * beal_mordell_hdot f p q)`;;

(* ------------------------------------------------------------------------- *)
(* All statements below are polynomial identities over Z: after the          *)
(* definitions are unfolded on explicit tuples, INT_RING proves them.        *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_CUBIC_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[beal_mordell_trans; beal_mordell_gval; beal_mordell_hval] THEN
  REWRITE_TAC[beal_mordell_adj; beal_mordell_combo; beal_mordell_g] THEN
  REWRITE_TAC[beal_mordell_hdot; beal_mordell_disc; beal_mordell_det;
              beal_mordell_fval; beal_mordell_valid;
              beal_mordell_hess_a; beal_mordell_hess_c; PAIR_EQ] THEN
  CONV_TAC INT_RING;;

let BEAL_MORDELL_POLAR = prove
 (`!f p q t.
        beal_mordell_hval f t * beal_mordell_hdot f p q =
        beal_mordell_hdot f p t * beal_mordell_hdot f q t -
        beal_mordell_disc f * beal_mordell_det p t * beal_mordell_det q t`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_DOT_SQ = prove
 (`!f p q.
        beal_mordell_hdot f p q pow 2 =
        beal_mordell_hval f p * beal_mordell_hval f q +
        beal_mordell_disc f * beal_mordell_det p q pow 2`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_BRACKET = prove
 (`!f p q.
        beal_mordell_valid f
        ==> beal_mordell_fval f q * beal_mordell_gval f p -
            beal_mordell_fval f p * beal_mordell_gval f q =
            beal_mordell_det p q *
            (&3 * beal_mordell_hval f p * beal_mordell_hval f q +
             &4 * beal_mordell_disc f * beal_mordell_det p q pow 2)`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_SYZYGY = prove
 (`!f p.
        beal_mordell_valid f
        ==> beal_mordell_gval f p pow 2 =
            beal_mordell_hval f p pow 3 +
            beal_mordell_disc f * beal_mordell_fval f p pow 2`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_F_ONE = prove
 (`!a b c d B. beal_mordell_fval (a,b,c,d,B) (&1,&0) = a`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_H_ONE = prove
 (`!f. beal_mordell_hval f (&1,&0) = beal_mordell_hess_a f`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_F = prove
 (`!f p q t.
        beal_mordell_fval (beal_mordell_trans f p q) t =
        beal_mordell_fval f (beal_mordell_combo p q t)`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_VALID = prove
 (`!f p q.
        beal_mordell_valid f
        ==> beal_mordell_valid (beal_mordell_trans f p q)`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_A = prove
 (`!f p q.
        beal_mordell_valid f
        ==> beal_mordell_hess_a (beal_mordell_trans f p q) =
            beal_mordell_det p q pow 2 * beal_mordell_hval f p`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_H = prove
 (`!f p q t.
        beal_mordell_valid f
        ==> beal_mordell_hval (beal_mordell_trans f p q) t =
            beal_mordell_det p q pow 2 *
            beal_mordell_hval f (beal_mordell_combo p q t)`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_DISC = prove
 (`!f p q.
        beal_mordell_valid f
        ==> beal_mordell_disc (beal_mordell_trans f p q) =
            (beal_mordell_det p q pow 2) pow 3 * beal_mordell_disc f`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_G = prove
 (`!f p q.
        beal_mordell_valid f
        ==> beal_mordell_g (beal_mordell_trans f p q) =
            beal_mordell_det p q pow 3 * beal_mordell_gval f p`,
  BEAL_MORDELL_CUBIC_TAC);;

(* The components b and c of the cubic transformed by the columns p and      *)
(* q + k p.                                                                  *)

let BEAL_MORDELL_TRANS_SHEAR_B = prove
 (`!f p q k.
        beal_mordell_det (beal_mordell_adj f p)
                         (beal_mordell_combo p q (k,&1)) =
        beal_mordell_det (beal_mordell_adj f p) q +
        k * beal_mordell_fval f p`,
  BEAL_MORDELL_CUBIC_TAC);;

let BEAL_MORDELL_TRANS_SHEAR_C = prove
 (`!f p q k.
        beal_mordell_det
          (beal_mordell_adj f (beal_mordell_combo p q (k,&1))) p =
        beal_mordell_det (beal_mordell_adj f q) p +
        k * (&2 * beal_mordell_det (beal_mordell_adj f p) q) +
        k pow 2 * beal_mordell_fval f p`,
  BEAL_MORDELL_CUBIC_TAC);;
