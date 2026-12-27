(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the shared definitions of the Klein *)
(* proof (definitions only, no theorem).                                     *)
(*                                                                           *)
(* The physical model: K = x^3 y + y^3 z + z^3 x is the Klein quartic, h its *)
(* Hessian covariant of degree 6, T the covariant of degree 14, j the        *)
(* covariant of degree 21; q = -K/3, t = T/12 are the normalizations for     *)
(* which the syzygy reads j^2 = rhs(q,h,t). At a vector v the frame is       *)
(* (v, k v, w v, l v); beal_klein_phys_tensor is the quartic tensor of q in  *)
(* the standard basis.                                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Names: bigx stands for a capital letter X: beal_klein_phys_bigk, bigg,  *)
(*   bigc, bigd, bigt are K, G, C, D, T (beal_klein_phys_k and               *)
(*   beal_klein_phys_t are different functions).                             *)
(* - That a real x is an integer is said with the constant integer of the    *)
(*   HOL Light library (integer x <=> ?n. abs x = &n; equivalently x is      *)
(*   real_of_int of some int).                                               *)
(* - No constant bundles the physical laws or the geometry laws: they are    *)
(*   theorems (twelve and five; they are listed in the heads of              *)
(*   Beal/beal_klein_physical.ml and Beal/beal_klein_geometry.ml), and a     *)
(*   proof cites the laws that it uses.                                      *)
(* - The candidate goal has no constant either: it is the statement of       *)
(*   BEAL_KLEIN_INITIAL_CANDIDATEGOAL (Beal/beal_klein_initial_global.ml).   *)
(* - A solution is the triple u v z (beal_klein_solution u v z of            *)
(*   Beal/beal_klein_definitions.ml); beal_klein_lifted u v z x uses only    *)
(*   the three numbers. The first column of a matrix L is FST L, or the      *)
(*   first component of a pattern (a,b,c).                                   *)
(* - Decimal constants are fractions: 0.114 = &114 / &1000, 7.72 = &772 /    *)
(*   &100, and so on. The cast of an int n to the reals is real_of_int n;    *)
(*   the cast of a natural number p is &p.                                   *)
(* - In beal_klein_blocked the triple of naturals is cast entry by entry.    *)
(*   For p = 0 the condition is empty, and inv(&0) = &0.                     *)
(*                                                                           *)
(* Priority: real (int and num quantities are annotated).                    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Volumes are normalized by delta = sqrt 108.                               *)
(* ------------------------------------------------------------------------- *)

let beal_klein_delta = new_definition
 `beal_klein_delta = sqrt(&108)`;;

let beal_klein_mat_vol = new_definition
 `beal_klein_mat_vol (X:beal_klein_mat) =
        beal_klein_mat_det X / beal_klein_delta`;;

(* ------------------------------------------------------------------------- *)
(* The polynomials of the physical model.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_klein_phys_bigk = new_definition
 `beal_klein_phys_bigk ((x,y,z):beal_klein_vec) =
        x pow 3 * y + y pow 3 * z + z pow 3 * x`;;

let beal_klein_phys_h = new_definition
 `beal_klein_phys_h ((x,y,z):beal_klein_vec) =
        &5 * x pow 2 * y pow 2 * z pow 2 -
        (x pow 5 * z + y pow 5 * x + z pow 5 * y)`;;

(* 6 g = grad h.                                                             *)

let beal_klein_phys_bigg = new_definition
 `beal_klein_phys_bigg ((x,y,z):beal_klein_vec) =
        (&10 * x * y pow 2 * z pow 2 - (&5 * x pow 4 * z + y pow 5),
         &10 * y * z pow 2 * x pow 2 - (&5 * y pow 4 * x + z pow 5),
         &10 * z * x pow 2 * y pow 2 - (&5 * z pow 4 * y + x pow 5))`;;

(* -6 M.                                                                     *)

let beal_klein_phys_bigc = new_definition
 `beal_klein_phys_bigc ((x,y,z):beal_klein_vec) =
        beal_klein_mat_ofsymm (&2 * x * y) (x pow 2) (z pow 2)
                              (&2 * y * z) (y pow 2) (&2 * z * x)`;;

let beal_klein_phys_bigd = new_definition
 `beal_klein_phys_bigd (v:beal_klein_vec) =
        beal_klein_mat_mulvec (beal_klein_phys_bigc v) v`;;

let beal_klein_phys_bigt = new_definition
 `beal_klein_phys_bigt (v:beal_klein_vec) =
        beal_klein_vec_dot (beal_klein_phys_bigg v)
         (beal_klein_mat_mulvec (beal_klein_mat_adj (beal_klein_phys_bigc v))
                                (beal_klein_phys_bigg v))`;;

let beal_klein_phys_q = new_definition
 `beal_klein_phys_q (v:beal_klein_vec) = --(beal_klein_phys_bigk v) / &3`;;

let beal_klein_phys_t = new_definition
 `beal_klein_phys_t (v:beal_klein_vec) = beal_klein_phys_bigt v / &12`;;

let beal_klein_phys_k = new_definition
 `beal_klein_phys_k (v:beal_klein_vec) =
        beal_klein_vec_scale (&1 / &2)
         (beal_klein_mat_mulvec (beal_klein_mat_adj (beal_klein_phys_bigc v))
                                (beal_klein_phys_bigg v))`;;

let beal_klein_phys_w = new_definition
 `beal_klein_phys_w (v:beal_klein_vec) =
        beal_klein_vec_scale (--beal_klein_delta / &36)
         (beal_klein_vec_cross (beal_klein_phys_bigd v)
                               (beal_klein_phys_bigg v))`;;

let beal_klein_phys_l = new_definition
 `beal_klein_phys_l (v:beal_klein_vec) =
        beal_klein_vec_scale (&1 / &2)
         (beal_klein_mat_mulvec
           (beal_klein_phys_bigc (beal_klein_phys_bigd v))
           (beal_klein_phys_bigg v))`;;

let beal_klein_phys_j = new_definition
 `beal_klein_phys_j (v:beal_klein_vec) =
        beal_klein_mat_vol (v,beal_klein_phys_k v,beal_klein_phys_l v)`;;

let beal_klein_phys_invs = new_definition
 `beal_klein_phys_invs (v:beal_klein_vec) =
        (beal_klein_phys_q v,beal_klein_phys_h v,beal_klein_phys_t v,
         beal_klein_phys_j v)`;;

(* The physical tensor A.                                                    *)

let beal_klein_phys_tensor = new_definition
 `beal_klein_phys_tensor:beal_klein_form =
        (&0,-- &1 / &6,&0,&0,&0,&0,&0,&0,&0,-- &1 / &6,&0,-- &1 / &6,
         &0,&0,&0)`;;

let beal_klein_phys_mainbasis = new_definition
 `beal_klein_phys_mainbasis (v:beal_klein_vec) (r:real) (s:real) =
        (v,beal_klein_phys_k v,
         beal_klein_vec_add (beal_klein_vec_scale r (beal_klein_phys_w v))
                            (beal_klein_vec_scale s (beal_klein_phys_l v)))`;;

let beal_klein_phys_sidebasis = new_definition
 `beal_klein_phys_sidebasis (v:beal_klein_vec) =
        (v,beal_klein_phys_w v,beal_klein_phys_l v)`;;

(* ------------------------------------------------------------------------- *)
(* A represents the physical tensor in the columns of X, scaled by g.        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_model = new_definition
 `beal_klein_model (X:beal_klein_mat) (g:real) (A:beal_klein_form) <=>
        beal_klein_form_scale g
         (beal_klein_form_pull beal_klein_phys_tensor X) = A`;;

(* Lattice vector.                                                           *)

let beal_klein_in_l = new_definition
 `beal_klein_in_l (L:beal_klein_mat) (v:beal_klein_vec) <=>
        ?u:beal_klein_ivec.
            beal_klein_mat_mulvec L (beal_klein_ivec_cast u) = v`;;

(* In the rational span.                                                     *)

let beal_klein_in_q = new_definition
 `beal_klein_in_q (L:beal_klein_mat) (v:beal_klein_vec) <=>
        ?n:int. ~(n = &0) /\
                beal_klein_in_l L (beal_klein_vec_scale (real_of_int n) v)`;;

let beal_klein_mat_cols = new_definition
 `beal_klein_mat_cols ((a,b,c):beal_klein_mat) (p:beal_klein_vec->bool) <=>
        p a /\ p b /\ p c`;;

(* ------------------------------------------------------------------------- *)
(* Lattice and geometry theory.                                              *)
(* ------------------------------------------------------------------------- *)

let beal_klein_lifted = new_definition
 `beal_klein_lifted (u:int) (v:int) (z:int) (x:beal_klein_vec) <=>
        beal_klein_phys_invs x =
        (&0,real_of_int z,real_of_int v,real_of_int u pow 2) /\
        beal_klein_vec_sq x <= &78 pow 2`;;

(* The test of the canonical lattice.                                        *)

let beal_klein_test = new_definition
 `beal_klein_test (v:beal_klein_vec) <=>
        integer(beal_klein_phys_bigk v) /\ integer(beal_klein_phys_h v) /\
        integer(beal_klein_phys_bigt v)`;;

let beal_klein_ready = new_definition
 `beal_klein_ready (L:beal_klein_mat) <=>
        beal_klein_mat_vol L = &1 /\
        !v. beal_klein_in_l L v ==> beal_klein_test v`;;

let beal_klein_gamma = new_definition
 `beal_klein_gamma (L:beal_klein_mat) (v:beal_klein_vec) <=>
        beal_klein_in_q L v /\ beal_klein_test v`;;

(* Failure of all nonzero combinations modulo p, divided by p, to pass the   *)
(* test.                                                                     *)

let beal_klein_blocked = new_definition
 `beal_klein_blocked (X:beal_klein_mat) (p:num) <=>
        !a b c:num.
            a < p /\ b < p /\ c < p /\
            beal_klein_test
             (beal_klein_vec_scale (inv(&p))
               (beal_klein_mat_mulvec X (&a,&b,&c)))
            ==> a = 0 /\ b = 0 /\ c = 0`;;
