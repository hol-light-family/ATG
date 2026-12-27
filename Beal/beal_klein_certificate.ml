(* ========================================================================= *)
(* Definitions only (no theorem).                                            *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,7): the certificates that eliminate     *)
(* candidate tuples of invariants.                                           *)
(*                                                                           *)
(* For a candidate a = (q,h,t,j) the chart is a pair (A,d): the integral     *)
(* tensor A of a frame at a vector with invariants a, and its volume d <> 0: *)
(*   main frame (v, k, w)  with d = m = h^3 + 2 q t,   if m <> 0;            *)
(*   main frame (v, k, l)  with d = j,                 if m = 0 and j <> 0;  *)
(*   side frame (v, w, l)  with d = n,                 otherwise.            *)
(* beal_klein_elimination_test (A,d) z r s says that on the vector z / r in  *)
(* chart coordinates the values K / s, h / s, T / s are integers. A          *)
(* candidate is eliminated by one of three kinds of certificate:             *)
(*   good p z          a prime p >= 5, p <> 7, such that K, h, T of z are    *)
(*                     divisible by p but z / p fails the test (it           *)
(*                     contradicts the good prime criterion);                *)
(*   obstruction tr p n d  a triple tr = (P,r) of vectors (the columns of    *)
(*                     P / r in chart coordinates) that would belong to      *)
(*                     Gamma, of volume n / d with p dividing n and not d,   *)
(*                     and blocked at the prime p;                           *)
(*   box tr b          a triple of volume 1 / d blocked at 2 and 3 whose     *)
(*                     tensor is the model of the box b (reduction to the    *)
(*                     box search).                                          *)
(* Soundness is in Beal/beal_klein_conclude.ml; the data and the check of    *)
(* the 2491 candidates in Beal/beal_klein_verify.ml (a computation).         *)
(*                                                                           *)
(* Encoding. The tests are stated as propositions about integers:            *)
(* - a chart is a pair (A,d), a triple a pair (P,r);                         *)
(* - divisibility is a divides b of the integers (0 divides b iff b = 0),    *)
(*   primality is prime p, the tests for zero and for equal tensors are      *)
(*   ~(x = &0) and equality;                                                 *)
(* - beal_klein_elimination_certified a says that the volume of the chart    *)
(*   is not zero and some certificate of one of the three kinds is accepted  *)
(*   (for a box certificate the box is any member of the list                *)
(*   beal_klein_boxes);                                                      *)
(* - that every candidate is certified has no constant: it is the statement  *)
(*   of the theorem BEAL_KLEIN_VERIFY_CERTIFIED (Beal/beal_klein_verify.ml). *)
(*                                                                           *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;

prioritize_num();;
prioritize_int();;

(* The frame coordinate chart of a candidate tuple.                          *)

let beal_klein_elimination_select = new_definition
 `beal_klein_elimination_select ((q,h,t,j):beal_klein_iinvdata) =
        if ~(beal_klein_iinvdata_m (q,h,t,j) = &0)
        then (beal_klein_iinvdata_mainform (q,h,t,j) (&1)
          (&0),beal_klein_iinvdata_m (q,h,t,j))
        else if ~(j = &0)
        then (beal_klein_iinvdata_mainform (q,h,t,j) (&0) (&1),j)
        else (beal_klein_iinvdata_sideform (q,h,t,j),beal_klein_iinvdata_n
          (q,h,t,j))`;;

(* Test: on z / r in chart coordinates, are K / s, h / s, T / s all          *)
(* integral?                                                                 *)

let beal_klein_elimination_test = new_definition
 `beal_klein_elimination_test ((A,d):beal_klein_iform#int) (z:beal_klein_ivec)
   (r:int) (s:int) <=>
        (r pow 4 * s) divides (-- &3 * beal_klein_iform_q A z) /\
        (d pow 2 * r pow 6 * s) divides (beal_klein_iform_h A z) /\
        (&9 * d pow 6 * r pow 14 * s) divides (&12 * beal_klein_iform_t9 A
          z)`;;

(* Obstruction using a good prime, away from 2, 3 and 7.                     *)

let beal_klein_elimination_good = new_definition
 `beal_klein_elimination_good (c:beal_klein_iform#int) (p:num)
   (z:beal_klein_ivec) <=>
        prime p /\ 5 <= p /\ ~(p = 7) /\
        beal_klein_elimination_test c z (&1) (&p) /\
          ~(beal_klein_elimination_test c z (&p) (&1))`;;

(* A triple of vectors is given by the columns of P / r in chart             *)
(* coordinates. Test that the columns would belong to Gamma and have a given *)
(* volume n / d.                                                             *)

let beal_klein_elimination_basis = new_definition
 `beal_klein_elimination_basis ((A,dc):beal_klein_iform#int)
   (((a,b,c),r):beal_klein_imat#int)
                               (n:int) (d:int) <=>
        ~(r = &0) /\
        dc * beal_klein_imat_det (a,b,c) * d = r pow 3 * n /\
        beal_klein_elimination_test (A,dc) a r (&1) /\
        beal_klein_elimination_test (A,dc) b r (&1) /\
        beal_klein_elimination_test (A,dc) c r (&1)`;;

(* For a prime p, all nonzero combinations of the columns modulo p fail the  *)
(* test after division by p.                                                 *)

let beal_klein_elimination_blocked = new_definition
 `beal_klein_elimination_blocked (c:beal_klein_iform#int)
   ((P,r):beal_klein_imat#int) (p:num) <=>
        !x y z:num.
            x < p /\ y < p /\ z < p /\ ~(x = 0 /\ y = 0 /\ z = 0)
            ==> ~(beal_klein_elimination_test c (beal_klein_imat_mulvec P
              (&x,&y,&z)) (r * &p) (&1))`;;

(* Obstruction to the existence of a triple of volume one: a triple with     *)
(* volume divisible by p that is blocked at p.                               *)

let beal_klein_elimination_obstruction = new_definition
 `beal_klein_elimination_obstruction (c:beal_klein_iform#int)
   (tr:beal_klein_imat#int)
                                (p:num) (n:int) (d:int) <=>
        prime p /\ ~(n = &0) /\ &p divides n /\ ~(&p divides d) /\
        beal_klein_elimination_basis c tr n d /\
          beal_klein_elimination_blocked c tr p`;;

(* Reduction to one of the models for the final box search.                  *)

let beal_klein_elimination_box = new_definition
 `beal_klein_elimination_box ((A,dc):beal_klein_iform#int)
   ((P,r):beal_klein_imat#int)
        ((Ab,g,d):beal_klein_iform#int#int) <=>
        beal_klein_elimination_basis (A,dc) (P,r) (&1) d /\
        beal_klein_elimination_blocked (A,dc) (P,r) 2 /\
          beal_klein_elimination_blocked (A,dc) (P,r) 3 /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
          beal_klein_iform_scale (r pow 4) Ab`;;

(* Some certificate is accepted for the candidate a.                         *)

let beal_klein_elimination_certified = new_definition
 `beal_klein_elimination_certified (a:beal_klein_iinvdata) <=>
        ~(SND(beal_klein_elimination_select a) = &0) /\
        ((?p z. beal_klein_elimination_good (beal_klein_elimination_select a)
          p z) \/
         (?tr p n d. beal_klein_elimination_obstruction
           (beal_klein_elimination_select a) tr p n d) \/
         (?tr b. MEM b beal_klein_boxes /\ beal_klein_elimination_box
           (beal_klein_elimination_select a) tr b))`;;
