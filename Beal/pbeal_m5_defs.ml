(* ========================================================================= *)
(* The ring A_inf[1/p], its evaluations, brackets and kernel generators at   *)
(* integer slots, and the algebraic lifts of every order. Definitions.       *)
(*                                                                           *)
(* Source: HEIGHT Section 2.2 (Algebraic lifts) and Section 9.1 (readings in *)
(* the thickening after inverting p); the papers are named in the head of    *)
(* Beal/pbeal_m4_defs.ml.                                                    *)
(*                                                                           *)
(* The definitions take any p:num and f:complex->real. In the statements     *)
(* about them p is a prime and f an absolute value above p on the algebraic  *)
(* numbers (pbeal_pabs p f, Beal/pbeal_local_defs.ml). A slot is an integer  *)
(* s.                                                                        *)
(*                                                                           *)
(* Definitions:                                                              *)
(* - pbeal_ainfp p f: the ring A_inf[1/p], the sequences c with p^N c in     *)
(*   pbeal_ainf p f for some N. pbeal_zth s c = c(-s): the evaluation        *)
(*   theta_s at the integer slot s; pbeal_zbrk p f s t: the bracket of t     *)
(*   moved to the slot s; pbeal_zxi p f s: the generator xi_s of the kernel  *)
(*   of theta_s. For s = &k these are pbeal_theta k, pbeal_brk p f k,        *)
(*   pbeal_xi p f k of Beal/pbeal_m4_defs.ml.                                *)
(* - pbeal_alift p f s b t: a representative in A_inf[1/p] of the algebraic  *)
(*   lift of the algebraic number t at the slot s modulo xi_s^b (the root    *)
(*   above t of an integer polynomial with the simple root t). It is a       *)
(*   choice by the choice operator, determined modulo xi_s^b only.           *)
(* - pbeal_xcong p f s b c c': c and c' are congruent modulo xi_s^b in       *)
(*   A_inf[1/p].                                                             *)
(* Priority: num (real, integer and complex quantities are annotated).       *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 106 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m5_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A_inf[1/p] inside the product of copies of C_p; theta_s, brackets and the *)
(* generator xi_s of the kernel at an integer slot s.                        *)
(* For s = &k these are pbeal_theta k, pbeal_brk p f k, pbeal_xi p f k.      *)
(* ------------------------------------------------------------------------- *)

let pbeal_ainfp = new_definition
 `pbeal_ainfp (p:num) (f:complex->real) =
    subring_generated (product_ring (:int) (\n. pbeal_cp f))
     {c | (!n. c n IN ring_carrier(pbeal_cp f)) /\
          ?N. (\n. ring_mul (pbeal_cp f)
                     (ring_of_num (pbeal_cp f) (p EXP N)) (c n))
              IN ring_carrier(pbeal_ainf p f)}`;;

let pbeal_zth = new_definition
 `pbeal_zth (s:int) (c:int->cp) = c(--s)`;;

let pbeal_zbrk = new_definition
 `pbeal_zbrk (p:num) (f:complex->real) (s:int) (t:complex) =
    (\n:int. pbeal_roots p f t (n + s))`;;

let pbeal_zxi = new_definition
 `pbeal_zxi (p:num) (f:complex->real) (s:int) =
    ring_sub (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p)
             (pbeal_zbrk p f s (Cx(&p)))`;;

(* ------------------------------------------------------------------------- *)
(* The algebraic lift of an algebraic number t at the slot s to the order b: *)
(* a representative in A_inf[1/p] of the root above t of an integer          *)
(* polynomial with the simple root t, modulo xi_s^b (Newton; HEIGHT Section  *)
(* 2.2, Algebraic lifts). Determined modulo xi_s^b A_inf[1/p] only.          *)
(* ------------------------------------------------------------------------- *)

let pbeal_alift = new_definition
 `pbeal_alift (p:num) (f:complex->real) (s:int) (b:num) (t:complex) =
    @c. c IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_zth s c = pbeal_cemb f t /\
        ?(a:num->int) (n:num) (q:int->cp).
           vsum(0..n) (\i. Cx(real_of_int(a i)) * t pow i) = Cx(&0) /\
           ~(vsum(1..n) (\i. Cx(&i * real_of_int(a i)) * t pow (i - 1)) =
             Cx(&0)) /\
           q IN ring_carrier(pbeal_ainfp p f) /\
           ring_sum (pbeal_ainfp p f) (0..n)
              (\i. ring_mul (pbeal_ainfp p f)
                     (ring_of_int (pbeal_ainfp p f) (a i))
                     (ring_pow (pbeal_ainfp p f) c i)) =
           ring_mul (pbeal_ainfp p f)
              (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) b) q`;;

(* ------------------------------------------------------------------------- *)
(* pbeal_xcong: congruence modulo xi_s^b in A_inf[1/p].                      *)
(* ------------------------------------------------------------------------- *)

let pbeal_xcong = new_definition
 `pbeal_xcong (p:num) (f:complex->real) (s:int) (b:num)
              (c:int->cp) (c':int->cp) <=>
    ?q. q IN ring_carrier(pbeal_ainfp p f) /\
        ring_sub (pbeal_ainfp p f) c c' =
        ring_mul (pbeal_ainfp p f)
          (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) b) q`;;
