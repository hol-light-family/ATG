(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the computation of the local scan   *)
(* of the initial lattice at 4, 5 and 9, third of three files                *)
(* (Beal/beal_klein_initial_local_lemmas.ml,                                 *)
(* Beal/beal_klein_initial_local_tools.ml and this one).                     *)
(*                                                                           *)
(* LOADED FROM THE MIDDLE OF Beal/beal_klein_initial_local.ml; it cannot be  *)
(* loaded alone (see Beal/beal_klein_initial_local_lemmas.ml).               *)
(*                                                                           *)
(* The three checks are proved by inference:                                 *)
(*   BEAL_KLEIN_INITIAL_LOCAL_CHECK4, _CHECK5, _CHECK9                       *)
(*     |- beal_klein_initial_check c                                         *)
(*        for c = beal_klein_initial_c4, beal_klein_initial_c5,              *)
(*        beal_klein_initial_c9                                              *)
(* with the method of Beal/beal_klein_initial_local_tools.ml.                *)
(*                                                                           *)
(* Sizes (printed when the file loads): relevant labels 6 + 14 + 33 = 53 of  *)
(* 64 + 125 + 729; vectors 384 + 1,750 + 24,057 = 26,191; pairs of flagged   *)
(* vectors 0 + 128 + 31,104. The forms are evaluated at                      *)
(* 216 + 448 + 4,323 = 4,987 vectors, one of each class under                *)
(* multiplication by the units modulo n (83 steps each: 17 for q, 55 for h,  *)
(* g3 and the adjugate, 11 for the division by 3 and the value t); the       *)
(* other vectors follow by homogeneity. The pairs are not tested one by      *)
(* one: at each label the flagged vectors are multiples modulo p of one      *)
(* vector (or there is none on one side).                                    *)
(* Time: about 6 seconds (0.3 + 0.8 + 5.2), of which 4.3 at the vectors: an  *)
(* evaluated vector costs about 0.5 ms, any other about 0.04 ms.             *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/beal_klein_initial_local_tools.ml";;

prioritize_num();;
prioritize_int();;

let BEAL_KLEIN_INITIAL_LOCAL_CHECK4 =
  beal_kil_check beal_klein_initial_c4
   (prove(`!x:int. &4 divides &3 * x ==> &4 divides x`,
          REWRITE_TAC[int_divides] THEN
          MESON_TAC[INT_ARITH `&3 * x:int = &4 * y ==> x = &4 * (x - y)`]))
   (prove(`(&4:int) divides &20 \/ (&3:int) divides &4`,
          DISJ1_TAC THEN REWRITE_TAC[int_divides] THEN
          EXISTS_TAC `&5:int` THEN INT_ARITH_TAC))
   beal_klein_mask4;;

let BEAL_KLEIN_INITIAL_LOCAL_CHECK5 =
  beal_kil_check beal_klein_initial_c5
   (prove(`!x:int. &5 divides &3 * x ==> &5 divides x`,
          REWRITE_TAC[int_divides] THEN
          MESON_TAC[INT_ARITH
            `&3 * x:int = &5 * y ==> x = &5 * (&2 * y - x)`]))
   (prove(`(&5:int) divides &20 \/ (&3:int) divides &5`,
          DISJ1_TAC THEN REWRITE_TAC[int_divides] THEN
          EXISTS_TAC `&4:int` THEN INT_ARITH_TAC))
   beal_klein_mask5;;

let BEAL_KLEIN_INITIAL_LOCAL_CHECK9 =
  beal_kil_check beal_klein_initial_c9
   (prove(`!x:int. &9 divides &3 * x ==> &3 divides x`,
          REWRITE_TAC[int_divides] THEN
          MESON_TAC[INT_ARITH `&3 * x:int = &9 * y ==> x = &3 * y`]))
   (prove(`(&9:int) divides &20 \/ (&3:int) divides &9`,
          DISJ2_TAC THEN REWRITE_TAC[int_divides] THEN
          EXISTS_TAC `&3:int` THEN INT_ARITH_TAC))
   beal_klein_mask9;;

(* the counts and the times *)

List.iter (fun (n,rel,vec,ev,pairs,tv,tt) ->
  Printf.printf
   "K4 modulo %d: %d relevant labels, %d vectors (%d evaluated), %d pairs \
    of flagged vectors; %.1f s (%.1f s at the vectors)\n%!"
   n rel vec ev pairs tt tv)
  (rev (!beal_kil_stats));;
