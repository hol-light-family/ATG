(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the frame table.                    *)
(*                                                                           *)
(* Definitions only (no theorem).                                            *)
(*                                                                           *)
(* The 33 polynomials beal_klein_invdata_f0000 to beal_klein_invdata_f3333   *)
(* in the invariants d = (q,h,t,j), and the tensors                          *)
(* beal_klein_invdata_mainform, beal_klein_invdata_sideform.                 *)
(*                                                                           *)
(* Write 0,1,2,3 for the columns v, k, w, l of the frame at a vector with    *)
(* invariants d. The polynomial fabcd is the entry of the quartic tensor on  *)
(* the columns a,b,c,d, halved in the four diagonal cases. Two kinds of      *)
(* basis are used: main (v, k, r w + s l) and side (v, w, l);                *)
(* beal_klein_invdata_mainform d r s and beal_klein_invdata_sideform d are   *)
(* the tensors in these bases. That they are is the content of               *)
(* BEAL_KLEIN_PHYS_MAINMODEL and BEAL_KLEIN_PHYS_SIDEMODEL                   *)
(* (Beal/beal_klein_physical_frames.ml).                                     *)
(*                                                                           *)
(* As in Beal/beal_klein_definitions.ml, every formula is given at real      *)
(* (beal_klein_invdata_...) and at int (beal_klein_iinvdata_...). A leading  *)
(* term -c * m of a polynomial is written --(&c * m).                        *)
(*                                                                           *)
(* Used in Beal/beal_klein_theory.ml and the files after it.                 *)
(* Priority: real (the int versions are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The frame polynomials over real.                                          *)
(* ------------------------------------------------------------------------- *)

let beal_klein_invdata_f0000 = new_definition
 `beal_klein_invdata_f0000 ((q,h,t,j):beal_klein_invdata) =
        q`;;

let beal_klein_invdata_f0001 = new_definition
 `beal_klein_invdata_f0001 ((q,h,t,j):beal_klein_invdata) =
        --(h pow 2)`;;

let beal_klein_invdata_f0003 = new_definition
 `beal_klein_invdata_f0003 ((q,h,t,j):beal_klein_invdata) =
        --(&126 * h * q pow 2) - t`;;

let beal_klein_invdata_f0011 = new_definition
 `beal_klein_invdata_f0011 ((q,h,t,j):beal_klein_invdata) =
        --(h * t)`;;

let beal_klein_invdata_f0013 = new_definition
 `beal_klein_invdata_f0013 ((q,h,t,j):beal_klein_invdata) =
        &37 * h pow 3 * q - &108 * h * q pow 4`;;

let beal_klein_invdata_f0022 = new_definition
 `beal_klein_invdata_f0022 ((q,h,t,j):beal_klein_invdata) =
        h pow 3 + &2 * q * t`;;

let beal_klein_invdata_f0023 = new_definition
 `beal_klein_invdata_f0023 ((q,h,t,j):beal_klein_invdata) =
        j`;;

let beal_klein_invdata_f0033 = new_definition
 `beal_klein_invdata_f0033 ((q,h,t,j):beal_klein_invdata) =
        h pow 4 + &7524 * h pow 2 * q pow 3 + &93 * h * q * t -
        &1944 * q pow 6`;;

let beal_klein_invdata_f0111 = new_definition
 `beal_klein_invdata_f0111 ((q,h,t,j):beal_klein_invdata) =
        &43 * h pow 4 * q + &216 * h pow 2 * q pow 4 -
        &18 * h * q pow 2 * t - &3 * t pow 2`;;

let beal_klein_invdata_f0112 = new_definition
 `beal_klein_invdata_f0112 ((q,h,t,j):beal_klein_invdata) =
        --(&2 * h * j)`;;

let beal_klein_invdata_f0113 = new_definition
 `beal_klein_invdata_f0113 ((q,h,t,j):beal_klein_invdata) =
        --(&2 * h pow 5) + &360 * h pow 3 * q pow 3 +
        &42 * h pow 2 * q * t + &1944 * h * q pow 6 - &324 * q pow 4 * t`;;

let beal_klein_invdata_f0122 = new_definition
 `beal_klein_invdata_f0122 ((q,h,t,j):beal_klein_invdata) =
        &86 * h pow 3 * q pow 2 + &2 * h pow 2 * t + &432 * h * q pow 5 -
        &36 * q pow 3 * t`;;

let beal_klein_invdata_f0123 = new_definition
 `beal_klein_invdata_f0123 ((q,h,t,j):beal_klein_invdata) =
        --(&18 * j * q pow 2)`;;

let beal_klein_invdata_f0133 = new_definition
 `beal_klein_invdata_f0133 ((q,h,t,j):beal_klein_invdata) =
        --(&1491 * h pow 4 * q pow 2) - &2 * h pow 3 * t +
        &9396 * h pow 2 * q pow 5 + &486 * h * q pow 3 * t +
        &9 * q * t pow 2`;;

let beal_klein_invdata_f0222 = new_definition
 `beal_klein_invdata_f0222 ((q,h,t,j):beal_klein_invdata) =
        --(&4 * j * q)`;;

let beal_klein_invdata_f0223 = new_definition
 `beal_klein_invdata_f0223 ((q,h,t,j):beal_klein_invdata) =
        --(&41 * h pow 4 * q) + &828 * h pow 2 * q pow 4 -
        &12 * h * q pow 2 * t + &3888 * q pow 7 + t pow 2`;;

let beal_klein_invdata_f0233 = new_definition
 `beal_klein_invdata_f0233 ((q,h,t,j):beal_klein_invdata) =
        --(&78 * h * j * q)`;;

let beal_klein_invdata_f0333 = new_definition
 `beal_klein_invdata_f0333 ((q,h,t,j):beal_klein_invdata) =
        --(&115 * h pow 5 * q) - &428976 * h pow 3 * q pow 4 -
        &6570 * h pow 2 * q pow 2 * t + &326592 * h * q pow 7 -
        &3 * h * t pow 2 + &1944 * q pow 5 * t`;;

let beal_klein_invdata_f1111 = new_definition
 `beal_klein_invdata_f1111 ((q,h,t,j):beal_klein_invdata) =
        --(&16 * h pow 6) + &99 * h pow 4 * q pow 3 -
        &27 * h pow 3 * q * t + &972 * h pow 2 * q pow 6 -
        &324 * h * q pow 4 * t + &27 * q pow 2 * t pow 2`;;

let beal_klein_invdata_f1112 = new_definition
 `beal_klein_invdata_f1112 ((q,h,t,j):beal_klein_invdata) =
        --(&18 * h * j * q pow 2) + &3 * j * t`;;

let beal_klein_invdata_f1113 = new_definition
 `beal_klein_invdata_f1113 ((q,h,t,j):beal_klein_invdata) =
        --(&3273 * h pow 5 * q pow 2) - &29 * h pow 4 * t -
        &16848 * h pow 3 * q pow 5 + &1620 * h pow 2 * q pow 3 * t +
        &135 * h * q * t pow 2`;;

let beal_klein_invdata_f1122 = new_definition
 `beal_klein_invdata_f1122 ((q,h,t,j):beal_klein_invdata) =
        &73 * h pow 5 * q + &1152 * h pow 3 * q pow 4 -
        &96 * h pow 2 * q pow 2 * t + &3888 * h * q pow 7 -
        &5 * h * t pow 2 - &648 * q pow 5 * t`;;

let beal_klein_invdata_f1123 = new_definition
 `beal_klein_invdata_f1123 ((q,h,t,j):beal_klein_invdata) =
        &147 * h pow 2 * j * q`;;

let beal_klein_invdata_f1133 = new_definition
 `beal_klein_invdata_f1133 ((q,h,t,j):beal_klein_invdata) =
        &221 * h pow 6 * q - &45846 * h pow 4 * q pow 4 -
        &3438 * h pow 3 * q pow 2 * t - &250776 * h pow 2 * q pow 7 -
        &27 * h pow 2 * t pow 2 + &34020 * h * q pow 5 * t +
        &162 * q pow 3 * t pow 2`;;

let beal_klein_invdata_f1222 = new_definition
 `beal_klein_invdata_f1222 ((q,h,t,j):beal_klein_invdata) =
        --(&7 * h pow 2 * j) - &36 * j * q pow 3`;;

let beal_klein_invdata_f1223 = new_definition
 `beal_klein_invdata_f1223 ((q,h,t,j):beal_klein_invdata) =
        --(&7 * h pow 6) - &5988 * h pow 4 * q pow 3 -
        &134 * h pow 3 * q * t - &29808 * h pow 2 * q pow 6 +
        &2376 * h * q pow 4 * t + &36 * q pow 2 * t pow 2`;;

let beal_klein_invdata_f1233 = new_definition
 `beal_klein_invdata_f1233 ((q,h,t,j):beal_klein_invdata) =
        --(&7 * h pow 3 * j) + &2322 * h * j * q pow 3 + &27 * j * q * t`;;

let beal_klein_invdata_f1333 = new_definition
 `beal_klein_invdata_f1333 ((q,h,t,j):beal_klein_invdata) =
        --(&7 * h pow 7) + &62415 * h pow 5 * q pow 3 +
        &189 * h pow 4 * q * t - &731916 * h pow 3 * q pow 6 -
        &101412 * h pow 2 * q pow 4 * t - &524880 * h * q pow 9 -
        &2781 * h * q pow 2 * t pow 2 - &34992 * q pow 7 * t -
        &18 * t pow 3`;;

let beal_klein_invdata_f2222 = new_definition
 `beal_klein_invdata_f2222 ((q,h,t,j):beal_klein_invdata) =
        &237 * h pow 4 * q pow 2 + &3 * h pow 3 * t +
        &1908 * h pow 2 * q pow 5 + &24 * h * q pow 3 * t +
        &3888 * q pow 8 - &3 * q * t pow 2`;;

let beal_klein_invdata_f2223 = new_definition
 `beal_klein_invdata_f2223 ((q,h,t,j):beal_klein_invdata) =
        &258 * h * j * q pow 2 - j * t`;;

let beal_klein_invdata_f2233 = new_definition
 `beal_klein_invdata_f2233 ((q,h,t,j):beal_klein_invdata) =
        &1411 * h pow 5 * q pow 2 - &8 * h pow 4 * t -
        &105948 * h pow 3 * q pow 5 - &5688 * h pow 2 * q pow 3 * t -
        &501552 * h * q pow 8 - &135 * h * q * t pow 2 +
        &3888 * q pow 6 * t`;;

let beal_klein_invdata_f2333 = new_definition
 `beal_klein_invdata_f2333 ((q,h,t,j):beal_klein_invdata) =
        &3933 * h pow 2 * j * q pow 2 - &15 * h * j * t +
        &4860 * j * q pow 5`;;

let beal_klein_invdata_f3333 = new_definition
 `beal_klein_invdata_f3333 ((q,h,t,j):beal_klein_invdata) =
        &3912 * h pow 6 * q pow 2 - &11 * h pow 5 * t +
        &11398887 * h pow 4 * q pow 5 + &191349 * h pow 3 * q pow 3 * t -
        &20951460 * h pow 2 * q pow 8 + &72 * h pow 2 * q * t pow 2 -
        &367416 * h * q pow 6 * t - &6613488 * q pow 11 -
        &2673 * q pow 4 * t pow 2`;;

let beal_klein_invdata_mainform = new_definition
 `beal_klein_invdata_mainform (d:beal_klein_invdata) (r:real) (s:real) =
        (beal_klein_invdata_f0000 d,
         beal_klein_invdata_f0001 d,
         s * beal_klein_invdata_f0003 d,
         beal_klein_invdata_f0011 d,
         s * beal_klein_invdata_f0013 d,
         r pow 2 * beal_klein_invdata_f0022 d +
         &2 * r * s * beal_klein_invdata_f0023 d +
         s pow 2 * beal_klein_invdata_f0033 d,
         beal_klein_invdata_f0111 d,
         r * beal_klein_invdata_f0112 d + s * beal_klein_invdata_f0113 d,
         r pow 2 * beal_klein_invdata_f0122 d +
         &2 * r * s * beal_klein_invdata_f0123 d +
         s pow 2 * beal_klein_invdata_f0133 d,
         r pow 3 * beal_klein_invdata_f0222 d +
         &3 * r pow 2 * s * beal_klein_invdata_f0223 d +
         &3 * r * s pow 2 * beal_klein_invdata_f0233 d +
         s pow 3 * beal_klein_invdata_f0333 d,
         beal_klein_invdata_f1111 d,
         r * beal_klein_invdata_f1112 d + s * beal_klein_invdata_f1113 d,
         r pow 2 * beal_klein_invdata_f1122 d +
         &2 * r * s * beal_klein_invdata_f1123 d +
         s pow 2 * beal_klein_invdata_f1133 d,
         r pow 3 * beal_klein_invdata_f1222 d +
         &3 * r pow 2 * s * beal_klein_invdata_f1223 d +
         &3 * r * s pow 2 * beal_klein_invdata_f1233 d +
         s pow 3 * beal_klein_invdata_f1333 d,
         r pow 4 * beal_klein_invdata_f2222 d +
         &2 * r pow 3 * s * beal_klein_invdata_f2223 d +
         &3 * r pow 2 * s pow 2 * beal_klein_invdata_f2233 d +
         &2 * r * s pow 3 * beal_klein_invdata_f2333 d +
         s pow 4 * beal_klein_invdata_f3333 d)`;;

let beal_klein_invdata_sideform = new_definition
 `beal_klein_invdata_sideform (d:beal_klein_invdata) =
        (beal_klein_invdata_f0000 d,
         (&0:real),
         beal_klein_invdata_f0003 d,
         beal_klein_invdata_f0022 d,
         beal_klein_invdata_f0023 d,
         beal_klein_invdata_f0033 d,
         beal_klein_invdata_f0222 d,
         beal_klein_invdata_f0223 d,
         beal_klein_invdata_f0233 d,
         beal_klein_invdata_f0333 d,
         beal_klein_invdata_f2222 d,
         beal_klein_invdata_f2223 d,
         beal_klein_invdata_f2233 d,
         beal_klein_invdata_f2333 d,
         beal_klein_invdata_f3333 d)`;;

(* ------------------------------------------------------------------------- *)
(* The frame polynomials over int.                                           *)
(* ------------------------------------------------------------------------- *)

let beal_klein_iinvdata_f0000 = new_definition
 `beal_klein_iinvdata_f0000 ((q,h,t,j):beal_klein_iinvdata) =
        q`;;

let beal_klein_iinvdata_f0001 = new_definition
 `beal_klein_iinvdata_f0001 ((q,h,t,j):beal_klein_iinvdata) =
        --(h pow 2)`;;

let beal_klein_iinvdata_f0003 = new_definition
 `beal_klein_iinvdata_f0003 ((q,h,t,j):beal_klein_iinvdata) =
        --(&126 * h * q pow 2) - t`;;

let beal_klein_iinvdata_f0011 = new_definition
 `beal_klein_iinvdata_f0011 ((q,h,t,j):beal_klein_iinvdata) =
        --(h * t)`;;

let beal_klein_iinvdata_f0013 = new_definition
 `beal_klein_iinvdata_f0013 ((q,h,t,j):beal_klein_iinvdata) =
        &37 * h pow 3 * q - &108 * h * q pow 4`;;

let beal_klein_iinvdata_f0022 = new_definition
 `beal_klein_iinvdata_f0022 ((q,h,t,j):beal_klein_iinvdata) =
        h pow 3 + &2 * q * t`;;

let beal_klein_iinvdata_f0023 = new_definition
 `beal_klein_iinvdata_f0023 ((q,h,t,j):beal_klein_iinvdata) =
        j`;;

let beal_klein_iinvdata_f0033 = new_definition
 `beal_klein_iinvdata_f0033 ((q,h,t,j):beal_klein_iinvdata) =
        h pow 4 + &7524 * h pow 2 * q pow 3 + &93 * h * q * t -
        &1944 * q pow 6`;;

let beal_klein_iinvdata_f0111 = new_definition
 `beal_klein_iinvdata_f0111 ((q,h,t,j):beal_klein_iinvdata) =
        &43 * h pow 4 * q + &216 * h pow 2 * q pow 4 -
        &18 * h * q pow 2 * t - &3 * t pow 2`;;

let beal_klein_iinvdata_f0112 = new_definition
 `beal_klein_iinvdata_f0112 ((q,h,t,j):beal_klein_iinvdata) =
        --(&2 * h * j)`;;

let beal_klein_iinvdata_f0113 = new_definition
 `beal_klein_iinvdata_f0113 ((q,h,t,j):beal_klein_iinvdata) =
        --(&2 * h pow 5) + &360 * h pow 3 * q pow 3 +
        &42 * h pow 2 * q * t + &1944 * h * q pow 6 - &324 * q pow 4 * t`;;

let beal_klein_iinvdata_f0122 = new_definition
 `beal_klein_iinvdata_f0122 ((q,h,t,j):beal_klein_iinvdata) =
        &86 * h pow 3 * q pow 2 + &2 * h pow 2 * t + &432 * h * q pow 5 -
        &36 * q pow 3 * t`;;

let beal_klein_iinvdata_f0123 = new_definition
 `beal_klein_iinvdata_f0123 ((q,h,t,j):beal_klein_iinvdata) =
        --(&18 * j * q pow 2)`;;

let beal_klein_iinvdata_f0133 = new_definition
 `beal_klein_iinvdata_f0133 ((q,h,t,j):beal_klein_iinvdata) =
        --(&1491 * h pow 4 * q pow 2) - &2 * h pow 3 * t +
        &9396 * h pow 2 * q pow 5 + &486 * h * q pow 3 * t +
        &9 * q * t pow 2`;;

let beal_klein_iinvdata_f0222 = new_definition
 `beal_klein_iinvdata_f0222 ((q,h,t,j):beal_klein_iinvdata) =
        --(&4 * j * q)`;;

let beal_klein_iinvdata_f0223 = new_definition
 `beal_klein_iinvdata_f0223 ((q,h,t,j):beal_klein_iinvdata) =
        --(&41 * h pow 4 * q) + &828 * h pow 2 * q pow 4 -
        &12 * h * q pow 2 * t + &3888 * q pow 7 + t pow 2`;;

let beal_klein_iinvdata_f0233 = new_definition
 `beal_klein_iinvdata_f0233 ((q,h,t,j):beal_klein_iinvdata) =
        --(&78 * h * j * q)`;;

let beal_klein_iinvdata_f0333 = new_definition
 `beal_klein_iinvdata_f0333 ((q,h,t,j):beal_klein_iinvdata) =
        --(&115 * h pow 5 * q) - &428976 * h pow 3 * q pow 4 -
        &6570 * h pow 2 * q pow 2 * t + &326592 * h * q pow 7 -
        &3 * h * t pow 2 + &1944 * q pow 5 * t`;;

let beal_klein_iinvdata_f1111 = new_definition
 `beal_klein_iinvdata_f1111 ((q,h,t,j):beal_klein_iinvdata) =
        --(&16 * h pow 6) + &99 * h pow 4 * q pow 3 -
        &27 * h pow 3 * q * t + &972 * h pow 2 * q pow 6 -
        &324 * h * q pow 4 * t + &27 * q pow 2 * t pow 2`;;

let beal_klein_iinvdata_f1112 = new_definition
 `beal_klein_iinvdata_f1112 ((q,h,t,j):beal_klein_iinvdata) =
        --(&18 * h * j * q pow 2) + &3 * j * t`;;

let beal_klein_iinvdata_f1113 = new_definition
 `beal_klein_iinvdata_f1113 ((q,h,t,j):beal_klein_iinvdata) =
        --(&3273 * h pow 5 * q pow 2) - &29 * h pow 4 * t -
        &16848 * h pow 3 * q pow 5 + &1620 * h pow 2 * q pow 3 * t +
        &135 * h * q * t pow 2`;;

let beal_klein_iinvdata_f1122 = new_definition
 `beal_klein_iinvdata_f1122 ((q,h,t,j):beal_klein_iinvdata) =
        &73 * h pow 5 * q + &1152 * h pow 3 * q pow 4 -
        &96 * h pow 2 * q pow 2 * t + &3888 * h * q pow 7 -
        &5 * h * t pow 2 - &648 * q pow 5 * t`;;

let beal_klein_iinvdata_f1123 = new_definition
 `beal_klein_iinvdata_f1123 ((q,h,t,j):beal_klein_iinvdata) =
        &147 * h pow 2 * j * q`;;

let beal_klein_iinvdata_f1133 = new_definition
 `beal_klein_iinvdata_f1133 ((q,h,t,j):beal_klein_iinvdata) =
        &221 * h pow 6 * q - &45846 * h pow 4 * q pow 4 -
        &3438 * h pow 3 * q pow 2 * t - &250776 * h pow 2 * q pow 7 -
        &27 * h pow 2 * t pow 2 + &34020 * h * q pow 5 * t +
        &162 * q pow 3 * t pow 2`;;

let beal_klein_iinvdata_f1222 = new_definition
 `beal_klein_iinvdata_f1222 ((q,h,t,j):beal_klein_iinvdata) =
        --(&7 * h pow 2 * j) - &36 * j * q pow 3`;;

let beal_klein_iinvdata_f1223 = new_definition
 `beal_klein_iinvdata_f1223 ((q,h,t,j):beal_klein_iinvdata) =
        --(&7 * h pow 6) - &5988 * h pow 4 * q pow 3 -
        &134 * h pow 3 * q * t - &29808 * h pow 2 * q pow 6 +
        &2376 * h * q pow 4 * t + &36 * q pow 2 * t pow 2`;;

let beal_klein_iinvdata_f1233 = new_definition
 `beal_klein_iinvdata_f1233 ((q,h,t,j):beal_klein_iinvdata) =
        --(&7 * h pow 3 * j) + &2322 * h * j * q pow 3 + &27 * j * q * t`;;

let beal_klein_iinvdata_f1333 = new_definition
 `beal_klein_iinvdata_f1333 ((q,h,t,j):beal_klein_iinvdata) =
        --(&7 * h pow 7) + &62415 * h pow 5 * q pow 3 +
        &189 * h pow 4 * q * t - &731916 * h pow 3 * q pow 6 -
        &101412 * h pow 2 * q pow 4 * t - &524880 * h * q pow 9 -
        &2781 * h * q pow 2 * t pow 2 - &34992 * q pow 7 * t -
        &18 * t pow 3`;;

let beal_klein_iinvdata_f2222 = new_definition
 `beal_klein_iinvdata_f2222 ((q,h,t,j):beal_klein_iinvdata) =
        &237 * h pow 4 * q pow 2 + &3 * h pow 3 * t +
        &1908 * h pow 2 * q pow 5 + &24 * h * q pow 3 * t +
        &3888 * q pow 8 - &3 * q * t pow 2`;;

let beal_klein_iinvdata_f2223 = new_definition
 `beal_klein_iinvdata_f2223 ((q,h,t,j):beal_klein_iinvdata) =
        &258 * h * j * q pow 2 - j * t`;;

let beal_klein_iinvdata_f2233 = new_definition
 `beal_klein_iinvdata_f2233 ((q,h,t,j):beal_klein_iinvdata) =
        &1411 * h pow 5 * q pow 2 - &8 * h pow 4 * t -
        &105948 * h pow 3 * q pow 5 - &5688 * h pow 2 * q pow 3 * t -
        &501552 * h * q pow 8 - &135 * h * q * t pow 2 +
        &3888 * q pow 6 * t`;;

let beal_klein_iinvdata_f2333 = new_definition
 `beal_klein_iinvdata_f2333 ((q,h,t,j):beal_klein_iinvdata) =
        &3933 * h pow 2 * j * q pow 2 - &15 * h * j * t +
        &4860 * j * q pow 5`;;

let beal_klein_iinvdata_f3333 = new_definition
 `beal_klein_iinvdata_f3333 ((q,h,t,j):beal_klein_iinvdata) =
        &3912 * h pow 6 * q pow 2 - &11 * h pow 5 * t +
        &11398887 * h pow 4 * q pow 5 + &191349 * h pow 3 * q pow 3 * t -
        &20951460 * h pow 2 * q pow 8 + &72 * h pow 2 * q * t pow 2 -
        &367416 * h * q pow 6 * t - &6613488 * q pow 11 -
        &2673 * q pow 4 * t pow 2`;;

let beal_klein_iinvdata_mainform = new_definition
 `beal_klein_iinvdata_mainform (d:beal_klein_iinvdata) (r:int) (s:int) =
        (beal_klein_iinvdata_f0000 d,
         beal_klein_iinvdata_f0001 d,
         s * beal_klein_iinvdata_f0003 d,
         beal_klein_iinvdata_f0011 d,
         s * beal_klein_iinvdata_f0013 d,
         r pow 2 * beal_klein_iinvdata_f0022 d +
         &2 * r * s * beal_klein_iinvdata_f0023 d +
         s pow 2 * beal_klein_iinvdata_f0033 d,
         beal_klein_iinvdata_f0111 d,
         r * beal_klein_iinvdata_f0112 d + s * beal_klein_iinvdata_f0113 d,
         r pow 2 * beal_klein_iinvdata_f0122 d +
         &2 * r * s * beal_klein_iinvdata_f0123 d +
         s pow 2 * beal_klein_iinvdata_f0133 d,
         r pow 3 * beal_klein_iinvdata_f0222 d +
         &3 * r pow 2 * s * beal_klein_iinvdata_f0223 d +
         &3 * r * s pow 2 * beal_klein_iinvdata_f0233 d +
         s pow 3 * beal_klein_iinvdata_f0333 d,
         beal_klein_iinvdata_f1111 d,
         r * beal_klein_iinvdata_f1112 d + s * beal_klein_iinvdata_f1113 d,
         r pow 2 * beal_klein_iinvdata_f1122 d +
         &2 * r * s * beal_klein_iinvdata_f1123 d +
         s pow 2 * beal_klein_iinvdata_f1133 d,
         r pow 3 * beal_klein_iinvdata_f1222 d +
         &3 * r pow 2 * s * beal_klein_iinvdata_f1223 d +
         &3 * r * s pow 2 * beal_klein_iinvdata_f1233 d +
         s pow 3 * beal_klein_iinvdata_f1333 d,
         r pow 4 * beal_klein_iinvdata_f2222 d +
         &2 * r pow 3 * s * beal_klein_iinvdata_f2223 d +
         &3 * r pow 2 * s pow 2 * beal_klein_iinvdata_f2233 d +
         &2 * r * s pow 3 * beal_klein_iinvdata_f2333 d +
         s pow 4 * beal_klein_iinvdata_f3333 d)`;;

let beal_klein_iinvdata_sideform = new_definition
 `beal_klein_iinvdata_sideform (d:beal_klein_iinvdata) =
        (beal_klein_iinvdata_f0000 d,
         (&0:int),
         beal_klein_iinvdata_f0003 d,
         beal_klein_iinvdata_f0022 d,
         beal_klein_iinvdata_f0023 d,
         beal_klein_iinvdata_f0033 d,
         beal_klein_iinvdata_f0222 d,
         beal_klein_iinvdata_f0223 d,
         beal_klein_iinvdata_f0233 d,
         beal_klein_iinvdata_f0333 d,
         beal_klein_iinvdata_f2222 d,
         beal_klein_iinvdata_f2223 d,
         beal_klein_iinvdata_f2233 d,
         beal_klein_iinvdata_f2333 d,
         beal_klein_iinvdata_f3333 d)`;;
