(* ========================================================================= *)
(* COMPUTATION (a certificate check).                                        *)
(*                                                                           *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the search region is       *)
(* empty,                                                                    *)
(*     BEAL_MORDELL_EXCLUSION : |- !f m t. ~beal_mordell_case f m t          *)
(* (no valid normal binary cubic form f, exponent m and primitive t with     *)
(* F(t) = |disc f|^m, H(t) <= 2^64, H(t) coprime to disc f, |disc f| >= 2,   *)
(* m >= 5, |disc f|^(2m+1) <= 2^167).                                        *)
(*                                                                           *)
(* The statement is proved by inference from the lemmas of                   *)
(* Beal/beal_mordell_sound.ml and Beal/beal_mordell_key.ml, with witness     *)
(* vectors as certificates (CERTIFICATE DATA below).                         *)
(*                                                                           *)
(* SLICES. BEAL_MORDELL_CASE_STEPS gives 0 <= a < 25, so the exclusion is    *)
(* the conjunction of the 25 statements BEAL_MORDELL_EXCLUSION_A0 .. _A24    *)
(* (leading coefficient a fixed). Each is proved by the function             *)
(* beal_mc_slice of Beal/beal_mordell_certificate_tools_c.ml in one of the   *)
(* five files Beal/beal_mordell_certificate_run_a.ml .. _run_e.ml, which     *)
(* are independent of each other (they can be loaded in separate             *)
(* sessions); this file collects them and proves the assembly.               *)
(*                                                                           *)
(* SIZES AND MEASURED TIMES (forms = quadruples (a,b,c,d) of the family of   *)
(* BEAL_MORDELL_CASE_BOX; live = those passing parity, the necessary         *)
(* inequalities and the content; pairs = (live form, exponent m); chains =   *)
(* (form, m, line) needing witnesses; seconds = load time of the slice on    *)
(* one core):                                                                *)
(*       a   forms   live  pairs chains witnesses  file  seconds             *)
(*       0   11396   3544  11354  10566     12425  run_b     22.0            *)
(*       1   41303  11545  16749   8445     10329  run_b     67.4            *)
(*       2   30719  13876  19823  10356     12321  run_a     80.7            *)
(*       3   25572   6750   9436   5577      6487  run_c     43.5            *)
(*       4   22349   7675  10551   5475      6227  run_c     41.6            *)
(*       5   20018   5048   6820   3596      4033  run_d     27.6            *)
(*       6   18230   7474   9862   5867      6533  run_d     43.5            *)
(*       7   16828   4034   5207   2739      2965  run_a     21.4            *)
(*       8   15650   4846   6096   2914      3089  run_e     21.5            *)
(*       9   14652   3297   4063   3449      3632  run_d     23.8            *)
(*      10   13831   4991   5984   2840      2921  run_e     20.4            *)
(*      11   13055   2704   3150   1676      1723  run_c     13.0            *)
(*      12   12412   3264   3694   2158      2212  run_e     16.1            *)
(*      13   11831   2191   2424   1291      1292  run_d     10.2            *)
(*      14   11263   3230   3517   1850      1850  run_e     13.7            *)
(*      15   10742   1695   1791   1068      1068  run_e      8.8            *)
(*      16   10240   1974   2006   1103      1103  run_e      8.5            *)
(*      17    9855   1242   1242    499       499  run_c      5.1            *)
(*      18    9332   1767   1767   1461      1461  run_e     10.4            *)
(*      19    8901    889    889    358       358  run_b      4.0            *)
(*      20    8510    973    973    534       534  run_e      4.6            *)
(*      21    8067    585    585    361       361  run_e      3.7            *)
(*      22    7741    676    676    356       356  run_e      3.3            *)
(*      23    7427    256    256    146       146  run_b      2.1            *)
(*      24    7162     83     83     50        50  run_e      1.0            *)
(*     all  367086  94609 128998  74735     83975           517.9            *)
(* The line MORDELL SLICE printed for each slice counts the pairs refuted    *)
(* one by one: a form with 3 | disc and no surviving line is refuted for     *)
(* all its exponents at once.                                                *)
(*                                                                           *)
(* THE PROOF OF ONE SLICE (lemma names BEAL_MORDELL_CERTIFICATE_...,         *)
(* Beal/beal_mordell_certificate_lemmas_a.ml and _lemmas_b.ml):              *)
(*  - b and c are enumerated from BEAL_MORDELL_CASE_BOX (_LEVEL_B,           *)
(*    _LEVEL_C).                                                             *)
(*  - For a triple (a,b,c) slope and raw are polynomials in d (_POLY); by    *)
(*    BEAL_MORDELL_SLOPE_MONO and BEAL_MORDELL_RAW_MONO the admissible d     *)
(*    form an interval and the d with |raw| below the necessary bounds an    *)
(*    interval inside it, each delimited by two evaluations (_TRIPLE,        *)
(*    _TRIPLE_MID); for odd a only d = 2 e + r is possible (_PARITY_ODD),    *)
(*    for even a and odd b c nothing (_PARITY_DEAD). So the forms with       *)
(*    b c - a d odd or failing the necessary inequalities cost nothing.      *)
(*  - A remaining form: B from d (_BDET), then a common divisor of A, B, C   *)
(*    (_CONTENT), or it is live: the exponents m = 5 .. mmax one by one and  *)
(*    a threshold 2^167 < th^(2 mmax + 3), th <= |disc| (_EXP_STEP,          *)
(*    _EXP_END, 79 closed facts in all).                                     *)
(*  - A pair (form, m) with 3 not dividing disc: the sieve modulo 9 from     *)
(*    residues (_SIEVE), or one chain. With 3 | disc: each of the four       *)
(*    lines is dead by F(r) modulo 9 or H(r) modulo 3, once for all m        *)
(*    (_DEAD_F, _DEAD_H), or has a chain (_LINES).                           *)
(*  - A chain: for each witness p the values F(p), H(p) with shared          *)
(*    squares (_FVAL2, _HVAL2), the divisor n of T = |disc|^m and of F(p)    *)
(*    by cofactors, coprime(n,H(p)) by a Bezout identity for                 *)
(*    (|disc|,H(p)), the power of 3 (_WIT_N3, _WIT_T3A, _WIT_T3B,            *)
(*    _WIT_T1A, _WIT_T1B); det(p,t) <> 0 from F(p)/T not being a cube        *)
(*    modulo 7, 9, 13 or 19 (_NONZERO_CUBE; this replaces the Bezout         *)
(*    identity for the coordinates of p in three cases out of four), else    *)
(*    from the primitivity of p.                                             *)
(*  - The radial and angular inequalities are never evaluated exactly        *)
(*    (their sides have up to 502 bits): bounds of H(p), F(p), T, M by       *)
(*    powers of two and linear conditions on the exponents decide 88         *)
(*    percent of them (_RADFACT_POS_A, _RADNEG_A, _ANGFACT_A); the others    *)
(*    use mantissas of 10 bits (20 in a few cases) times powers of two and   *)
(*    integer cube roots (_MRAD, _MRADNEG, _MANG).                           *)
(*  - Arithmetic: integer literals through NUM_MULT_CONV, NUM_ADD_CONV and   *)
(*    NUM_LT_CONV with sign lemmas and an evaluator without term nets;       *)
(*    powers D^m cached; hypotheses of the instantiated lemmas discharged    *)
(*    in order. The time is mostly the multiplications for F(p), H(p) and    *)
(*    the cofactor of T (about 55 percent).                                  *)
(*                                                                           *)
(* CERTIFICATE DATA: the proofs read the text file                           *)
(*   Beal/beal_mordell_certificate_data.txt                                  *)
(* of the tree (3.4 MB, 74,735 lines, sha256 aa91fdde...c77a98; found on     *)
(* the load path). One line per chain, decimal integers separated by blanks  *)
(* (all below 2^62):                                                         *)
(*     a b c d m rx ry n0 x0 y0 nb  { U k  x y [x y x y] } * nb              *)
(* a b c d: the form; m: the exponent; (rx,ry): the line of t, one of        *)
(* 1 0, 0 1, 1 1, 1 -1 when 3 | disc and 0 0 (no line) otherwise; (x0,y0):   *)
(* the radial witness, proving 2^n0 < H(t); nb bands, each with its upper    *)
(* end 2^U and k = 1 or 3 witnesses (3 exactly when disc < 0). The last      *)
(* bound is 2^64 in every chain. Everything else (B, disc, the divisor n,    *)
(* M, cofactors, Bezout coefficients, mantissas) is recomputed by            *)
(* ordinary OCaml when the proof runs; the data are only read as             *)
(* integers and every use is checked by inference.                           *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_equations.ml, _key.ml, _sound.ml and the five    *)
(* slice files (which need the lemmas and tools).                            *)
(* Used in Beal/beal_mordell_descent.ml (BEAL_MORDELL_EXCLUSION).            *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_key.ml";;
needs "Beal/beal_mordell_sound.ml";;
needs "Beal/beal_mordell_certificate_run_a.ml";;
needs "Beal/beal_mordell_certificate_run_b.ml";;
needs "Beal/beal_mordell_certificate_run_c.ml";;
needs "Beal/beal_mordell_certificate_run_d.ml";;
needs "Beal/beal_mordell_certificate_run_e.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The 25 slices: COMPUTATION (proved in the slice files).                   *)
(* ------------------------------------------------------------------------- *)


let BEAL_MORDELL_EXCLUSION_A0 = prove
 (`!b c d B m t. ~beal_mordell_case (&0,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A0);;

let BEAL_MORDELL_EXCLUSION_A1 = prove
 (`!b c d B m t. ~beal_mordell_case (&1,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A1);;

let BEAL_MORDELL_EXCLUSION_A2 = prove
 (`!b c d B m t. ~beal_mordell_case (&2,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A2);;

let BEAL_MORDELL_EXCLUSION_A3 = prove
 (`!b c d B m t. ~beal_mordell_case (&3,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A3);;

let BEAL_MORDELL_EXCLUSION_A4 = prove
 (`!b c d B m t. ~beal_mordell_case (&4,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A4);;

let BEAL_MORDELL_EXCLUSION_A5 = prove
 (`!b c d B m t. ~beal_mordell_case (&5,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A5);;

let BEAL_MORDELL_EXCLUSION_A6 = prove
 (`!b c d B m t. ~beal_mordell_case (&6,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A6);;

let BEAL_MORDELL_EXCLUSION_A7 = prove
 (`!b c d B m t. ~beal_mordell_case (&7,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A7);;

let BEAL_MORDELL_EXCLUSION_A8 = prove
 (`!b c d B m t. ~beal_mordell_case (&8,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A8);;

let BEAL_MORDELL_EXCLUSION_A9 = prove
 (`!b c d B m t. ~beal_mordell_case (&9,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A9);;

let BEAL_MORDELL_EXCLUSION_A10 = prove
 (`!b c d B m t. ~beal_mordell_case (&10,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A10);;

let BEAL_MORDELL_EXCLUSION_A11 = prove
 (`!b c d B m t. ~beal_mordell_case (&11,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A11);;

let BEAL_MORDELL_EXCLUSION_A12 = prove
 (`!b c d B m t. ~beal_mordell_case (&12,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A12);;

let BEAL_MORDELL_EXCLUSION_A13 = prove
 (`!b c d B m t. ~beal_mordell_case (&13,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A13);;

let BEAL_MORDELL_EXCLUSION_A14 = prove
 (`!b c d B m t. ~beal_mordell_case (&14,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A14);;

let BEAL_MORDELL_EXCLUSION_A15 = prove
 (`!b c d B m t. ~beal_mordell_case (&15,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A15);;

let BEAL_MORDELL_EXCLUSION_A16 = prove
 (`!b c d B m t. ~beal_mordell_case (&16,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A16);;

let BEAL_MORDELL_EXCLUSION_A17 = prove
 (`!b c d B m t. ~beal_mordell_case (&17,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A17);;

let BEAL_MORDELL_EXCLUSION_A18 = prove
 (`!b c d B m t. ~beal_mordell_case (&18,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A18);;

let BEAL_MORDELL_EXCLUSION_A19 = prove
 (`!b c d B m t. ~beal_mordell_case (&19,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A19);;

let BEAL_MORDELL_EXCLUSION_A20 = prove
 (`!b c d B m t. ~beal_mordell_case (&20,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A20);;

let BEAL_MORDELL_EXCLUSION_A21 = prove
 (`!b c d B m t. ~beal_mordell_case (&21,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A21);;

let BEAL_MORDELL_EXCLUSION_A22 = prove
 (`!b c d B m t. ~beal_mordell_case (&22,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A22);;

let BEAL_MORDELL_EXCLUSION_A23 = prove
 (`!b c d B m t. ~beal_mordell_case (&23,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A23);;

let BEAL_MORDELL_EXCLUSION_A24 = prove
 (`!b c d B m t. ~beal_mordell_case (&24,b,c,d,B) m t`,
  ACCEPT_TAC BEAL_MORDELL_CERTIFICATE_SLICE_A24);;

(* ------------------------------------------------------------------------- *)
(* The assembly.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_EXCLUSION = prove
 (`!f m t. ~beal_mordell_case f m t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`; `m:num`;
    `t1:int`; `t2:int`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?n. a:int = &n /\ n < 25` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MORDELL_CASE_STEPS; INT_OF_NUM_EXISTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n < 25 ==> ~beal_mordell_case (&n,b,c,d,B) m (t1,t2)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC
   [BEAL_MORDELL_EXCLUSION_A0; BEAL_MORDELL_EXCLUSION_A1;
    BEAL_MORDELL_EXCLUSION_A2; BEAL_MORDELL_EXCLUSION_A3;
    BEAL_MORDELL_EXCLUSION_A4; BEAL_MORDELL_EXCLUSION_A5;
    BEAL_MORDELL_EXCLUSION_A6; BEAL_MORDELL_EXCLUSION_A7;
    BEAL_MORDELL_EXCLUSION_A8; BEAL_MORDELL_EXCLUSION_A9;
    BEAL_MORDELL_EXCLUSION_A10; BEAL_MORDELL_EXCLUSION_A11;
    BEAL_MORDELL_EXCLUSION_A12; BEAL_MORDELL_EXCLUSION_A13;
    BEAL_MORDELL_EXCLUSION_A14; BEAL_MORDELL_EXCLUSION_A15;
    BEAL_MORDELL_EXCLUSION_A16; BEAL_MORDELL_EXCLUSION_A17;
    BEAL_MORDELL_EXCLUSION_A18; BEAL_MORDELL_EXCLUSION_A19;
    BEAL_MORDELL_EXCLUSION_A20; BEAL_MORDELL_EXCLUSION_A21;
    BEAL_MORDELL_EXCLUSION_A22; BEAL_MORDELL_EXCLUSION_A23;
    BEAL_MORDELL_EXCLUSION_A24]);;
